import Assumptions.Learner.Architecture
import Foundations.Analysis.BooleanFourier
import Foundations.LinearAlgebra.ProjectionAlignment
import Foundations.Probability.BinomialTail
import Objects.Architecture.Feedforward
import Objects.Architecture.Properties
import Objects.Architecture.Sequence
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Theorems.Robustness.DeepResidualScaling
import Theorems.Robustness.MLPLipschitz
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Exponential Depth Separation (Telgarsky Sawtooth) & Nonlinear Hierarchical Composition

This module grounds exponential depth separation and nonlinear hierarchical compositional learning
onto the Stage 2/3 canonical vocabulary (`Objects.Architecture.Properties.HasBreakpoints` /
`IsReLUArch`, `Objects.Architecture.CostVector`, `Foundations.Analysis.BooleanFourier`,
`Theorems.Robustness.DeepResidualScaling`, `Assumptions.Learner.Architecture`, and
`Problems.TheoremFamily`):

1. **Part 1 — Exponential Depth Separation for ReLU Architectures (Telgarsky 2016)**:
   - Exact triangle/mirror map `mirror` and its `D`-fold iterate `sawtooth D`, realized globally on
     `ℝ` by `sawtoothArch D` (`O(D)` parameters, width `3`, `CostVector.dense`) and weight-shared
     `sawtoothSharedArch D := Arch.iterate (Zoo.mlp 1 3 1) D` (`10` unique parameters).
   - Universal discrete (`≥ 1/4`) and continuous `L₁` (`≥ 1/8` via 4-point affine annihilation)
     lower bounds for **any** `HasBreakpoints g S` function with `S.card + 1 ≤ 2^(D - 2)`.
   - Lifted via `Objects.Architecture.Properties.reluArch_hasBreakpoints_card_le` to **all**
     1D-to-1D `IsReLUArch W t` terms of ReLU-stage count `≤ L`, specializing directly to
     `Zoo.deepMlp .relu 1 hs 1`, `Zoo.residualMlp 1 m`, `Zoo.mlp 1 m 1`, `ShallowReLUNet m`, and
     `DeepReLUNet1D L m`.
2. **Part 2 — Nonlinear Hierarchical Compositional Tree & Compositional Learning Theory**:
   - Depth-`D` binary product tree `HierTreeSpec D` with exact 2-ReLU-per-gate realization
     (`O(2^D)` `CostVector.dense` vs `2^(2^D)` flat lookup).
   - Heterogeneous-stage compositional error propagation specializing to 1-Lipschitz stages and
     depth-independent `exp(c) * D * ε₀` error for `1/D`-scaled deep residual rollouts.
   - Exact flat/shallow Walsh–Fourier barrier (`MSE ≥ 1` for all degree-`< 2^D` polynomials,
     linear, and additive models) reusing `Foundations.Analysis.BooleanFourier`.
   - Finite-sample bottom-up layerwise 1-step GD recovery with polynomial sample complexity in
     `N = 2^D` via Hoeffding concentration (`HasSubgaussianMGF`).
3. **Part 3 — Concrete Non-Vacuous Witnesses & `Problems.TheoremFamily` Dominance Lattice**:
   - Concrete witnesses at `D = 6, m = 10` (Telgarsky) and `D = 3, N = 8` (hierarchical tree),
     plus kernel-checked `Dominates` edges (`IsReLUArch ⪰ Zoo.deepMlp ⪰ Zoo.mlp` and
     `degree < 2^D ⪰ additive ⪰ linear`).
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Spec TorchLean
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Architecture.Properties
open OpenTheory.Assumptions.Learner.Architecture
open OpenTheory.Foundations.Analysis.BooleanFourier
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Theorems.Robustness
open OpenTheory.Problems
open StatLean.StatisticalLearning
open scoped BigOperators Classical ENNReal NNReal

namespace OpenTheory.Theorems.Approximation

/-! ## Part 1: Exponential Depth Separation for ReLU Architectures (Telgarsky 2016) -/

section SawtoothBasics

/-- Exact 1D triangle / mirror function `x ↦ max 0 (min (2x) (2 - 2x))`. -/
def mirror : ℝ → ℝ := fun x => max 0 (min (2 * x) (2 - 2 * x))

/-- `D`-fold composition `mirror^[D]` on `ℝ`. -/
def sawtooth (D : ℕ) : ℝ → ℝ := mirror^[D]

/-- Global 3-unit ReLU representation of `mirror` on all of `ℝ`. -/
theorem mirror_eq_three_relu :
    ∀ x : ℝ, mirror x = 2 * reluFun x - 4 * reluFun (x - 1 / 2) + 2 * reluFun (x - 1) := by
  intro x
  unfold mirror reluFun
  by_cases h0 : x ≤ 0
  · have h1 : x - 1 / 2 ≤ 0 := by linarith
    have h2 : x - 1 ≤ 0 := by linarith
    have hmin : min (2 * x) (2 - 2 * x) = 2 * x := min_eq_left (by linarith)
    rw [hmin, max_eq_left (by linarith), max_eq_right h0, max_eq_right h1, max_eq_right h2]
    ring
  · push Not at h0
    by_cases h1 : x ≤ 1 / 2
    · have h2 : x - 1 ≤ 0 := by linarith
      have hmin : min (2 * x) (2 - 2 * x) = 2 * x := min_eq_left (by linarith)
      rw [hmin, max_eq_right (by linarith), max_eq_left (le_of_lt h0),
        max_eq_right (by linarith : x - 1 / 2 ≤ 0), max_eq_right h2]
      ring
    · push Not at h1
      by_cases h2 : x ≤ 1
      · have hmin : min (2 * x) (2 - 2 * x) = 2 - 2 * x := min_eq_right (by linarith)
        rw [hmin, max_eq_right (by linarith), max_eq_left (le_of_lt h0),
          max_eq_left (by linarith : 0 ≤ x - 1 / 2), max_eq_right (by linarith : x - 1 ≤ 0)]
        ring
      · push Not at h2
        have hmin : min (2 * x) (2 - 2 * x) = 2 - 2 * x := min_eq_right (by linarith)
        rw [hmin, max_eq_left (by linarith), max_eq_left (le_of_lt h0),
          max_eq_left (by linarith : 0 ≤ x - 1 / 2), max_eq_left (by linarith : 0 ≤ x - 1)]
        ring

/-- On `[0, 1]`, `mirror` reduces to a 2-unit ReLU combination `2 * relu(x) - 4 * relu(x - 1/2)`. -/
theorem mirror_eq_two_relu_on_unit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mirror x = 2 * reluFun x - 4 * reluFun (x - 1 / 2) := by
  rw [mirror_eq_three_relu x]
  have h1 : reluFun (x - 1) = 0 := by
    unfold reluFun
    exact max_eq_right (by linarith [hx.2])
  rw [h1]
  ring

theorem mirror_mem_Icc (x : ℝ) : mirror x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mirror
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  by_cases h : x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

theorem reluFun_continuous : Continuous reluFun :=
  continuous_id.max continuous_const

theorem mirror_continuous : Continuous mirror :=
  continuous_const.max ((continuous_const.mul continuous_id).min
    (continuous_const.sub (continuous_const.mul continuous_id)))

@[simp]
theorem sawtooth_zero (x : ℝ) : sawtooth 0 x = x := rfl

theorem sawtooth_succ (D : ℕ) (x : ℝ) : sawtooth (D + 1) x = mirror (sawtooth D x) :=
  Function.iterate_succ_apply' mirror D x

theorem sawtooth_continuous (D : ℕ) : Continuous (sawtooth D) := by
  induction D with
  | zero => exact continuous_id
  | succ k ih =>
    have heq : sawtooth (k + 1) = mirror ∘ sawtooth k := funext (sawtooth_succ k)
    rw [heq]
    exact mirror_continuous.comp ih

theorem sawtooth_mem_Icc (D : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    sawtooth D x ∈ Set.Icc (0 : ℝ) 1 := by
  induction D with
  | zero => exact hx
  | succ k _ =>
    rw [sawtooth_succ]
    exact mirror_mem_Icc _

/-- Exact affine formula for `sawtooth D` on every dyadic interval `[k / 2^D, (k + 1) / 2^D]`:
rising linearly `0 → 1` when `k` is even and falling linearly `1 → 0` when `k` is odd. -/
theorem sawtooth_on_dyadic_interval (D : ℕ) :
    ∀ (k : ℕ), k < 2 ^ D → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      sawtooth D (((k : ℝ) + t) / (2 ^ D : ℝ)) = if k % 2 = 0 then t else 1 - t := by
  induction D with
  | zero =>
    intro k hk t _
    have hk0 : k = 0 := by omega
    subst hk0
    simp [sawtooth]
  | succ d ih =>
    intro k hk t ht
    rw [sawtooth_succ]
    let q : ℕ := k / 2
    let r : ℕ := k % 2
    have hq_lt : q < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hk_eq : k = 2 * q + r := by omega
    have hr_cases : r = 0 ∨ r = 1 := by omega
    let s : ℝ := ((r : ℝ) + t) / 2
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hr_cases with hr0 | hr1
      · simp only [s, hr0, Nat.cast_zero, zero_add]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · simp only [s, hr1, Nat.cast_one]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hx_eq : ((k : ℝ) + t) / (2 ^ (d + 1) : ℝ) = ((q : ℝ) + s) / (2 ^ d : ℝ) := by
      have hkR : (k : ℝ) = 2 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hk_eq
      have hpow : (2 ^ (d + 1) : ℝ) = 2 * (2 ^ d : ℝ) := by rw [pow_succ']
      rw [hkR, hpow]
      dsimp only [s]
      have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
      field_simp [h2d]
      ring
    rw [hx_eq, ih q hq_lt hs_mem]
    have hmod : k % 2 = r := rfl
    rw [hmod]
    rcases hr_cases with hr0 | hr1
    · rw [hr0]; simp only [↓reduceIte]
      have hs_eq : s = t / 2 := by simp [s, hr0]
      by_cases hq_even : q % 2 = 0
      · simp only [hq_even, ↓reduceIte, hs_eq]
        unfold mirror
        rw [min_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
        ring
      · simp only [hq_even, ↓reduceIte, hs_eq]
        unfold mirror
        rw [min_eq_right (by linarith [ht.1, ht.2]), max_eq_right (by linarith [ht.1, ht.2])]
        ring
    · rw [hr1]; simp only [one_ne_zero, ↓reduceIte]
      have hs_eq : s = (1 + t) / 2 := by simp [s, hr1]
      by_cases hq_even : q % 2 = 0
      · simp only [hq_even, ↓reduceIte, hs_eq]
        unfold mirror
        rw [min_eq_right (by linarith [ht.1, ht.2]), max_eq_right (by linarith [ht.1, ht.2])]
        ring
      · simp only [hq_even, ↓reduceIte, hs_eq]
        unfold mirror
        rw [min_eq_left (by linarith [ht.1, ht.2]), max_eq_right (by linarith [ht.1, ht.2])]
        ring

/-- Dyadic grid point `k / 2^D` in `[0, 1)`. -/
def dyadicPt (D : ℕ) (k : Fin (2 ^ D)) : ℝ := (k.val : ℝ) / (2 ^ D : ℝ)

theorem dyadicPt_strictMono (D : ℕ) : StrictMono (dyadicPt D) := by
  intro a b hab
  unfold dyadicPt
  have hpos : (0 : ℝ) < (2 ^ D : ℝ) := by positivity
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hpos

/-- At the `2^D` dyadic peaks/valleys `k / 2^D`, `sawtooth D` alternates strictly between `0` and `1`. -/
theorem sawtooth_dyadicPt (D : ℕ) (k : Fin (2 ^ D)) :
    sawtooth D (dyadicPt D k) = if k.val % 2 = 0 then 0 else 1 := by
  have h := sawtooth_on_dyadic_interval D k.val k.isLt (t := 0) ⟨le_rfl, zero_le_one⟩
  simpa [dyadicPt] using h

end SawtoothBasics

/-! ### Exact `Objects.Architecture.Arch` Deep Realizations of `sawtooth D` (`O(D)` & Weight-Shared `O(1)`) -/

section DeepGrammarRealization

private theorem getScalar_reluSpec {m : ℕ} (x : Tensor ℝ [m]) (i : Fin m) :
    Tensor.getScalar (Activation.reluSpec x) i = reluFun (Tensor.getScalar x i) := by
  simp [Activation.reluSpec, Tensor.getScalar_eq_apply, Tensor.map,
    Activation.Math.reluSpec_eq_max, reluFun]

/-- Parameter ABI of the width-3 depth-`D` sawtooth ReLU architecture (`D ≥ 1`). -/
abbrev sawtoothABI (D : ℕ) : List Shape :=
  [[3, 1], [3]] ++ (repPs [[3, 3], [3]] (D - 1) ++ [[1, 3], [1]])

/-- `Objects.Architecture.Arch` term realizing `sawtooth D` via 1 input ReLU layer of width 3,
`D - 1` stacked hidden ReLU layers (`deepReluMlp (D - 1) 3`), and a `3 → 1` linear readout. -/
def sawtoothArch (D : ℕ) : Arch (sawtoothABI D) [[1]] [[1]] :=
  Arch.seq (Arch.post (Ops.linear 1 3) (Ops.act .relu [3])) (deepReluMlpHead (D - 1) 3 1)

/-- Exact parameter count of `sawtoothArch D` computed by `Arch.numParams`: `12 * (D - 1) + 10`. -/
theorem sawtoothArch_numParams (D : ℕ) :
    Arch.numParams (sawtoothABI D) = 12 * (D - 1) + 10 := by
  unfold sawtoothABI
  rw [Arch.numParams_append, Arch.numParams_append, Arch.numParams_repPs]
  simp [Arch.numParams, ParamMap.numParams, Shape.size]
  ring

/-- `sawtoothArch D` has at most `12 * D` parameters for every `D ≥ 1`. -/
theorem sawtoothArch_numParams_le (D : ℕ) (hD : 1 ≤ D) :
    Arch.numParams (sawtoothABI D) ≤ 12 * D := by
  rw [sawtoothArch_numParams]
  omega

/-- Every parameter pack for `sawtoothArch D` yields a `Continuous` and `IsPiecewiseAffine`
tensor map `Tensor ℝ [1] → Tensor ℝ [1]`. -/
theorem sawtoothArch_continuous_and_piecewiseAffine (D : ℕ)
    (p : TensorPack ℝ (sawtoothABI D)) :
    Continuous ((sawtoothArch D).apply p) ∧ IsPiecewiseAffine ((sawtoothArch D).apply p) := by
  let p₁ : TensorPack ℝ [[3, 1], [3]] := (TensorPack.split (ss₁ := [[3, 1], [3]]) p).1
  let p₂ : TensorPack ℝ (repPs [[3, 3], [3]] (D - 1) ++ [[1, 3], [1]]) :=
    (TensorPack.split (ss₁ := [[3, 1], [3]]) p).2
  have hfun : (sawtoothArch D).apply p =
      (deepReluMlpHead (D - 1) 3 1).apply p₂ ∘
        (Arch.post (Ops.linear 1 3) (Ops.act .relu [3])).apply p₁ := by
    funext x
    simp only [sawtoothArch, Arch.apply, Arch.eval_seq, Function.comp_apply]
    have hs : (Arch.post (Ops.linear 1 3) (Ops.act .relu [3])).eval p₁ (.cons x .nil) =
        .cons ((Arch.post (Ops.linear 1 3) (Ops.act .relu [3])).apply p₁ x) .nil :=
      Arch.eval_single _ _ _
    rw [hs]
    rfl
  rw [hfun]
  have hfirst : Continuous ((Arch.post (Ops.linear 1 3) (Ops.act .relu [3])).apply p₁) ∧
      IsPiecewiseAffine ((Arch.post (Ops.linear 1 3) (Ops.act .relu [3])).apply p₁) := by
    match p₁ with
    | .cons wMat (.cons bVec .nil) =>
      change Continuous (Activation.reluSpec ∘ linearSpec ⟨wMat, bVec⟩) ∧
        IsPiecewiseAffine (Activation.reluSpec ∘ linearSpec ⟨wMat, bVec⟩)
      exact ⟨(Proofs.reluSpec_lipschitzWith.comp (Torch.affine_lipschitz ⟨wMat, bVec⟩)).continuous,
        isPiecewiseAffine_comp reluSpec_isPiecewiseAffine (linearSpec_isPiecewiseAffine ⟨wMat, bVec⟩)⟩
  exact ⟨(deepReluMlpHead_continuous (D - 1) 3 1 p₂).comp hfirst.1,
    isPiecewiseAffine_comp (deepReluMlpHead_isPiecewiseAffine (D - 1) 3 1 p₂) hfirst.2⟩

/-- Input layer `Linear 1 3`: maps `[x]` to `[x, x - 1/2, x - 1]`. -/
def sawtoothFirstLayer : LinearSpec ℝ 1 3 where
  weights := Torch.matrix (Matrix.of fun (_ : Fin 3) (_ : Fin 1) => (1 : ℝ))
  bias := Torch.vector fun i : Fin 3 =>
    if i.val = 0 then 0 else if i.val = 1 then -(1 / 2 : ℝ) else -1

/-- Hidden layer `Linear 3 3`: maps `[relu(y), relu(y - 1/2), relu(y - 1)]` to
`[mirror y, mirror y - 1/2, mirror y - 1]`. -/
def sawtoothHiddenLayer : LinearSpec ℝ 3 3 where
  weights := Torch.matrix (Matrix.of fun (_ : Fin 3) (j : Fin 3) =>
    if j.val = 0 then (2 : ℝ) else if j.val = 1 then -4 else 2)
  bias := Torch.vector fun i : Fin 3 =>
    if i.val = 0 then 0 else if i.val = 1 then -(1 / 2 : ℝ) else -1

/-- Readout head `Linear 3 1`: maps `[relu(y), relu(y - 1/2), relu(y - 1)]` to `[mirror y]`. -/
def sawtoothHeadLayer : LinearSpec ℝ 3 1 where
  weights := Torch.matrix (Matrix.of fun (_ : Fin 1) (j : Fin 3) =>
    if j.val = 0 then (2 : ℝ) else if j.val = 1 then -4 else 2)
  bias := Torch.vector (fun _ => 0)

/-- Explicit width-3 ReLU parameter pack for `sawtoothArch D`. -/
def sawtoothPack (D : ℕ) : TensorPack ℝ (sawtoothABI D) :=
  (linearPack sawtoothFirstLayer).append
    ((Arch.stackPack fun _ : Fin (D - 1) => linearPack sawtoothHiddenLayer).append
      (linearPack sawtoothHeadLayer))

/-- Canonical 3-feature ReLU encoding of a scalar `y`: `[relu(y), relu(y - 1/2), relu(y - 1)]`. -/
def mirrorStateTensor (y : ℝ) : Tensor ℝ [3] :=
  Torch.vector fun i : Fin 3 =>
    if i.val = 0 then reluFun y else if i.val = 1 then reluFun (y - 1 / 2) else reluFun (y - 1)

private theorem tensor1d_ext_local {m : ℕ} {x y : Tensor ℝ [m]}
    (h : ∀ i : Fin m, Tensor.getScalar x i = Tensor.getScalar y i) : x = y := by
  apply Tensor.Internal.Rep.ext
  rintro ⟨i, ⟨⟩⟩
  have hi := h i
  simpa [Tensor.getScalar_eq_apply] using hi

private theorem sawtoothFirstLayer_eval (x : ℝ) :
    (Arch.post (Ops.linear 1 3) (Ops.act .relu [3])).apply (linearPack sawtoothFirstLayer)
      (Torch.vector fun _ : Fin 1 => x) = mirrorStateTensor x := by
  apply tensor1d_ext_local
  intro i
  change Tensor.getScalar (Activation.reluSpec (linearSpec sawtoothFirstLayer
    (Torch.vector fun _ : Fin 1 => x))) i = _
  rw [getScalar_reluSpec, Torch.affine_coordinate, mirrorStateTensor, Torch.getScalar_vector]
  simp only [sawtoothFirstLayer, Torch.get2_matrix, Torch.getScalar_vector, Matrix.of_apply,
    Fin.sum_univ_one, one_mul]
  fin_cases i <;> simp [sub_eq_add_neg]

private theorem mirror_sum_three (y : ℝ) :
    (∑ j : Fin 3,
      (if j.val = 0 then (2 : ℝ) else if j.val = 1 then -4 else 2) *
        Tensor.getScalar (mirrorStateTensor y) j) = mirror y := by
  rw [Fin.sum_univ_three]
  simp only [mirrorStateTensor, Torch.getScalar_vector, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  rw [mirror_eq_three_relu y]
  ring

private theorem sawtoothHiddenLayer_eval (y : ℝ) :
    (reluLayer 3).apply (linearPack sawtoothHiddenLayer) (mirrorStateTensor y) =
      mirrorStateTensor (mirror y) := by
  apply tensor1d_ext_local
  intro i
  rw [reluLayer_apply, getScalar_reluSpec, Torch.affine_coordinate]
  simp only [sawtoothHiddenLayer, Torch.get2_matrix, Torch.getScalar_vector, Matrix.of_apply]
  rw [mirror_sum_three y, mirrorStateTensor, Torch.getScalar_vector]
  fin_cases i <;> simp [sub_eq_add_neg]

private theorem sawtoothHeadLayer_eval (y : ℝ) :
    Tensor.getScalar ((Ops.linear 3 1).apply (linearPack sawtoothHeadLayer) (mirrorStateTensor y)) 0 =
      mirror y := by
  change Tensor.getScalar (linearSpec sawtoothHeadLayer (mirrorStateTensor y)) 0 = mirror y
  rw [Torch.affine_coordinate]
  simp only [sawtoothHeadLayer, Torch.get2_matrix, Torch.getScalar_vector, Matrix.of_apply, add_zero]
  exact mirror_sum_three y

private theorem deepReluMlp_sawtooth_state (k : ℕ) (x : ℝ) :
    (deepReluMlp k 3).apply (Arch.stackPack fun _ : Fin k => linearPack sawtoothHiddenLayer)
      (mirrorStateTensor x) = mirrorStateTensor (sawtooth k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ n ih =>
    have hstep : (deepReluMlp (n + 1) 3).apply
        (Arch.stackPack fun _ : Fin (n + 1) => linearPack sawtoothHiddenLayer)
        (mirrorStateTensor x) =
        (deepReluMlp n 3).apply
          (Arch.stackPack fun _ : Fin n => linearPack sawtoothHiddenLayer)
          ((reluLayer 3).apply (linearPack sawtoothHiddenLayer) (mirrorStateTensor x)) :=
      Arch.apply_seq_append (reluLayer 3) (deepReluMlp n 3)
        (linearPack sawtoothHiddenLayer)
        (Arch.stackPack fun _ : Fin n => linearPack sawtoothHiddenLayer)
        (mirrorStateTensor x)
    rw [hstep, sawtoothHiddenLayer_eval x, ih (mirror x)]
    have hit : sawtooth n (mirror x) = sawtooth (n + 1) x := by
      unfold sawtooth
      exact (Function.iterate_succ_apply mirror n x).symm
    rw [hit]

/-- **Deep Upper Bound (Exact Realization in `Objects.Architecture.Arch`)**:
for every depth `D ≥ 1`, `sawtoothArch D` with `sawtoothPack D` computes `sawtooth D x`
identically for every `x : ℝ`, using width `3` and `12 * (D - 1) + 10` parameters. -/
theorem sawtoothArch_eval_exact (D : ℕ) (hD : 1 ≤ D) (x : ℝ) :
    evalArch1D (sawtoothArch D) (sawtoothPack D) x = sawtooth D x := by
  unfold evalArch1D sawtoothArch sawtoothPack
  rw [Arch.apply_seq_append, sawtoothFirstLayer_eval x]
  rw [deepReluMlpHead, Arch.apply_seq_append, deepReluMlp_sawtooth_state (D - 1) x,
    sawtoothHeadLayer_eval (sawtooth (D - 1) x)]
  rw [← sawtooth_succ (D - 1) x]
  have hsub : D - 1 + 1 = D := Nat.sub_add_cancel hD
  rw [hsub]

/-- Weight-shared `D`-fold iteration of the 3-unit mirror MLP `Zoo.mlp 1 3 1` (`10` unique params). -/
def sawtoothSharedArch (D : ℕ) : Arch (NN.GraphSpec.Models.mlpParams 1 3 1) [[1]] [[1]] :=
  Arch.iterate (Zoo.mlp 1 3 1) D

/-- Parameter pack for the single-block mirror MLP `Zoo.mlp 1 3 1`. -/
def mirrorMlpPack : TensorPack ℝ (NN.GraphSpec.Models.mlpParams 1 3 1) :=
  .cons sawtoothFirstLayer.weights (.cons sawtoothFirstLayer.bias
    (.cons sawtoothHeadLayer.weights (.cons sawtoothHeadLayer.bias .nil)))

theorem mirrorMlp_eval_exact (x : ℝ) :
    (Zoo.mlp 1 3 1).apply mirrorMlpPack (Torch.vector fun _ : Fin 1 => x) =
      Torch.vector (fun _ : Fin 1 => mirror x) := by
  apply tensor1d_ext_local
  intro i
  fin_cases i
  rw [Torch.getScalar_vector]
  change Tensor.getScalar (linearSpec sawtoothHeadLayer
    (Activation.reluSpec (linearSpec sawtoothFirstLayer
      (Torch.vector fun _ : Fin 1 => x)))) 0 = mirror x
  have h1 : Activation.reluSpec (linearSpec sawtoothFirstLayer
      (Torch.vector fun _ : Fin 1 => x)) = mirrorStateTensor x :=
    sawtoothFirstLayer_eval x
  rw [h1]
  exact sawtoothHeadLayer_eval x

/-- Weight-shared `sawtoothSharedArch D` computes `sawtooth D` globally on `ℝ` with `10` unique
parameters (`Arch.numParams = 10`). -/
theorem sawtoothSharedArch_eval_exact (D : ℕ) (x : ℝ) :
    evalArch1D (sawtoothSharedArch D) mirrorMlpPack x = sawtooth D x ∧
    Arch.numParams (NN.GraphSpec.Models.mlpParams 1 3 1) = 10 := by
  refine ⟨?_, ?_⟩
  · unfold evalArch1D sawtoothSharedArch Arch.apply
    rw [Arch.eval_iterate]
    have hiter : ∀ k : ℕ, ∀ y : ℝ,
        (fun z => (Zoo.mlp 1 3 1).eval mirrorMlpPack z)^[k]
          (.cons (Torch.vector fun _ : Fin 1 => y) .nil) =
        .cons (Torch.vector fun _ : Fin 1 => sawtooth k y) .nil := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ n ih =>
        intro y
        rw [Function.iterate_succ_apply', ih y, Arch.eval_single, mirrorMlp_eval_exact,
          ← sawtooth_succ]
    rw [hiter D x]
    exact Torch.getScalar_vector (fun _ : Fin 1 => sawtooth D x) (0 : Fin 1)
  · simp [NN.GraphSpec.Models.mlpParams, Arch.numParams, ParamMap.numParams, Shape.size]

/-- Multi-resource `CostVector` (`Objects.Architecture.CostVector.dense`) for `sawtoothArch D`. -/
def sawtoothCost (D : ℕ) : CostVector :=
  CostVector.dense
    ((12 * (D - 1) + 10 : ℕ) : ℝ≥0∞)
    ((24 * (D - 1) + 20 : ℕ) : ℝ≥0∞)
    ((12 * (D - 1) + 13 : ℕ) : ℝ≥0∞)
    ((D + 1 : ℕ) : ℝ≥0∞)
    0

/-- **Deep Sawtooth Cost, Exact `0` Discrete Error, and Exact `0` Continuous `L₁` Error**: -/
theorem sawtoothArch_zero_error_and_cost (D : ℕ) (hD : 1 ≤ D) :
    (sawtoothCost D).params = (Arch.numParams (sawtoothABI D) : ℝ≥0∞) ∧
    (sawtoothCost D).params ≤ ((12 * D : ℕ) : ℝ≥0∞) ∧
    (∀ k : Fin (2 ^ D),
      evalArch1D (sawtoothArch D) (sawtoothPack D) (dyadicPt D k) = sawtooth D (dyadicPt D k)) ∧
    (∫ x in Set.Icc (0 : ℝ) 1,
      |evalArch1D (sawtoothArch D) (sawtoothPack D) x - sawtooth D x| = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sawtoothArch_numParams]; rfl
  · exact Nat.cast_le.mpr (by omega)
  · intro k
    exact sawtoothArch_eval_exact D hD (dyadicPt D k)
  · have hzero : (fun x : ℝ => |evalArch1D (sawtoothArch D) (sawtoothPack D) x - sawtooth D x|) =
        fun _ => (0 : ℝ) := by
      funext x
      rw [sawtoothArch_eval_exact D hD x, sub_self, abs_zero]
    rw [hzero]
    simp

end DeepGrammarRealization

/-! ### Shallow & Multi-Layer ReLU Network Classes + `HasBreakpoints` Piece Bounds -/

section BreakpointsSpecialization

/-- 1-hidden-layer (depth-2) ReLU network of width `m` on `ℝ`. -/
structure ShallowReLUNet (m : ℕ) where
  bias : ℝ
  outW : Fin m → ℝ
  inW : Fin m → ℝ
  inB : Fin m → ℝ

def ShallowReLUNet.eval {m : ℕ} (net : ShallowReLUNet m) : ℝ → ℝ :=
  fun x => net.bias + ∑ j : Fin m, net.outW j * reluFun (net.inW j * x + net.inB j)

theorem ShallowReLUNet.continuous {m : ℕ} (net : ShallowReLUNet m) : Continuous net.eval := by
  unfold ShallowReLUNet.eval
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul (reluFun_continuous.comp
    ((continuous_const.mul continuous_id).add continuous_const))

/-- Every width-`m` 1-hidden-layer ReLU network has at most `m` breakpoints (`m + 1` affine pieces). -/
theorem ShallowReLUNet.hasBreakpoints {m : ℕ} (net : ShallowReLUNet m) :
    ∃ S : Finset ℝ, S.card ≤ m ∧ HasBreakpoints net.eval S := by
  let S_unit : Fin m → Finset ℝ := fun j =>
    Classical.choose (hasBreakpoints_relu_comp (hasBreakpoints_affine (net.inW j) (net.inB j)))
  have hcard : ∀ j : Fin m, (S_unit j).card ≤ 1 := fun j => by
    simpa [S_unit] using
      (Classical.choose_spec
        (hasBreakpoints_relu_comp (hasBreakpoints_affine (net.inW j) (net.inB j)))).1
  have hbp : ∀ j : Fin m,
      HasBreakpoints (fun x => reluFun (net.inW j * x + net.inB j)) (S_unit j) := fun j => by
    simpa [S_unit] using
      (Classical.choose_spec
        (hasBreakpoints_relu_comp (hasBreakpoints_affine (net.inW j) (net.inB j)))).2
  let S : Finset ℝ := Finset.univ.biUnion S_unit
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ ∑ j : Fin m, (S_unit j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun j _ => hcard j
      _ = m := by simp
  · have hsum := hasBreakpoints_finset_sum Finset.univ
      (fun j x => net.outW j * reluFun (net.inW j * x + net.inB j)) S_unit
      (fun j _ => hasBreakpoints_smul (net.outW j) (hbp j))
    have hadd := hasBreakpoints_add (hasBreakpoints_const net.bias) hsum
    rw [Finset.empty_union] at hadd
    exact hadd

/-- Every parameter pack of `Objects.Architecture.Zoo.mlp 1 m 1` evaluates identically to a
`ShallowReLUNet m`. -/
def shallowReLUNetOfGrammarMLP {m : ℕ}
    (p : TensorPack ℝ (NN.GraphSpec.Models.mlpParams 1 m 1)) : ShallowReLUNet m :=
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    { bias := Tensor.getScalar b₂ 0
      outW := fun j => Tensor.get2 w₂ 0 j
      inW := fun j => Tensor.get2 w₁ j 0
      inB := fun j => Tensor.getScalar b₁ j }

theorem grammarMLP_eval_eq_shallow {m : ℕ}
    (p : TensorPack ℝ (NN.GraphSpec.Models.mlpParams 1 m 1)) (x : ℝ) :
    evalArch1D (Zoo.mlp 1 m 1) p x = (shallowReLUNetOfGrammarMLP p).eval x := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    unfold evalArch1D shallowReLUNetOfGrammarMLP ShallowReLUNet.eval
    change Tensor.getScalar (linearSpec ⟨w₂, b₂⟩ (Activation.reluSpec (linearSpec ⟨w₁, b₁⟩
      (Torch.vector fun _ : Fin 1 => x)))) 0 = _
    rw [Torch.affine_coordinate]
    have hsum : (∑ j : Fin m, Tensor.get2 w₂ 0 j *
        Tensor.getScalar (Activation.reluSpec (linearSpec ⟨w₁, b₁⟩
          (Torch.vector fun _ : Fin 1 => x))) j) =
        ∑ j : Fin m, Tensor.get2 w₂ 0 j *
          reluFun (Tensor.get2 w₁ j 0 * x + Tensor.getScalar b₁ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [getScalar_reluSpec, Torch.affine_coordinate]
      simp [Torch.getScalar_vector]
    rw [hsum, add_comm]
    rfl

/-- General `(L + 1)`-hidden-layer width-`m` 1D ReLU network. -/
structure DeepReLUNet1D (L m : ℕ) where
  firstW : Fin m → ℝ
  firstB : Fin m → ℝ
  hiddenW : Fin L → Fin m → Fin m → ℝ
  hiddenB : Fin L → Fin m → ℝ
  outW : Fin m → ℝ
  outB : ℝ

def DeepReLUNet1D.evalHidden {L m : ℕ} (net : DeepReLUNet1D L m) :
    (k : ℕ) → k ≤ L → ℝ → (Fin m → ℝ)
  | 0, _, x => fun r => reluFun (net.firstW r * x + net.firstB r)
  | k + 1, hk, x =>
    let prev := net.evalHidden k (Nat.le_of_succ_le hk) x
    fun r => reluFun (net.hiddenB ⟨k, hk⟩ r + ∑ j : Fin m, net.hiddenW ⟨k, hk⟩ r j * prev j)

def DeepReLUNet1D.eval {L m : ℕ} (net : DeepReLUNet1D L m) : ℝ → ℝ :=
  fun x => net.outB + ∑ r : Fin m, net.outW r * net.evalHidden L le_rfl x r

theorem DeepReLUNet1D.evalHidden_continuous {L m : ℕ} (net : DeepReLUNet1D L m) :
    ∀ (k : ℕ) (hk : k ≤ L) (r : Fin m), Continuous (fun x => net.evalHidden k hk x r) := by
  intro k
  induction k with
  | zero =>
    intro _ r
    exact reluFun_continuous.comp ((continuous_const.mul continuous_id).add continuous_const)
  | succ k ih =>
    intro hk r
    have hih := fun j => ih (Nat.le_of_succ_le hk) j
    exact reluFun_continuous.comp (continuous_const.add
      (continuous_finsetSum _ fun j _ => continuous_const.mul (hih j)))

theorem DeepReLUNet1D.continuous {L m : ℕ} (net : DeepReLUNet1D L m) : Continuous net.eval :=
  continuous_const.add (continuous_finsetSum _ fun r _ =>
    continuous_const.mul (net.evalHidden_continuous L le_rfl r))

/-- Sharp layerwise breakpoint bound: after `k + 1` hidden ReLU layers of width `m`, all `m`
hidden coordinates share a breakpoint set `S` with `S.card + 1 ≤ (m + 1) ^ (k + 1)`. -/
theorem DeepReLUNet1D.evalHidden_hasBreakpoints {L m : ℕ} (net : DeepReLUNet1D L m) :
    ∀ (k : ℕ) (hk : k ≤ L), ∃ S : Finset ℝ, S.card + 1 ≤ (m + 1) ^ (k + 1) ∧
      ∀ r : Fin m, HasBreakpoints (fun x => net.evalHidden k hk x r) S := by
  intro k
  induction k with
  | zero =>
    intro _
    let S_unit : Fin m → Finset ℝ := fun r =>
      Classical.choose (hasBreakpoints_relu_comp (hasBreakpoints_affine (net.firstW r) (net.firstB r)))
    have hcard : ∀ r : Fin m, (S_unit r).card ≤ 1 := fun r => by
      simpa [S_unit] using
        (Classical.choose_spec
          (hasBreakpoints_relu_comp (hasBreakpoints_affine (net.firstW r) (net.firstB r)))).1
    have hbp : ∀ r : Fin m,
        HasBreakpoints (fun x => reluFun (net.firstW r * x + net.firstB r)) (S_unit r) :=
      fun r => by
        simpa [S_unit] using
          (Classical.choose_spec
            (hasBreakpoints_relu_comp (hasBreakpoints_affine (net.firstW r) (net.firstB r)))).2
    let S : Finset ℝ := Finset.univ.biUnion S_unit
    refine ⟨S, ?_, fun r => ?_⟩
    · have hle : S.card ≤ m := by
        calc S.card ≤ ∑ r : Fin m, (S_unit r).card := Finset.card_biUnion_le
          _ ≤ ∑ _r : Fin m, 1 := Finset.sum_le_sum fun r _ => hcard r
          _ = m := by simp
      simpa [pow_one] using Nat.add_le_add_right hle 1
    · exact hasBreakpoints_mono (Finset.subset_biUnion_of_mem S_unit (Finset.mem_univ r)) (hbp r)
  | succ k ih =>
    intro hk
    obtain ⟨S_prev, hcard_prev, hbp_prev⟩ := ih (Nat.le_of_succ_le hk)
    have hpre : ∀ r : Fin m,
        HasBreakpoints (fun x => net.hiddenB ⟨k, hk⟩ r +
          ∑ j : Fin m, net.hiddenW ⟨k, hk⟩ r j * net.evalHidden k (Nat.le_of_succ_le hk) x j)
          S_prev := by
      intro r
      have hsum := hasBreakpoints_finset_sum Finset.univ
        (fun j x => net.hiddenW ⟨k, hk⟩ r j * net.evalHidden k (Nat.le_of_succ_le hk) x j)
        (fun _ => S_prev)
        (fun j _ => hasBreakpoints_smul _ (hbp_prev j))
      have hsub : (Finset.univ : Finset (Fin m)).biUnion (fun _ => S_prev) ⊆ S_prev := by
        intro s hs
        rcases Finset.mem_biUnion.mp hs with ⟨_, _, hmem⟩
        exact hmem
      have hsum' := hasBreakpoints_mono hsub hsum
      have hadd := hasBreakpoints_add (hasBreakpoints_const (net.hiddenB ⟨k, hk⟩ r)) hsum'
      simpa using hadd
    let S_new : Fin m → Finset ℝ := fun r =>
      Classical.choose (hasBreakpoints_relu_comp (hpre r))
    have hcard_new : ∀ r : Fin m, (S_new r).card ≤ S_prev.card + 1 := fun r =>
      (Classical.choose_spec (hasBreakpoints_relu_comp (hpre r))).1
    have hbp_new : ∀ r : Fin m,
        HasBreakpoints (fun x => net.evalHidden (k + 1) hk x r) (S_prev ∪ S_new r) :=
      fun r => (Classical.choose_spec (hasBreakpoints_relu_comp (hpre r))).2
    let S : Finset ℝ := S_prev ∪ Finset.univ.biUnion S_new
    refine ⟨S, ?_, fun r => ?_⟩
    · have hle : S.card ≤ S_prev.card + m * (S_prev.card + 1) := by
        calc S.card ≤ S_prev.card + (Finset.univ.biUnion S_new).card := Finset.card_union_le _ _
          _ ≤ S_prev.card + ∑ r : Fin m, (S_new r).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ S_prev.card + ∑ _r : Fin m, (S_prev.card + 1) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun r _ => hcard_new r) _
          _ = S_prev.card + m * (S_prev.card + 1) := by simp
      calc S.card + 1 ≤ (S_prev.card + m * (S_prev.card + 1)) + 1 := Nat.add_le_add_right hle 1
        _ = (m + 1) * (S_prev.card + 1) := by ring
        _ ≤ (m + 1) * (m + 1) ^ (k + 1) := Nat.mul_le_mul_left (m + 1) hcard_prev
        _ = (m + 1) ^ (k + 2) := by ring
    · refine hasBreakpoints_mono ?_ (hbp_new r)
      exact Finset.union_subset_union_right
        (Finset.subset_biUnion_of_mem S_new (Finset.mem_univ r))

/-- Every `DeepReLUNet1D L m` has at most `(m + 1) ^ (L + 1)` affine pieces. -/
theorem DeepReLUNet1D.hasBreakpoints {L m : ℕ} (net : DeepReLUNet1D L m) :
    ∃ S : Finset ℝ, S.card + 1 ≤ (m + 1) ^ (L + 1) ∧ HasBreakpoints net.eval S := by
  obtain ⟨S, hcard, hbp⟩ := net.evalHidden_hasBreakpoints L le_rfl
  refine ⟨S, hcard, ?_⟩
  have hsum := hasBreakpoints_finset_sum Finset.univ
    (fun r x => net.outW r * net.evalHidden L le_rfl x r) (fun _ => S)
    (fun r _ => hasBreakpoints_smul _ (hbp r))
  have hsub : (Finset.univ : Finset (Fin m)).biUnion (fun _ => S) ⊆ S := by
    intro s hs; rcases Finset.mem_biUnion.mp hs with ⟨_, _, hmem⟩; exact hmem
  have hadd := hasBreakpoints_add (hasBreakpoints_const net.outB) (hasBreakpoints_mono hsub hsum)
  rw [Finset.empty_union] at hadd
  exact hadd

end BreakpointsSpecialization

/-! ### Exponential Shallow, Deep, and General `IsReLUArch` Lower Bounds -/

section ExponentialLowerBounds

/-- Number of dyadic peaks/valleys `k / 2^D` where `g(x) ≥ 1/2` disagrees with `sawtooth D`. -/
def dyadicMisclassCount (D : ℕ) (g : ℝ → ℝ) : ℕ :=
  (Finset.univ.filter fun k : Fin (2 ^ D) =>
    (k.val % 2 = 0 ∧ (1 / 2 : ℝ) ≤ g (dyadicPt D k)) ∨
    (k.val % 2 = 1 ∧ g (dyadicPt D k) < 1 / 2)).card

/-- Discrete classification error rate on the `2^D` dyadic peaks/valleys `k / 2^D`. -/
def dyadicMisclassRate (D : ℕ) (g : ℝ → ℝ) : ℝ :=
  (dyadicMisclassCount D g : ℝ) / (2 ^ D : ℝ)

private theorem isAffineOn_bucket_local {p : ℝ → ℝ} {S : Finset ℝ} (hp : HasBreakpoints p S)
    (j : ℕ) : IsAffineOn p {x : ℝ | bpBucket S x = j} := by
  by_cases hpair : ∃ u v : ℝ, bpBucket S u = j ∧ bpBucket S v = j ∧ u < v
  · obtain ⟨u, v, hu, hv, huv⟩ := hpair
    have huv_no : ∀ s ∈ S, ¬(u < s ∧ s < v) := by
      intro s hs ⟨h1, h2⟩
      exact no_bp_between_of_bpBucket_eq (le_of_lt huv) (hu.trans hv.symm) s hs ⟨le_of_lt h1, h2⟩
    obtain ⟨m, c, hmc⟩ := hp u v (le_of_lt huv) huv_no
    refine ⟨m, c, fun z hz => ?_⟩
    let a : ℝ := min u z
    let b : ℝ := max v z
    have hab : a ≤ b := le_trans (min_le_left u z) (le_trans (le_of_lt huv) (le_max_left v z))
    have hz' : bpBucket S z = j := hz
    have ha_b : bpBucket S a = j := by
      rcases min_cases u z with ⟨h, _⟩ | ⟨h, _⟩
      · simp [a, h, hu]
      · simp [a, h, hz']
    have hb_b : bpBucket S b = j := by
      rcases max_cases v z with ⟨h, _⟩ | ⟨h, _⟩
      · simp [b, h, hv]
      · simp [b, h, hz']
    have hab_no : ∀ s ∈ S, ¬(a < s ∧ s < b) := by
      intro s hs ⟨h1, h2⟩
      exact no_bp_between_of_bpBucket_eq hab (ha_b.trans hb_b.symm) s hs ⟨le_of_lt h1, h2⟩
    obtain ⟨m', c', hmc'⟩ := hp a b hab hab_no
    have hu_mem : u ∈ Set.Icc a b := ⟨min_le_left u z, le_trans (le_of_lt huv) (le_max_left v z)⟩
    have hv_mem : v ∈ Set.Icc a b := ⟨le_trans (min_le_left u z) (le_of_lt huv), le_max_left v z⟩
    have hz_mem : z ∈ Set.Icc a b := ⟨min_le_right u z, le_max_right v z⟩
    have heq_u : m * u + c = m' * u + c' :=
      (hmc u ⟨le_rfl, le_of_lt huv⟩).symm.trans (hmc' u hu_mem)
    have heq_v : m * v + c = m' * v + c' :=
      (hmc v ⟨le_of_lt huv, le_rfl⟩).symm.trans (hmc' v hv_mem)
    have hm_eq : m' = m := by
      have hdiff : (m - m') * (v - u) = 0 := by linarith
      have hv_ne : v - u ≠ 0 := by linarith
      have := (mul_eq_zero.mp hdiff).resolve_right hv_ne
      linarith
    have hc_eq : c' = c := by rw [hm_eq] at heq_u; linarith
    rw [hmc' z hz_mem, hm_eq, hc_eq]
  · push Not at hpair
    by_cases hne : ∃ x₀ : ℝ, bpBucket S x₀ = j
    · obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨0, p x₀, fun z hz => ?_⟩
      have hzx : z = x₀ := by
        have h1 : x₀ ≤ z := hpair z x₀ hz hx₀
        have h2 : z ≤ x₀ := hpair x₀ z hx₀ hz
        linarith
      rw [hzx]; ring
    · push Not at hne
      exact ⟨0, 0, fun z hz => False.elim (hne z hz)⟩

private lemma interval_parity_exact (p L : ℕ) :
    ((Finset.Ico p (p + L)).filter (fun n => n % 2 = 0)).card = (L + (1 - p % 2)) / 2 ∧
    ((Finset.Ico p (p + L)).filter (fun n => n % 2 = 1)).card = (L + p % 2) / 2 := by
  induction L with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
    omega
  | succ k ih =>
    have hsplit : Finset.Ico p (p + (k + 1)) = insert (p + k) (Finset.Ico p (p + k)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : p + k ∉ Finset.Ico p (p + k) := by simp
    rw [hsplit]
    by_cases hpar : (p + k) % 2 = 0
    · have hne1 : (p + k) % 2 ≠ 1 := by omega
      have hf0 : (insert (p + k) (Finset.Ico p (p + k))).filter (fun n => n % 2 = 0) =
          insert (p + k) ((Finset.Ico p (p + k)).filter (fun n => n % 2 = 0)) := by
        simp only [Finset.filter_insert, hpar, ↓reduceIte]
      have hf1 : (insert (p + k) (Finset.Ico p (p + k))).filter (fun n => n % 2 = 1) =
          (Finset.Ico p (p + k)).filter (fun n => n % 2 = 1) := by
        simp only [Finset.filter_insert, hne1, ↓reduceIte]
      rw [hf0, hf1, Finset.card_insert_of_notMem (by simp [hnotmem])]
      omega
    · have hpar1 : (p + k) % 2 = 1 := by omega
      have hf0 : (insert (p + k) (Finset.Ico p (p + k))).filter (fun n => n % 2 = 0) =
          (Finset.Ico p (p + k)).filter (fun n => n % 2 = 0) := by
        simp only [Finset.filter_insert, hpar, ↓reduceIte]
      have hf1 : (insert (p + k) (Finset.Ico p (p + k))).filter (fun n => n % 2 = 1) =
          insert (p + k) ((Finset.Ico p (p + k)).filter (fun n => n % 2 = 1)) := by
        simp only [Finset.filter_insert, hpar1, ↓reduceIte]
      rw [hf0, hf1, Finset.card_insert_of_notMem (by simp [hnotmem])]
      omega

private lemma interval_parity_bound (p L : ℕ) :
    L ≤ 2 * ((Finset.Ico p (p + L)).filter (fun n => n % 2 = 0)).card + 1 ∧
    L ≤ 2 * ((Finset.Ico p (p + L)).filter (fun n => n % 2 = 1)).card + 1 := by
  have hex := interval_parity_exact p L
  omega

private lemma contiguous_fin_parity_bound {N : ℕ} (C : Finset (Fin N))
    (hcont : ∀ a b c : Fin N, a ∈ C → c ∈ C → a ≤ b → b ≤ c → b ∈ C) :
    C.card ≤ 2 * (C.filter (fun k => k.val % 2 = 0)).card + 1 ∧
    C.card ≤ 2 * (C.filter (fun k => k.val % 2 = 1)).card + 1 := by
  by_cases hne : C.Nonempty
  · let p : Fin N := C.min' hne
    let q : Fin N := C.max' hne
    have hp_mem : p ∈ C := Finset.min'_mem C hne
    have hq_mem : q ∈ C := Finset.max'_mem C hne
    have hpq : p.val ≤ q.val := Finset.min'_le C q hq_mem
    let L : ℕ := q.val - p.val + 1
    have himg : C.image Fin.val = Finset.Ico p.val (p.val + L) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have h1 : p.val ≤ k.val := Finset.min'_le C k hk
        have h2 : k.val ≤ q.val := Finset.le_max' C k hk
        omega
      · intro ⟨h1, h2⟩
        have hn_lt : n < N := lt_of_le_of_lt (by omega : n ≤ q.val) q.isLt
        have hle1 : p ≤ ⟨n, hn_lt⟩ := h1
        have hle2 : ⟨n, hn_lt⟩ ≤ q := show n ≤ q.val by omega
        refine ⟨⟨n, hn_lt⟩, hcont p ⟨n, hn_lt⟩ q hp_mem hq_mem hle1 hle2, rfl⟩
    have hcard_C : C.card = L := by
      have h1 : (C.image Fin.val).card = C.card := Finset.card_image_of_injective C Fin.val_injective
      rw [← h1, himg, Nat.card_Ico]; omega
    have hcard_par : ∀ r : ℕ,
        (C.filter (fun k => k.val % 2 = r)).card =
          ((Finset.Ico p.val (p.val + L)).filter (fun n => n % 2 = r)).card := by
      intro r
      rw [← himg]
      have hfeq : (C.filter (fun k => k.val % 2 = r)).image Fin.val =
          (C.image Fin.val).filter (fun n => n % 2 = r) := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨k, ⟨hk, hkr⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hkr⟩
        · rintro ⟨⟨k, hk, rfl⟩, hkr⟩; exact ⟨k, ⟨hk, hkr⟩, rfl⟩
      rw [← hfeq]
      exact (Finset.card_image_of_injective _ Fin.val_injective).symm
    rw [hcard_C, hcard_par 0, hcard_par 1]
    exact interval_parity_bound p.val L
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- On any interval where `g` is affine, `g` cannot cross threshold `τ` twice across three
strictly increasing points. -/
theorem affine_crossings_le_one {g : ℝ → ℝ} {I : Set ℝ} (hg : IsAffineOn g I)
    (τ : ℝ) {x₁ x₂ x₃ : ℝ} (h₁ : x₁ ∈ I) (h₂ : x₂ ∈ I) (h₃ : x₃ ∈ I)
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    ¬((g x₁ < τ ∧ τ ≤ g x₂ ∧ g x₃ < τ) ∨ (τ ≤ g x₁ ∧ g x₂ < τ ∧ τ ≤ g x₃)) := by
  obtain ⟨m, c, hmc⟩ := hg
  rw [hmc x₁ h₁, hmc x₂ h₂, hmc x₃ h₃]
  rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
  · have h1 : 0 < m * (x₂ - x₁) := by linarith
    have h2 : m * (x₃ - x₂) < 0 := by linarith
    have hm_pos : 0 < m := by nlinarith
    nlinarith
  · have h1 : m * (x₂ - x₁) < 0 := by linarith
    have h2 : 0 < m * (x₃ - x₂) := by linarith
    have hm_neg : m < 0 := by nlinarith
    nlinarith

/-- **Exact Discrete Classification Lower Bound for Piecewise-Affine Functions**:
any `g : ℝ → ℝ` with breakpoint set `S` (`HasBreakpoints g S`) misclassifies at least
`2^(D - 1) - (S.card + 1)` of the `2^D` dyadic peaks/valleys `k / 2^D`. -/
theorem dyadicMisclassCount_lower_bound {D : ℕ} {g : ℝ → ℝ} {S : Finset ℝ}
    (hg : HasBreakpoints g S) :
    2 ^ D ≤ 2 * dyadicMisclassCount D g + 2 * (S.card + 1) := by
  let F : Fin (S.card + 1) → Finset (Fin (2 ^ D)) := fun j =>
    Finset.univ.filter fun k : Fin (2 ^ D) => bpBucket S (dyadicPt D k) = j.val
  let E : Finset (Fin (2 ^ D)) := Finset.univ.filter fun k : Fin (2 ^ D) =>
    (k.val % 2 = 0 ∧ (1 / 2 : ℝ) ≤ g (dyadicPt D k)) ∨
    (k.val % 2 = 1 ∧ g (dyadicPt D k) < 1 / 2)
  have hpart : ∀ j : Fin (S.card + 1), (F j).card ≤ 2 * (F j ∩ E).card + 2 := by
    intro j
    have hF_cont : ∀ a b c : Fin (2 ^ D), a ∈ F j → c ∈ F j → a ≤ b → b ≤ c → b ∈ F j := by
      intro a b c ha hc hab hbc
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc ⊢
      have h1 : bpBucket S (dyadicPt D a) ≤ bpBucket S (dyadicPt D b) :=
        bpBucket_mono S ((dyadicPt_strictMono D).monotone hab)
      have h2 : bpBucket S (dyadicPt D b) ≤ bpBucket S (dyadicPt D c) :=
        bpBucket_mono S ((dyadicPt_strictMono D).monotone hbc)
      omega
    obtain ⟨m, c₀, hmc⟩ := isAffineOn_bucket_local hg j.val
    let A : Finset (Fin (2 ^ D)) := (F j).filter fun k => g (dyadicPt D k) < 1 / 2
    let B : Finset (Fin (2 ^ D)) := (F j).filter fun k => (1 / 2 : ℝ) ≤ g (dyadicPt D k)
    have hA_cont : ∀ a b c : Fin (2 ^ D), a ∈ A → c ∈ A → a ≤ b → b ≤ c → b ∈ A := by
      intro a b c ha hc hab hbc
      simp only [A, Finset.mem_filter] at ha hc ⊢
      have hbF : b ∈ F j := hF_cont a b c ha.1 hc.1 hab hbc
      refine ⟨hbF, ?_⟩
      have ha_eq : g (dyadicPt D a) = m * dyadicPt D a + c₀ :=
        hmc (dyadicPt D a) (by simpa [F] using ha.1)
      have hb_eq : g (dyadicPt D b) = m * dyadicPt D b + c₀ :=
        hmc (dyadicPt D b) (by simpa [F] using hbF)
      have hc_eq : g (dyadicPt D c) = m * dyadicPt D c + c₀ :=
        hmc (dyadicPt D c) (by simpa [F] using hc.1)
      have hxa : dyadicPt D a ≤ dyadicPt D b := (dyadicPt_strictMono D).monotone hab
      have hxb : dyadicPt D b ≤ dyadicPt D c := (dyadicPt_strictMono D).monotone hbc
      rcases le_or_gt 0 m with hm | hm
      · nlinarith [mul_le_mul_of_nonneg_left hxb hm]
      · nlinarith [mul_le_mul_of_nonpos_left hxa (le_of_lt hm)]
    have hB_cont : ∀ a b c : Fin (2 ^ D), a ∈ B → c ∈ B → a ≤ b → b ≤ c → b ∈ B := by
      intro a b c ha hc hab hbc
      simp only [B, Finset.mem_filter] at ha hc ⊢
      have hbF : b ∈ F j := hF_cont a b c ha.1 hc.1 hab hbc
      refine ⟨hbF, ?_⟩
      have ha_eq : g (dyadicPt D a) = m * dyadicPt D a + c₀ :=
        hmc (dyadicPt D a) (by simpa [F] using ha.1)
      have hb_eq : g (dyadicPt D b) = m * dyadicPt D b + c₀ :=
        hmc (dyadicPt D b) (by simpa [F] using hbF)
      have hc_eq : g (dyadicPt D c) = m * dyadicPt D c + c₀ :=
        hmc (dyadicPt D c) (by simpa [F] using hc.1)
      have hxa : dyadicPt D a ≤ dyadicPt D b := (dyadicPt_strictMono D).monotone hab
      have hxb : dyadicPt D b ≤ dyadicPt D c := (dyadicPt_strictMono D).monotone hbc
      rcases le_or_gt 0 m with hm | hm
      · nlinarith [mul_le_mul_of_nonneg_left hxa hm]
      · nlinarith [mul_le_mul_of_nonpos_left hxb (le_of_lt hm)]
    have hA_bd := (contiguous_fin_parity_bound A hA_cont).2
    have hB_bd := (contiguous_fin_parity_bound B hB_cont).1
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
    have hAB_union : A ∪ B = F j := by
      ext k; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_or_ge (g (dyadicPt D k)) (1 / 2) with hlt | hge
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hge⟩
    have hF_card : (F j).card = A.card + B.card := by
      rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj]
    have hEA_sub : A.filter (fun k => k.val % 2 = 1) ∪ B.filter (fun k => k.val % 2 = 0) ⊆
        F j ∩ E := by
      intro k hk
      simp only [Finset.mem_union, Finset.mem_filter, A, B, E, Finset.mem_inter,
        Finset.mem_univ, true_and] at hk ⊢
      rcases hk with ⟨⟨hF, hlt⟩, hodd⟩ | ⟨⟨hF, hge⟩, heven⟩
      · exact ⟨hF, Or.inr ⟨hodd, hlt⟩⟩
      · exact ⟨hF, Or.inl ⟨heven, hge⟩⟩
    have hEA_disj : Disjoint (A.filter (fun k => k.val % 2 = 1))
        (B.filter (fun k => k.val % 2 = 0)) := by
      refine Finset.disjoint_left.mpr fun k h1 h2 => ?_
      simp only [Finset.mem_filter] at h1 h2
      omega
    have hE_ge : (A.filter (fun k => k.val % 2 = 1)).card +
        (B.filter (fun k => k.val % 2 = 0)).card ≤ (F j ∩ E).card := by
      rw [← Finset.card_union_of_disjoint hEA_disj]
      exact Finset.card_le_card hEA_sub
    omega
  have hsum_F : ∑ j : Fin (S.card + 1), (F j).card = 2 ^ D := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (2 ^ D))))
      (t := (Finset.univ : Finset (Fin (S.card + 1))))
      (f := fun k : Fin (2 ^ D) =>
        (⟨bpBucket S (dyadicPt D k), Nat.lt_succ_of_le (bpBucket_le S _)⟩ : Fin (S.card + 1)))
      (fun k _ => Finset.mem_univ _)
    have hfib : ∀ j : Fin (S.card + 1),
        (Finset.univ.filter fun k : Fin (2 ^ D) =>
          (⟨bpBucket S (dyadicPt D k), Nat.lt_succ_of_le (bpBucket_le S _)⟩ : Fin (S.card + 1)) = j) =
        F j := by
      intro j; ext k; simp [F, Fin.ext_iff]
    simp only [hfib] at this
    rw [← this, Finset.card_univ, Fintype.card_fin]
  have hsum_FE : ∑ j : Fin (S.card + 1), (F j ∩ E).card = dyadicMisclassCount D g := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := E) (t := (Finset.univ : Finset (Fin (S.card + 1))))
      (f := fun k : Fin (2 ^ D) =>
        (⟨bpBucket S (dyadicPt D k), Nat.lt_succ_of_le (bpBucket_le S _)⟩ : Fin (S.card + 1)))
      (fun k _ => Finset.mem_univ _)
    have hfib : ∀ j : Fin (S.card + 1),
        (E.filter fun k : Fin (2 ^ D) =>
          (⟨bpBucket S (dyadicPt D k), Nat.lt_succ_of_le (bpBucket_le S _)⟩ : Fin (S.card + 1)) = j) =
        F j ∩ E := by
      intro j; ext k; simp only [Finset.mem_filter, Finset.mem_inter, F, Finset.mem_univ,
        true_and, Fin.ext_iff]; tauto
    simp only [hfib] at this
    exact this.symm
  have htot := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpart j
  rw [hsum_F, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_FE] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  omega

/-- Exact discrete lower bound (`D ≥ 2`): error rate `≥ 1 / 4` whenever `S.card + 1 ≤ 2^(D - 2)`. -/
theorem dyadicMisclass_quarter_bound {D : ℕ} (hD : 2 ≤ D) {g : ℝ → ℝ} {S : Finset ℝ}
    (hg : HasBreakpoints g S) (hB : S.card + 1 ≤ 2 ^ (D - 2)) :
    2 ^ (D - 1) - (S.card + 1) ≤ dyadicMisclassCount D g ∧
    (1 / 4 : ℝ) ≤ dyadicMisclassRate D g := by
  have hlb := dyadicMisclassCount_lower_bound (D := D) hg
  have h2D1 : 2 ^ D = 2 * 2 ^ (D - 1) := by
    have : D = (D - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2D2 : 2 ^ (D - 1) = 2 * 2 ^ (D - 2) := by
    have : D - 1 = (D - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hcnt : 2 ^ (D - 1) - (S.card + 1) ≤ dyadicMisclassCount D g := by omega
  refine ⟨hcnt, ?_⟩
  unfold dyadicMisclassRate
  have h2D_pos : (0 : ℝ) < (2 ^ D : ℝ) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) h2D_pos]
  have hnat : 2 ^ D ≤ 4 * dyadicMisclassCount D g := by omega
  have hcast : ((2 ^ D : ℕ) : ℝ) ≤ ((4 * dyadicMisclassCount D g : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  push_cast at hcast
  linarith

private theorem tent_L1_lower_bound {D j : ℕ} (hD : 1 ≤ D) (hj : j < 2 ^ (D - 1))
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_aff : IsAffineOn g
      (Set.Icc ((2 * j : ℝ) / (2 ^ D : ℝ)) (((2 * j + 2 : ℕ) : ℝ) / (2 ^ D : ℝ)))) :
    (1 : ℝ) / (2 ^ (D + 1) : ℝ) ≤
      ∫ x in ((2 * j : ℝ) / (2 ^ D : ℝ))..(((2 * j + 2 : ℕ) : ℝ) / (2 ^ D : ℝ)),
        |g x - sawtooth D x| := by
  obtain ⟨m, c, hmc⟩ := hg_aff
  set h : ℝ := (1 : ℝ) / (2 ^ D : ℝ) with hh_def
  set u : ℝ := (2 * j : ℝ) / (2 ^ D : ℝ) with hu_def
  have hh_pos : 0 < h := by positivity
  have h2D_pos : (0 : ℝ) < (2 ^ D : ℝ) := by positivity
  have hj_2D : 2 * j + 1 < 2 ^ D := by
    have : 2 ^ D = 2 * 2 ^ (D - 1) := by
      have h1 : D = (D - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
    omega
  have hend : ((2 * j + 2 : ℕ) : ℝ) / (2 ^ D : ℝ) = u + 2 * h := by
    push_cast [hu_def, hh_def]; ring
  rw [hend]
  let φ : ℝ → ℝ := fun x => |g x - sawtooth D x|
  have hφ_cont : Continuous φ := (hg_cont.sub (sawtooth_continuous D)).abs
  have hint : ∀ a b : ℝ, IntervalIntegrable φ volume a b :=
    fun a b => hφ_cont.intervalIntegrable a b
  have hsplit : ∫ x in u..(u + 2 * h), φ x =
      (∫ x in u..(u + h / 2), φ x) +
      (∫ x in (u + h / 2)..(u + h), φ x) +
      (∫ x in (u + h)..(u + 3 * h / 2), φ x) +
      (∫ x in (u + 3 * h / 2)..(u + 2 * h), φ x) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint u (u + h / 2))
      (hint (u + h / 2) (u + h))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint u (u + h))
      (hint (u + h) (u + 3 * h / 2))
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hint u (u + 3 * h / 2))
      (hint (u + 3 * h / 2) (u + 2 * h))
    linarith
  have hsh : ∀ d : ℝ, ∫ x in (u + d)..(u + d + h / 2), φ x =
      ∫ t in (0 : ℝ)..(h / 2), φ (t + (u + d)) := by
    intro d
    have := intervalIntegral.integral_comp_add_right φ (u + d) (a := (0 : ℝ)) (b := h / 2)
    simpa [zero_add, add_comm, add_left_comm, add_assoc] using this.symm
  have hs0 : ∫ x in u..(u + h / 2), φ x = ∫ t in (0 : ℝ)..(h / 2), φ (t + u) := by
    simpa using hsh 0
  have hs1 : ∫ x in (u + h / 2)..(u + h), φ x = ∫ t in (0 : ℝ)..(h / 2), φ (t + (u + h / 2)) := by
    have heq : u + h / 2 + h / 2 = u + h := by ring
    simpa [heq] using hsh (h / 2)
  have hs2 : ∫ x in (u + h)..(u + 3 * h / 2), φ x = ∫ t in (0 : ℝ)..(h / 2), φ (t + (u + h)) := by
    have heq : u + h + h / 2 = u + 3 * h / 2 := by ring
    simpa [heq] using hsh h
  have hs3 : ∫ x in (u + 3 * h / 2)..(u + 2 * h), φ x =
      ∫ t in (0 : ℝ)..(h / 2), φ (t + (u + 3 * h / 2)) := by
    have heq : u + 3 * h / 2 + h / 2 = u + 2 * h := by ring
    simpa [heq] using hsh (3 * h / 2)
  rw [hsplit, hs0, hs1, hs2, hs3]
  have hint_sh : ∀ d : ℝ, IntervalIntegrable (fun t => φ (t + d)) volume 0 (h / 2) := fun d =>
    (hφ_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (h / 2)
  rw [← intervalIntegral.integral_add (hint_sh u) (hint_sh (u + h / 2)),
      ← intervalIntegral.integral_add ((hint_sh u).add (hint_sh (u + h / 2))) (hint_sh (u + h)),
      ← intervalIntegral.integral_add
          (((hint_sh u).add (hint_sh (u + h / 2))).add (hint_sh (u + h)))
          (hint_sh (u + 3 * h / 2))]
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) (h / 2),
      (1 : ℝ) ≤ φ (t + u) + φ (t + (u + h / 2)) + φ (t + (u + h)) + φ (t + (u + 3 * h / 2)) := by
    intro t ht
    have htau_half : t * (2 ^ D : ℝ) ≤ 1 / 2 := by
      have hth : t ≤ (1 / 2) / (2 ^ D : ℝ) := by
        rw [hh_def] at ht
        have heq_div : (1 : ℝ) / (2 ^ D : ℝ) / 2 = (1 / 2) / (2 ^ D : ℝ) := by ring
        linarith [ht.2, heq_div]
      calc t * (2 ^ D : ℝ) ≤ ((1 / 2) / (2 ^ D : ℝ)) * (2 ^ D : ℝ) :=
            mul_le_mul_of_nonneg_right hth (le_of_lt h2D_pos)
        _ = 1 / 2 := by field_simp [ne_of_gt h2D_pos]
    have htau_mem1 : t * (2 ^ D : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 (le_of_lt h2D_pos), by linarith⟩
    have htau_mem2 : 1 / 2 + t * (2 ^ D : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [htau_mem1.1], by linarith [htau_half]⟩
    have hf1 : sawtooth D (t + u) = t * (2 ^ D : ℝ) := by
      have hx : t + u = (((2 * j : ℕ) : ℝ) + t * (2 ^ D : ℝ)) / (2 ^ D : ℝ) := by
        push_cast [hu_def]; field_simp [ne_of_gt h2D_pos]; ring
      rw [hx, sawtooth_on_dyadic_interval D (2 * j) (by omega) htau_mem1]
      simp
    have hf2 : sawtooth D (t + (u + h / 2)) = 1 / 2 + t * (2 ^ D : ℝ) := by
      have hx : t + (u + h / 2) = (((2 * j : ℕ) : ℝ) + (1 / 2 + t * (2 ^ D : ℝ))) / (2 ^ D : ℝ) := by
        push_cast [hu_def, hh_def]; field_simp [ne_of_gt h2D_pos]; ring
      rw [hx, sawtooth_on_dyadic_interval D (2 * j) (by omega) htau_mem2]
      simp
    have hf3 : sawtooth D (t + (u + h)) = 1 - t * (2 ^ D : ℝ) := by
      have hx : t + (u + h) = (((2 * j + 1 : ℕ) : ℝ) + t * (2 ^ D : ℝ)) / (2 ^ D : ℝ) := by
        push_cast [hu_def, hh_def]; field_simp [ne_of_gt h2D_pos]; ring
      rw [hx, sawtooth_on_dyadic_interval D (2 * j + 1) hj_2D htau_mem1]
      simp
    have hf4 : sawtooth D (t + (u + 3 * h / 2)) = 1 / 2 - t * (2 ^ D : ℝ) := by
      have hx : t + (u + 3 * h / 2) =
          (((2 * j + 1 : ℕ) : ℝ) + (1 / 2 + t * (2 ^ D : ℝ))) / (2 ^ D : ℝ) := by
        push_cast [hu_def, hh_def]; field_simp [ne_of_gt h2D_pos]; ring
      rw [hx, sawtooth_on_dyadic_interval D (2 * j + 1) hj_2D htau_mem2]
      have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      ring
    have hg1 : g (t + u) = m * (t + u) + c :=
      hmc _ ⟨by linarith [ht.1], by rw [hend]; linarith [ht.2, hh_pos]⟩
    have hg2 : g (t + (u + h / 2)) = m * (t + (u + h / 2)) + c :=
      hmc _ ⟨by linarith [ht.1, hh_pos], by rw [hend]; linarith [ht.2, hh_pos]⟩
    have hg3 : g (t + (u + h)) = m * (t + (u + h)) + c :=
      hmc _ ⟨by linarith [ht.1, hh_pos], by rw [hend]; linarith [ht.2, hh_pos]⟩
    have hg4 : g (t + (u + 3 * h / 2)) = m * (t + (u + 3 * h / 2)) + c :=
      hmc _ ⟨by linarith [ht.1, hh_pos], by rw [hend]; linarith [ht.2, hh_pos]⟩
    set d1 := g (t + u) - sawtooth D (t + u)
    set d2 := g (t + (u + h / 2)) - sawtooth D (t + (u + h / 2))
    set d3 := g (t + (u + h)) - sawtooth D (t + (u + h))
    set d4 := g (t + (u + 3 * h / 2)) - sawtooth D (t + (u + 3 * h / 2))
    have hid : d1 - d2 - d3 + d4 = 1 := by
      dsimp only [d1, d2, d3, d4]
      rw [hg1, hg2, hg3, hg4, hf1, hf2, hf3, hf4]
      ring
    have htri : |d1 - d2 - d3 + d4| ≤ |d1| + |d2| + |d3| + |d4| := by
      linarith [abs_add_le (d1 - d2 - d3) d4, abs_sub (d1 - d2) d3, abs_sub d1 d2]
    rw [hid, abs_one] at htri
    exact htri
  have hmono := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ h / 2)
    intervalIntegrable_const
    (((hint_sh u).add (hint_sh (u + h / 2))).add (hint_sh (u + h)) |>.add (hint_sh (u + 3 * h / 2)))
    hpoint
  have hconst : ∫ _ in (0 : ℝ)..(h / 2), (1 : ℝ) = (1 : ℝ) / (2 ^ (D + 1) : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hh_def, pow_succ']
    ring
  rw [hconst] at hmono
  exact hmono

private lemma sum_intervalIntegral_grid (f : ℝ → ℝ) (hf : Continuous f) (stepW : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∫ x in ((j : ℝ) * stepW)..(((j + 1 : ℕ) : ℝ) * stepW), f x =
      ∫ x in (0 : ℝ)..((N : ℝ) * stepW), f x := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-- **Exact Continuous `L₁` Lower Bound on `[0, 1]` for Piecewise-Affine Functions**:
any continuous `g` with `HasBreakpoints g S` satisfies
`1 / 4 - S.card / 2^(D + 1) ≤ ∫ x in Set.Icc 0 1, |g x - sawtooth D x|` for all `D ≥ 1`. -/
theorem sawtooth_L1_lower_bound {D : ℕ} (hD : 1 ≤ D) {g : ℝ → ℝ} {S : Finset ℝ}
    (hg_cont : Continuous g) (hg_bp : HasBreakpoints g S) :
    (1 / 4 : ℝ) - (S.card : ℝ) / (2 ^ (D + 1) : ℝ) ≤
      ∫ x in Set.Icc (0 : ℝ) 1, |g x - sawtooth D x| := by
  let φ : ℝ → ℝ := fun x => |g x - sawtooth D x|
  have hφ_cont : Continuous φ := (hg_cont.sub (sawtooth_continuous D)).abs
  have hIcc_eq : ∫ x in Set.Icc (0 : ℝ) 1, φ x = ∫ x in (0 : ℝ)..1, φ x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [show (∫ x in Set.Icc (0 : ℝ) 1, |g x - sawtooth D x|) = ∫ x in (0 : ℝ)..1, φ x from hIcc_eq]
  set M : ℕ := 2 ^ (D - 1) with hM_def
  set stepW : ℝ := (1 : ℝ) / (M : ℝ) with hw_def
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hw_pos : 0 < stepW := by positivity
  have hMw : (M : ℝ) * stepW = 1 := by rw [hw_def]; field_simp [ne_of_gt hM_pos]
  have hgrid : ∫ x in (0 : ℝ)..1, φ x =
      ∑ j ∈ Finset.range M, ∫ x in ((j : ℝ) * stepW)..(((j + 1 : ℕ) : ℝ) * stepW), φ x := by
    rw [← hMw, sum_intervalIntegral_grid φ hφ_cont stepW M]
  rw [hgrid]
  let bad : Finset ℕ := (Finset.range M).filter fun j =>
    ∃ s ∈ S, (j : ℝ) * stepW < s ∧ s < ((j + 1 : ℕ) : ℝ) * stepW
  let good : Finset ℕ := (Finset.range M).filter fun j =>
    ¬∃ s ∈ S, (j : ℝ) * stepW < s ∧ s < ((j + 1 : ℕ) : ℝ) * stepW
  have hbad_card : bad.card ≤ S.card := by
    let pick : ℕ → ℝ := fun j =>
      if h : ∃ s ∈ S, (j : ℝ) * stepW < s ∧ s < ((j + 1 : ℕ) : ℝ) * stepW then
        Classical.choose h
      else 0
    have hmaps : Set.MapsTo pick (bad : Set ℕ) (S : Set ℝ) := by
      intro j hj
      have hj' : ∃ s ∈ S, (j : ℝ) * stepW < s ∧ s < ((j + 1 : ℕ) : ℝ) * stepW :=
        (Finset.mem_filter.mp hj).2
      simp only [pick, hj', ↓reduceDIte]
      exact (Classical.choose_spec hj').1
    have hinj : Set.InjOn pick (bad : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : ∃ s ∈ S, (j₁ : ℝ) * stepW < s ∧ s < ((j₁ + 1 : ℕ) : ℝ) * stepW :=
        (Finset.mem_filter.mp hj₁).2
      have h2 : ∃ s ∈ S, (j₂ : ℝ) * stepW < s ∧ s < ((j₂ + 1 : ℕ) : ℝ) * stepW :=
        (Finset.mem_filter.mp hj₂).2
      have hs1 := (Classical.choose_spec h1).2
      have hs2 := (Classical.choose_spec h2).2
      simp only [pick, h1, h2, ↓reduceDIte] at heq
      rw [heq] at hs1
      have hlt1 : (j₁ : ℝ) * stepW < ((j₂ + 1 : ℕ) : ℝ) * stepW := lt_trans hs1.1 hs2.2
      have hlt2 : (j₂ : ℝ) * stepW < ((j₁ + 1 : ℕ) : ℝ) * stepW := lt_trans hs2.1 hs1.2
      have hn1 : j₁ < j₂ + 1 := by
        have := (mul_lt_mul_iff_left₀ hw_pos).mp hlt1
        exact_mod_cast this
      have hn2 : j₂ < j₁ + 1 := by
        have := (mul_lt_mul_iff_left₀ hw_pos).mp hlt2
        exact_mod_cast this
      omega
    exact Finset.card_le_card_of_injOn pick hmaps hinj
  have hpart : good ∪ bad = Finset.range M := by
    ext j; simp only [good, bad, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1 h2
  have hgood_card : good.card + bad.card = M := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_range]
  have hgood_ge : ∀ j ∈ good,
      (1 : ℝ) / (2 ^ (D + 1) : ℝ) ≤
        ∫ x in ((j : ℝ) * stepW)..(((j + 1 : ℕ) : ℝ) * stepW), φ x := by
    intro j hj
    have hj_lt : j < 2 ^ (D - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj_no : ∀ s ∈ S, ¬((j : ℝ) * stepW < s ∧ s < ((j + 1 : ℕ) : ℝ) * stepW) := by
      intro s hs hbt
      exact (Finset.mem_filter.mp hj).2 ⟨s, hs, hbt⟩
    have h2D : (2 ^ D : ℝ) = 2 * (M : ℝ) := by
      have hnat : 2 ^ D = 2 * M := by
        have : D = (D - 1) + 1 := by omega
        rw [hM_def]; conv_lhs => rw [this, pow_succ']
      exact_mod_cast hnat
    have ha_eq : (j : ℝ) * stepW = (2 * j : ℝ) / (2 ^ D : ℝ) := by
      rw [hw_def, h2D]; field_simp [ne_of_gt hM_pos]
    have hb_eq : ((j + 1 : ℕ) : ℝ) * stepW = ((2 * j + 2 : ℕ) : ℝ) / (2 ^ D : ℝ) := by
      rw [hw_def, h2D]; push_cast; field_simp [ne_of_gt hM_pos]
    rw [ha_eq, hb_eq] at hj_no ⊢
    have hab : (2 * j : ℝ) / (2 ^ D : ℝ) ≤ ((2 * j + 2 : ℕ) : ℝ) / (2 ^ D : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      push_cast; linarith
    exact tent_L1_lower_bound hD hj_lt hg_cont (hg_bp _ _ hab hj_no)
  have hnonneg : ∀ j ∈ Finset.range M,
      0 ≤ ∫ x in ((j : ℝ) * stepW)..(((j + 1 : ℕ) : ℝ) * stepW), φ x := by
    intro j _
    refine intervalIntegral.integral_nonneg ?_ (fun x _ => abs_nonneg _)
    have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right this (le_of_lt hw_pos)
  have hsum_ge : (good.card : ℝ) * ((1 : ℝ) / (2 ^ (D + 1) : ℝ)) ≤
      ∑ j ∈ Finset.range M, ∫ x in ((j : ℝ) * stepW)..(((j + 1 : ℕ) : ℝ) * stepW), φ x := by
    calc (good.card : ℝ) * ((1 : ℝ) / (2 ^ (D + 1) : ℝ))
        = ∑ _j ∈ good, (1 : ℝ) / (2 ^ (D + 1) : ℝ) := by simp
      _ ≤ ∑ j ∈ good, ∫ x in ((j : ℝ) * stepW)..(((j + 1 : ℕ) : ℝ) * stepW), φ x :=
          Finset.sum_le_sum hgood_ge
      _ ≤ ∑ j ∈ Finset.range M, ∫ x in ((j : ℝ) * stepW)..(((j + 1 : ℕ) : ℝ) * stepW), φ x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro j hj _; exact hnonneg j hj
  have hcard_R : (M : ℝ) - (S.card : ℝ) ≤ (good.card : ℝ) := by
    have h1 : (good.card : ℝ) + (bad.card : ℝ) = (M : ℝ) := by exact_mod_cast hgood_card
    have h2 : (bad.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hbad_card
    linarith
  have h2Dp1 : (2 ^ (D + 1) : ℝ) = 4 * (M : ℝ) := by
    have h1 : D + 1 = (D - 1) + 2 := by omega
    rw [hM_def, h1, pow_add]
    norm_num
    ring
  calc (1 / 4 : ℝ) - (S.card : ℝ) / (2 ^ (D + 1) : ℝ)
      = ((M : ℝ) - (S.card : ℝ)) * ((1 : ℝ) / (2 ^ (D + 1) : ℝ)) := by
        rw [h2Dp1]; field_simp [ne_of_gt hM_pos]
    _ ≤ (good.card : ℝ) * ((1 : ℝ) / (2 ^ (D + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_R (by positivity)
    _ ≤ ∑ j ∈ Finset.range M, ∫ x in ((j : ℝ) * stepW)..(((j + 1 : ℕ) : ℝ) * stepW), φ x := hsum_ge

/-- Helper turning `S.card + 1 ≤ 2^(D - 2)` into the `1/8` continuous `L₁` lower bound. -/
private theorem sawtooth_L1_eighth_of_breakpoints {D : ℕ} (hD : 2 ≤ D) {g : ℝ → ℝ}
    {S : Finset ℝ} (hg_cont : Continuous g) (hg_bp : HasBreakpoints g S)
    (hB : S.card + 1 ≤ 2 ^ (D - 2)) :
    (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |g x - sawtooth D x| := by
  have hL1 := sawtooth_L1_lower_bound (by omega : 1 ≤ D) hg_cont hg_bp
  have h2 : (2 ^ (D + 1) : ℝ) = 8 * (2 ^ (D - 2) : ℝ) := by
    have : D + 1 = (D - 2) + 3 := by omega
    rw [this, pow_add]; norm_num; ring
  have hSc : (S.card : ℝ) ≤ (2 ^ (D - 2) : ℝ) := by
    exact_mod_cast (by omega : S.card ≤ 2 ^ (D - 2))
  have hdiv : (S.card : ℝ) / (8 * (2 ^ (D - 2) : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [h2] at hL1
  linarith

/-- **General Structural `IsReLUArch` Telgarsky Lower Bound (`Objects.Architecture.Properties`)**:
for ANY 1D-to-1D ReLU architecture term `t : Arch ps [[1]] [[1]]` with `IsReLUArch W t` (`1 ≤ W`)
and `reluStageCount t ≤ L` satisfying `(2 * W) ^ L ≤ 2 ^ (D - 2)` (`D ≥ 2`), EVERY parameter pack
`p` misclassifies at least `2^(D - 1) - (2 * W)^L` dyadic points (`error ≥ 1/4`), and whenever
`evalArch1D t p` is continuous it suffers `L₁` error `≥ 1/8` on `[0, 1]`. -/
theorem telgarsky_reluArch_lower_bound {ps : List Shape} {D W L : ℕ} (hD : 2 ≤ D) (hW : 1 ≤ W)
    (t : Arch ps [[1]] [[1]]) (hrelu : IsReLUArch W t) (hL : reluStageCount t ≤ L)
    (hbudget : (2 * W) ^ L ≤ 2 ^ (D - 2)) (p : TensorPack ℝ ps) :
    2 ^ (D - 1) - (2 * W) ^ L ≤ dyadicMisclassCount D (evalArch1D t p) ∧
    (1 / 4 : ℝ) ≤ dyadicMisclassRate D (evalArch1D t p) ∧
    (Continuous (evalArch1D t p) →
      (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |evalArch1D t p x - sawtooth D x|) := by
  obtain ⟨S, hScard, hSbp⟩ := reluArch_hasBreakpoints_card_le hW t hrelu hL p
  have hS_le : S.card + 1 ≤ 2 ^ (D - 2) := le_trans hScard hbudget
  have hdisc := dyadicMisclass_quarter_bound hD hSbp hS_le
  exact ⟨le_trans (Nat.sub_le_sub_left hScard _) hdisc.1, hdisc.2,
    fun hcont => sawtooth_L1_eighth_of_breakpoints hD hcont hSbp hS_le⟩

/-- **Corollary (`Zoo.deepMlp .relu 1 hs 1`)**: every deep ReLU MLP of hidden widths `≤ W`
(`1 ≤ W`) and `(2 * W) ^ hs.length ≤ 2 ^ (D - 2)` suffers discrete error `≥ 1 / 4` on `sawtooth D`. -/
theorem telgarsky_deepMlp_lower_bound {D W : ℕ} (hD : 2 ≤ D) (hW : 1 ≤ W)
    (hs : List ℕ) (hhs : ∀ h ∈ hs, h ≤ W) (hbudget : (2 * W) ^ hs.length ≤ 2 ^ (D - 2))
    (p : TensorPack ℝ (Zoo.deepMlpParams 1 hs 1)) :
    2 ^ (D - 1) - (2 * W) ^ hs.length ≤
      dyadicMisclassCount D (evalArch1D (Zoo.deepMlp .relu 1 hs 1) p) ∧
    (1 / 4 : ℝ) ≤ dyadicMisclassRate D (evalArch1D (Zoo.deepMlp .relu 1 hs 1) p) := by
  have hstruct := deepMlp_relu_isReLUArch 1 hs 1 hhs
  have h := telgarsky_reluArch_lower_bound hD hW (Zoo.deepMlp .relu 1 hs 1)
    hstruct.1 (le_of_eq hstruct.2) hbudget p
  exact ⟨h.1, h.2.1⟩

/-- **Corollary (`Zoo.residualMlp 1 m`)**: every residual MLP of width `m` (`1 ≤ m`,
`2 * m ≤ 2 ^ (D - 2)`) suffers discrete error `≥ 1 / 4` and continuous `L₁` error `≥ 1 / 8`. -/
theorem telgarsky_residualMlp_lower_bound {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (hbudget : 2 * m ≤ 2 ^ (D - 2)) (p : TensorPack ℝ (NN.GraphSpec.Models.mlpParams 1 m 1)) :
    (1 / 4 : ℝ) ≤ dyadicMisclassRate D (evalArch1D (Zoo.residualMlp 1 m) p) ∧
    (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1,
      |evalArch1D (Zoo.residualMlp 1 m) p x - sawtooth D x| := by
  obtain ⟨S, hScard, hSbp⟩ := residualMlp_hasBreakpoints_card_le hm p
  have hS_le : S.card + 1 ≤ 2 ^ (D - 2) := le_trans hScard hbudget
  have hdisc := dyadicMisclass_quarter_bound hD hSbp hS_le
  have hcont : Continuous (evalArch1D (Zoo.residualMlp 1 m) p) := by
    have hvec : Continuous (fun r : ℝ => Torch.vector fun _ : Fin 1 => r) := by
      have h1 : Continuous (fun r : ℝ =>
          (TorchLean.Tensor.toEuclidean [1]).symm
            (WithLp.toLp 2 (fun _ : TorchLean.Tensor.Internal.Coord [1] => r))) :=
        ((TorchLean.Tensor.toEuclidean [1]).symm.toContinuousLinearMap.continuous).comp
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id))
      exact h1
    have hget : Continuous (fun t : Tensor ℝ [1] => Tensor.getScalar t 0) := by
      have h2 : Continuous (fun t : Tensor ℝ [1] =>
          (TorchLean.Tensor.toEuclidean [1] t).ofLp (0, PUnit.unit)) :=
        ((PiLp.continuous_apply 2 _ (0, PUnit.unit)).comp
          (TorchLean.Tensor.toEuclidean [1]).toContinuousLinearMap.continuous)
      exact h2
    exact hget.comp ((residualMlp_continuous p).comp hvec)
  exact ⟨hdisc.2, sawtooth_L1_eighth_of_breakpoints hD hcont hSbp hS_le⟩

/-- **Telgarsky Exponential Depth Separation (Shallow Depth-2 Width-`m` ReLU)**: -/
theorem telgarsky_exponential_depth_separation_shallow {D m : ℕ} (hD : 2 ≤ D)
    (hm : m + 1 ≤ 2 ^ (D - 2)) (net : ShallowReLUNet m) :
    Arch.numParams (sawtoothABI D) ≤ 12 * D ∧
    (∫ x in Set.Icc (0 : ℝ) 1,
      |evalArch1D (sawtoothArch D) (sawtoothPack D) x - sawtooth D x| = 0) ∧
    2 ^ (D - 1) - (m + 1) ≤ dyadicMisclassCount D net.eval ∧
    (1 / 4 : ℝ) ≤ dyadicMisclassRate D net.eval ∧
    (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |net.eval x - sawtooth D x| := by
  obtain ⟨S, hScard, hSbp⟩ := net.hasBreakpoints
  have hS_le : S.card + 1 ≤ 2 ^ (D - 2) := by omega
  have hdisc := dyadicMisclass_quarter_bound hD hSbp hS_le
  refine ⟨sawtoothArch_numParams_le D (by omega),
    (sawtoothArch_zero_error_and_cost D (by omega)).2.2.2,
    le_trans (Nat.sub_le_sub_left (by omega : S.card + 1 ≤ m + 1) _) hdisc.1,
    hdisc.2,
    sawtooth_L1_eighth_of_breakpoints hD net.continuous hSbp hS_le⟩

/-- **Corollary (Exponential Depth Separation directly on `Objects.Architecture.Zoo.mlp 1 m 1`)**: -/
theorem telgarsky_grammar_mlp_lower_bound {D m : ℕ} (hD : 2 ≤ D)
    (hm : m + 1 ≤ 2 ^ (D - 2)) (p : TensorPack ℝ (NN.GraphSpec.Models.mlpParams 1 m 1)) :
    (1 / 4 : ℝ) ≤ dyadicMisclassRate D (evalArch1D (Zoo.mlp 1 m 1) p) ∧
    (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |evalArch1D (Zoo.mlp 1 m 1) p x - sawtooth D x| := by
  have heq : evalArch1D (Zoo.mlp 1 m 1) p = (shallowReLUNetOfGrammarMLP p).eval :=
    funext (grammarMLP_eval_eq_shallow p)
  rw [heq]
  have hsep := telgarsky_exponential_depth_separation_shallow hD hm (shallowReLUNetOfGrammarMLP p)
  exact ⟨hsep.2.2.2.1, hsep.2.2.2.2⟩

/-- **Multi-Layer Telgarsky Depth Separation for Depth-`(L + 2)` Width-`m` ReLU Networks**: -/
theorem telgarsky_exponential_depth_separation_deep {D L m : ℕ} (hD : 2 ≤ D)
    (hmL : (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2)) (net : DeepReLUNet1D L m) :
    2 ^ (D - 1) - (m + 1) ^ (L + 1) ≤ dyadicMisclassCount D net.eval ∧
    (1 / 4 : ℝ) ≤ dyadicMisclassRate D net.eval ∧
    (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |net.eval x - sawtooth D x| := by
  obtain ⟨S, hScard, hSbp⟩ := net.hasBreakpoints
  have hS_le : S.card + 1 ≤ 2 ^ (D - 2) := le_trans hScard hmL
  have hdisc := dyadicMisclass_quarter_bound hD hSbp hS_le
  exact ⟨le_trans (Nat.sub_le_sub_left hScard _) hdisc.1, hdisc.2,
    sawtooth_L1_eighth_of_breakpoints hD net.continuous hSbp hS_le⟩

end ExponentialLowerBounds

/-! ## Part 2: Nonlinear Hierarchical Compositional Tree Task & Compositional Learning Theory -/

section HierarchicalTreeTask

/-- Boolean hypercube of dimension `2^D`. -/
abbrev HBool (D : ℕ) : Type := Fin (2 ^ D) → Bool

/-- Bipolar `{±1}^{2^D}` embedding of `HBool D` into `Fin (2^D) → ℝ`. -/
def embedHBool {D : ℕ} (x : HBool D) : Fin (2 ^ D) → ℝ := fun i => pm1 (x i)

/-- Exact 2-ReLU binary XOR / product gate on `{-1, +1}`:
`relu(u + v) + relu(-u - v) - 1 = u * v` for all `u, v ∈ {-1, +1}`. -/
def reluXorGate : ℝ → ℝ → ℝ :=
  fun u v => reluFun (u + v) + reluFun (-u - v) - 1

theorem reluXorGate_eq_mul_on_pm1 {u v : ℝ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    reluXorGate u v = u * v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num [reluXorGate, reluFun]

/-- Single nonlinear binary-tree multiplicative reduction layer: permutes the `2^(d + 1)` inputs by
`perm` and combines each adjacent pair `(2j, 2j + 1)` via `gateW j * (u * v)`. -/
def treeMulLayer {d : ℕ} (perm : Equiv.Perm (Fin (2 ^ (d + 1))))
    (gateW : Fin (2 ^ d) → ℝ) (h : Fin (2 ^ (d + 1)) → ℝ) : Fin (2 ^ d) → ℝ :=
  fun j =>
    gateW j *
      (h (perm ⟨2 * j.val, by have := j.isLt; rw [pow_succ']; omega⟩) *
       h (perm ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ']; omega⟩))

/-- Single nonlinear binary-tree ReLU reduction layer using `reluXorGate` (2 ReLU units per gate). -/
def treeReLULayer {d : ℕ} (perm : Equiv.Perm (Fin (2 ^ (d + 1))))
    (gateW : Fin (2 ^ d) → ℝ) (h : Fin (2 ^ (d + 1)) → ℝ) : Fin (2 ^ d) → ℝ :=
  fun j =>
    gateW j *
      reluXorGate
        (h (perm ⟨2 * j.val, by have := j.isLt; rw [pow_succ']; omega⟩))
        (h (perm ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ']; omega⟩))

/-- Depth-`D` nonlinear binary hierarchical compositional tree specification. -/
inductive HierTreeSpec : ℕ → Type where
  | root (outW : ℝ) : HierTreeSpec 0
  | branch {d : ℕ} (perm : Equiv.Perm (Fin (2 ^ (d + 1))))
      (gateW : Fin (2 ^ d) → ℝ) (parent : HierTreeSpec d) : HierTreeSpec (d + 1)

def HierTreeSpec.eval : {d : ℕ} → HierTreeSpec d → (Fin (2 ^ d) → ℝ) → ℝ
  | 0, .root outW, x => outW * x 0
  | _ + 1, .branch perm gateW parent, x => parent.eval (treeMulLayer perm gateW x)

def HierTreeSpec.evalReLU : {d : ℕ} → HierTreeSpec d → (Fin (2 ^ d) → ℝ) → ℝ
  | 0, .root outW, x => outW * x 0
  | _ + 1, .branch perm gateW parent, x => parent.evalReLU (treeReLULayer perm gateW x)

def HierTreeSpec.IsSignTree : {d : ℕ} → HierTreeSpec d → Prop
  | 0, .root outW => outW = 1 ∨ outW = -1
  | _ + 1, .branch _ gateW parent =>
      (∀ j, gateW j = 1 ∨ gateW j = -1) ∧ parent.IsSignTree

def HierTreeSpec.weightProd : {d : ℕ} → HierTreeSpec d → ℝ
  | 0, .root outW => outW
  | _ + 1, .branch _ gateW parent => (∏ j, gateW j) * parent.weightProd

def HierTreeSpec.paramCount : {d : ℕ} → HierTreeSpec d → ℕ
  | 0, .root _ => 1
  | d + 1, .branch _ _ parent => 2 ^ d + parent.paramCount

theorem HierTreeSpec.paramCount_eq {D : ℕ} (spec : HierTreeSpec D) :
    spec.paramCount = 2 ^ D := by
  induction spec with
  | root _ => rfl
  | @branch d _ _ parent ih =>
    simp only [HierTreeSpec.paramCount, ih]
    rw [pow_succ']
    omega

theorem HierTreeSpec.weightProd_sign {D : ℕ} (spec : HierTreeSpec D) (hs : spec.IsSignTree) :
    spec.weightProd = 1 ∨ spec.weightProd = -1 := by
  induction spec with
  | root outW => exact hs
  | @branch d _ gateW parent ih =>
    have hprod_sign : ∀ (I : Finset (Fin (2 ^ d))),
        (∏ j ∈ I, gateW j) = 1 ∨ (∏ j ∈ I, gateW j) = -1 := by
      intro I
      induction I using Finset.induction_on with
      | empty => exact Or.inl rfl
      | @insert a I ha ihI =>
        rw [Finset.prod_insert ha]
        rcases hs.1 a with h1 | h1 <;> rcases ihI with h2 | h2 <;> simp [h1, h2]
    rcases hprod_sign Finset.univ with h1 | h1 <;> rcases ih hs.2 with h2 | h2
    · exact Or.inl (by simp [HierTreeSpec.weightProd, h1, h2])
    · exact Or.inr (by simp [HierTreeSpec.weightProd, h1, h2])
    · exact Or.inr (by simp [HierTreeSpec.weightProd, h1, h2])
    · exact Or.inl (by simp [HierTreeSpec.weightProd, h1, h2])

private def pairEquiv (d : ℕ) : Fin (2 ^ d) × Fin 2 ≃ Fin (2 ^ (d + 1)) where
  toFun p := ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; rw [pow_succ']; omega⟩
  invFun i := (⟨i.val / 2, by
      have hi : i.val < 2 * 2 ^ d := by simpa [pow_succ'] using i.isLt
      omega⟩,
               ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    ext
    · dsimp; have := p.2.isLt; omega
    · dsimp; have := p.2.isLt; omega
  right_inv i := by
    ext; dsimp; omega

private lemma prod_pair_layer {d : ℕ} (f : Fin (2 ^ (d + 1)) → ℝ) :
    (∏ j : Fin (2 ^ d),
      f ⟨2 * j.val, by have := j.isLt; rw [pow_succ']; omega⟩ *
      f ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ']; omega⟩) =
    ∏ i : Fin (2 ^ (d + 1)), f i := by
  have h1 : (∏ i : Fin (2 ^ (d + 1)), f i) =
      ∏ p : Fin (2 ^ d) × Fin 2, f (pairEquiv d p) :=
    (Equiv.prod_comp (pairEquiv d) f).symm
  rw [h1, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two]
  rfl

/-- **Exact Recursive Product Factorization of `HierTreeSpec.eval`**:
`spec.eval x = spec.weightProd * ∏ i : Fin (2^D), x i`. -/
theorem HierTreeSpec.eval_eq_weightProd_mul_prod {D : ℕ} (spec : HierTreeSpec D)
    (x : Fin (2 ^ D) → ℝ) :
    spec.eval x = spec.weightProd * ∏ i : Fin (2 ^ D), x i := by
  induction spec with
  | root outW => simp [HierTreeSpec.eval, HierTreeSpec.weightProd]
  | @branch d perm gateW parent ih =>
    simp only [HierTreeSpec.eval, HierTreeSpec.weightProd]
    rw [ih (treeMulLayer perm gateW x)]
    unfold treeMulLayer
    rw [Finset.prod_mul_distrib, prod_pair_layer (fun i => x (perm i)), Equiv.prod_comp perm x]
    ring

/-- **Exact 2-ReLU-per-Gate Realization on `{±1}^{2^D}`**: -/
theorem HierTreeSpec.evalReLU_eq_eval_on_pm1 {D : ℕ} (spec : HierTreeSpec D)
    (hs : spec.IsSignTree) (x : Fin (2 ^ D) → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) :
    spec.evalReLU x = spec.eval x := by
  induction spec with
  | root _ => rfl
  | @branch d perm gateW parent ih =>
    have hlayer : treeReLULayer perm gateW x = treeMulLayer perm gateW x := by
      funext j
      unfold treeReLULayer treeMulLayer
      rw [reluXorGate_eq_mul_on_pm1 (hx _) (hx _)]
    have hpm1 : ∀ j : Fin (2 ^ d), treeMulLayer perm gateW x j = 1 ∨
        treeMulLayer perm gateW x j = -1 := by
      intro j
      unfold treeMulLayer
      have ha := hx (perm ⟨2 * j.val, by have := j.isLt; rw [pow_succ']; omega⟩)
      have hb := hx (perm ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ']; omega⟩)
      rcases hs.1 j with h1 | h1 <;> rcases ha with h2 | h2 <;> rcases hb with h3 | h3 <;>
        simp [h1, h2, h3]
    simp only [HierTreeSpec.evalReLU, HierTreeSpec.eval, hlayer]
    exact ih hs.2 (treeMulLayer perm gateW x) hpm1

/-- Multi-resource `CostVector` for the depth-`D` multiplicative hierarchical tree (`O(2^D)`). -/
def hierTreeCost (D : ℕ) : CostVector :=
  CostVector.dense ((2 ^ D : ℕ) : ℝ≥0∞) ((2 * 2 ^ D - 1 : ℕ) : ℝ≥0∞)
    ((2 * 2 ^ D : ℕ) : ℝ≥0∞) ((D : ℕ) : ℝ≥0∞) 0

/-- Multi-resource `CostVector` for the depth-`D` 2-ReLU-per-gate binary tree (`O(2^D)`). -/
def hierTreeReLUCost (D : ℕ) : CostVector :=
  CostVector.dense ((9 * (2 ^ D - 1) + 1 : ℕ) : ℝ≥0∞) ((10 * (2 ^ D - 1) + 1 : ℕ) : ℝ≥0∞)
    ((3 * 2 ^ D : ℕ) : ℝ≥0∞) ((D : ℕ) : ℝ≥0∞) 0

/-- Multi-resource `CostVector` for a flat lookup table over `{±1}^{2^D}` (`2^(2^D)` params). -/
def flatLookupCost (D : ℕ) : CostVector :=
  CostVector.dense ((2 ^ (2 ^ D) : ℕ) : ℝ≥0∞) ((2 ^ (2 ^ D) : ℕ) : ℝ≥0∞)
    ((2 ^ (2 ^ D) : ℕ) : ℝ≥0∞) 1 0

theorem hierTree_compositional_upper_bound {D : ℕ} (spec : HierTreeSpec D) (hs : spec.IsSignTree) :
    (hierTreeCost D).params = (spec.paramCount : ℝ≥0∞) ∧
    (hierTreeReLUCost D).params ≤ ((9 * 2 ^ D : ℕ) : ℝ≥0∞) ∧
    (∀ x : HBool D, spec.evalReLU (embedHBool x) = spec.eval (embedHBool x)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spec.paramCount_eq]; rfl
  · refine Nat.cast_le.mpr ?_
    have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    omega
  · intro x
    exact spec.evalReLU_eq_eval_on_pm1 hs (embedHBool x) (fun i => pm1_eq_pos_or_neg (x i))

end HierarchicalTreeTask

/-! ### Section 2A: Exact Layer-by-Layer Compositional Error Propagation -/

section CompositionalErrorPropagation

/-- Composing a heterogeneous sequence of stages `F ℓ : H ℓ → H (ℓ + 1)` for `D` steps. -/
def composeStages {H : ℕ → Type*} (F : ∀ ℓ, H ℓ → H (ℓ + 1)) : (D : ℕ) → H 0 → H D
  | 0, x => x
  | k + 1, x => F k (composeStages F k x)

/-- **Exact Layer-by-Layer Compositional Error Propagation**: -/
theorem compositional_error_propagation {H : ℕ → Type*}
    (distFn : ∀ ℓ, H ℓ → H ℓ → ℝ)
    (hself : ∀ ℓ (u : H ℓ), distFn ℓ u u = 0)
    (htri : ∀ ℓ (u v w' : H ℓ), distFn ℓ u w' ≤ distFn ℓ u v + distFn ℓ v w')
    (F Fhat : ∀ ℓ, H ℓ → H (ℓ + 1))
    (L ε : ℕ → ℝ) (D : ℕ) (x : H 0)
    (hL_nn : ∀ j < D, 0 ≤ L j)
    (hLip : ∀ j < D, ∀ u v : H j, distFn (j + 1) (Fhat j u) (Fhat j v) ≤ L j * distFn j u v)
    (hErr : ∀ ℓ < D,
      distFn (ℓ + 1) (Fhat ℓ (composeStages F ℓ x)) (F ℓ (composeStages F ℓ x)) ≤ ε ℓ) :
    distFn D (composeStages Fhat D x) (composeStages F D x) ≤
      ∑ ℓ ∈ Finset.range D, (∏ j ∈ Finset.Ico (ℓ + 1) D, L j) * ε ℓ := by
  induction D with
  | zero => simp [composeStages, hself]
  | succ k ih =>
    have hih := ih
      (fun j hj => hL_nn j (Nat.lt_succ_of_lt hj))
      (fun j hj => hLip j (Nat.lt_succ_of_lt hj))
      (fun ℓ hℓ => hErr ℓ (Nat.lt_succ_of_lt hℓ))
    have hstep_tri := htri (k + 1)
      (Fhat k (composeStages Fhat k x))
      (Fhat k (composeStages F k x))
      (F k (composeStages F k x))
    have hstep_lip := hLip k (Nat.lt_succ_self k) (composeStages Fhat k x) (composeStages F k x)
    have hstep_err := hErr k (Nat.lt_succ_self k)
    have hLk_nn := hL_nn k (Nat.lt_succ_self k)
    have hsum_step :
        L k * (∑ ℓ ∈ Finset.range k, (∏ j ∈ Finset.Ico (ℓ + 1) k, L j) * ε ℓ) + ε k =
          ∑ ℓ ∈ Finset.range (k + 1), (∏ j ∈ Finset.Ico (ℓ + 1) (k + 1), L j) * ε ℓ := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ_lt : ℓ < k := Finset.mem_range.mp hℓ
      have hIco : Finset.Ico (ℓ + 1) (k + 1) = insert k (Finset.Ico (ℓ + 1) k) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : k ∉ Finset.Ico (ℓ + 1) k := by simp
      rw [hIco, Finset.prod_insert hnotmem]
      ring
    calc distFn (k + 1) (composeStages Fhat (k + 1) x) (composeStages F (k + 1) x)
        = distFn (k + 1) (Fhat k (composeStages Fhat k x)) (F k (composeStages F k x)) := rfl
      _ ≤ distFn (k + 1) (Fhat k (composeStages Fhat k x)) (Fhat k (composeStages F k x)) +
          distFn (k + 1) (Fhat k (composeStages F k x)) (F k (composeStages F k x)) := hstep_tri
      _ ≤ L k * distFn k (composeStages Fhat k x) (composeStages F k x) + ε k :=
          add_le_add hstep_lip hstep_err
      _ ≤ L k * (∑ ℓ ∈ Finset.range k, (∏ j ∈ Finset.Ico (ℓ + 1) k, L j) * ε ℓ) + ε k :=
          add_le_add (mul_le_mul_of_nonneg_left hih hLk_nn) le_rfl
      _ = ∑ ℓ ∈ Finset.range (k + 1), (∏ j ∈ Finset.Ico (ℓ + 1) (k + 1), L j) * ε ℓ := hsum_step

/-- **Non-Exploding 1-Lipschitz Specialization**: `≤ D * ε₀`. -/
theorem compositional_error_propagation_contractive {H : ℕ → Type*}
    (distFn : ∀ ℓ, H ℓ → H ℓ → ℝ)
    (hself : ∀ ℓ (u : H ℓ), distFn ℓ u u = 0)
    (htri : ∀ ℓ (u v w' : H ℓ), distFn ℓ u w' ≤ distFn ℓ u v + distFn ℓ v w')
    (F Fhat : ∀ ℓ, H ℓ → H (ℓ + 1))
    (L ε : ℕ → ℝ) {ε₀ : ℝ} (D : ℕ) (x : H 0)
    (hL_nn : ∀ j < D, 0 ≤ L j) (hL_le1 : ∀ j < D, L j ≤ 1)
    (hLip : ∀ j < D, ∀ u v : H j, distFn (j + 1) (Fhat j u) (Fhat j v) ≤ L j * distFn j u v)
    (hErr : ∀ ℓ < D,
      distFn (ℓ + 1) (Fhat ℓ (composeStages F ℓ x)) (F ℓ (composeStages F ℓ x)) ≤ ε ℓ)
    (hε_nn : ∀ ℓ < D, 0 ≤ ε ℓ) (hε_le : ∀ ℓ < D, ε ℓ ≤ ε₀) :
    distFn D (composeStages Fhat D x) (composeStages F D x) ≤ (D : ℝ) * ε₀ := by
  have hgen := compositional_error_propagation distFn hself htri F Fhat L ε D x hL_nn hLip hErr
  refine le_trans hgen ?_
  calc ∑ ℓ ∈ Finset.range D, (∏ j ∈ Finset.Ico (ℓ + 1) D, L j) * ε ℓ
      ≤ ∑ ℓ ∈ Finset.range D, (1 : ℝ) * ε₀ := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ_lt : ℓ < D := Finset.mem_range.mp hℓ
        have hprod_le1 : ∏ j ∈ Finset.Ico (ℓ + 1) D, L j ≤ 1 := by
          have haux : ∀ (s : Finset ℕ), (∀ j ∈ s, 0 ≤ L j) → (∀ j ∈ s, L j ≤ 1) →
              ∏ j ∈ s, L j ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => intros; simp
            | @insert a s ha ihs =>
              intro hnn hle
              rw [Finset.prod_insert ha]
              have h1 : L a ≤ 1 := hle a (Finset.mem_insert_self a s)
              have h2 : ∏ j ∈ s, L j ≤ 1 :=
                ihs (fun j hj => hnn j (Finset.mem_insert_of_mem hj))
                  (fun j hj => hle j (Finset.mem_insert_of_mem hj))
              have h2nn : 0 ≤ ∏ j ∈ s, L j :=
                Finset.prod_nonneg fun j hj => hnn j (Finset.mem_insert_of_mem hj)
              nlinarith [hnn a (Finset.mem_insert_self a s)]
          exact haux (Finset.Ico (ℓ + 1) D)
            (fun j hj => hL_nn j (Finset.mem_Ico.mp hj).2)
            (fun j hj => hL_le1 j (Finset.mem_Ico.mp hj).2)
        exact mul_le_mul hprod_le1 (hε_le ℓ hℓ_lt) (hε_nn ℓ hℓ_lt) zero_le_one
    _ = (D : ℝ) * ε₀ := by simp

/-- **Depth-Independent Compositional Error Propagation for `1 / D`-Scaled Deep Residual Rollouts
(Grounded on `Theorems.Robustness.DeepResidualScaling`)**:
`l2Norm (deepResidualRollout D W σ (1 / D) x - composeStages F D x) ≤ exp(c) * D * ε₀`. -/
theorem compositional_error_propagation_deepResidual {d D : ℕ} (hD : 0 < D)
    (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {c ε₀ : ℝ} (hc : 0 ≤ c)
    (hL_σ : ∀ t < D, 0 ≤ L_σ t)
    (hActLip : ∀ t < D, ∀ a b : ℝ, |σ t a - σ t b| ≤ L_σ t * |a - b|)
    (hW : ∀ t < D, L_σ t * Real.sqrt (frobeniusSq (W t)) ≤ c)
    (F : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℕ → ℝ) (x : Fin d → ℝ)
    (hErr : ∀ ℓ < D,
      l2Norm (fun i =>
        scaledResidualStep (composeStages (H := fun _ => Fin d → ℝ) F ℓ x) (W ℓ) (σ ℓ)
          (1 / (D : ℝ)) i -
          F ℓ (composeStages (H := fun _ => Fin d → ℝ) F ℓ x) i) ≤ ε ℓ)
    (hε_nn : ∀ ℓ < D, 0 ≤ ε ℓ) (hε_le : ∀ ℓ < D, ε ℓ ≤ ε₀) :
    l2Norm (fun i =>
      deepResidualRollout D W σ (1 / (D : ℝ)) x i -
        composeStages (H := fun _ => Fin d → ℝ) F D x i) ≤
      Real.exp c * (D : ℝ) * ε₀ := by
  have hcomp_res : ∀ k : ℕ,
      composeStages (H := fun _ => Fin d → ℝ)
        (fun t u => scaledResidualStep u (W t) (σ t) (1 / (D : ℝ))) k x =
        deepResidualRollout k W σ (1 / (D : ℝ)) x := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih => simp only [composeStages, deepResidualRollout_succ, ih]
  let distL2 : ∀ _ : ℕ, (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun _ u v => l2Norm (fun i => u i - v i)
  have hself : ∀ ℓ (u : Fin d → ℝ), distL2 ℓ u u = 0 := by intro _ u; simp [distL2, l2Norm]
  have htri : ∀ ℓ (u v w' : Fin d → ℝ), distL2 ℓ u w' ≤ distL2 ℓ u v + distL2 ℓ v w' :=
    fun _ u v w' => l2Norm_sub_le u v w'
  have hscale_nn : 0 ≤ (1 : ℝ) / (D : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg D)
  have hbase_ge1 : (1 : ℝ) ≤ 1 + c / (D : ℝ) := by
    have : 0 ≤ c / (D : ℝ) := div_nonneg hc (Nat.cast_nonneg D)
    linarith
  have hLip : ∀ j < D, ∀ u v : Fin d → ℝ,
      distL2 (j + 1) (scaledResidualStep u (W j) (σ j) (1 / (D : ℝ)))
        (scaledResidualStep v (W j) (σ j) (1 / (D : ℝ))) ≤
        (1 + c / (D : ℝ)) * distL2 j u v := by
    intro j hj u v
    have hstep := scaledResidualStep_l2Norm_le_of_bound (W j) (σ j) (1 / (D : ℝ))
      (hL_σ j hj) (hActLip j hj) (hW j hj) u v
    have habs : 1 + |(1 : ℝ) / (D : ℝ)| * c = 1 + c / (D : ℝ) := by
      rw [abs_of_nonneg hscale_nn]; ring
    rwa [habs] at hstep
  have hgen := compositional_error_propagation distL2 hself htri F
    (fun t u => scaledResidualStep u (W t) (σ t) (1 / (D : ℝ)))
    (fun _ => 1 + c / (D : ℝ)) ε D x
    (fun _ _ => le_trans zero_le_one hbase_ge1) hLip hErr
  rw [hcomp_res D] at hgen
  refine le_trans hgen ?_
  have hexp : (1 + c / (D : ℝ)) ^ D ≤ Real.exp c := one_add_div_pow_le_exp hD hc
  calc ∑ ℓ ∈ Finset.range D, (∏ _j ∈ Finset.Ico (ℓ + 1) D, (1 + c / (D : ℝ))) * ε ℓ
      ≤ ∑ ℓ ∈ Finset.range D, Real.exp c * ε₀ := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ_lt : ℓ < D := Finset.mem_range.mp hℓ
        have hprod : ∏ _j ∈ Finset.Ico (ℓ + 1) D, (1 + c / (D : ℝ)) ≤ Real.exp c := by
          rw [Finset.prod_const, Nat.card_Ico]
          exact le_trans (pow_le_pow_right₀ hbase_ge1 (by omega : D - (ℓ + 1) ≤ D)) hexp
        exact mul_le_mul hprod (hε_le ℓ hℓ_lt) (hε_nn ℓ hℓ_lt) (le_of_lt (Real.exp_pos c))
    _ = Real.exp c * (D : ℝ) * ε₀ := by simp; ring

end CompositionalErrorPropagation

/-! ### Section 2B: Flat / Shallow Barrier via `Foundations.Analysis.BooleanFourier` -/

section FlatShallowBarrier

/-- A function `f : HBool D → ℝ` is a degree-`< 2^D` multilinear polynomial on `{±1}^{2^D}` if its
Walsh–Fourier expansion has zero coefficient on the full parity character `Finset.univ`. -/
def IsDegreeLtFullPoly (D : ℕ) (f : HBool D → ℝ) : Prop :=
  ∃ coeff : Finset (Fin (2 ^ D)) → ℝ,
    (∀ S : Finset (Fin (2 ^ D)), S.card = 2 ^ D → coeff S = 0) ∧
    ∀ x : HBool D, f x = ∑ S : Finset (Fin (2 ^ D)), coeff S * walshCharBool S x

/-- Every linear / affine model `b + ∑ i, wt i * pm1 (x i)` on `{±1}^{2^D}` (`D ≥ 1`) has degree
`< 2^D`. -/
theorem linearModel_isDegreeLtFullPoly {D : ℕ} (hD : 1 ≤ D)
    (b : ℝ) (wt : Fin (2 ^ D) → ℝ) :
    IsDegreeLtFullPoly D (fun x => b + ∑ i : Fin (2 ^ D), wt i * pm1 (x i)) := by
  have h2D : 2 ≤ 2 ^ D := by
    have : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) hD
    simpa using this
  let coeff : Finset (Fin (2 ^ D)) → ℝ := fun S =>
    if S = ∅ then b
    else if h : ∃ i : Fin (2 ^ D), S = {i} then wt (Classical.choose h)
    else 0
  refine ⟨coeff, ?_, ?_⟩
  · intro S hcard
    have hne0 : S ≠ ∅ := by intro h; rw [h, Finset.card_empty] at hcard; omega
    have hne1 : ¬∃ i : Fin (2 ^ D), S = {i} := by
      rintro ⟨i, rfl⟩; rw [Finset.card_singleton] at hcard; omega
    simp [coeff, hne0, hne1]
  · intro x
    let active : Finset (Finset (Fin (2 ^ D))) :=
      insert ∅ (Finset.univ.image fun i : Fin (2 ^ D) => ({i} : Finset (Fin (2 ^ D))))
    have hzero : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (2 ^ D)))), S ∉ active →
        coeff S * walshCharBool S x = 0 := by
      intro S _ hS
      have hne0 : S ≠ ∅ := fun h => hS (by simp [active, h])
      have hne1 : ¬∃ i : Fin (2 ^ D), S = {i} := by
        rintro ⟨i, rfl⟩
        exact hS (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      simp [coeff, hne0, hne1]
    rw [← Finset.sum_subset (Finset.subset_univ active) hzero]
    have hnotmem : (∅ : Finset (Fin (2 ^ D))) ∉
        Finset.univ.image (fun i : Fin (2 ^ D) => ({i} : Finset (Fin (2 ^ D)))) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i; exact Finset.singleton_ne_empty i
    rw [Finset.sum_insert hnotmem]
    have h0 : coeff ∅ * walshCharBool ∅ x = b := by simp [coeff, walshCharBool]
    rw [h0]
    dsimp only
    congr 1
    rw [Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne0 : ({i} : Finset (Fin (2 ^ D))) ≠ ∅ := Finset.singleton_ne_empty i
    simp [coeff, hne0, walshCharBool]

/-- Every arbitrary nonlinear additive model `x ↦ ∑ i, φ i (x i)` on `{±1}^{2^D}` (`D ≥ 1`)
reduces identically to an affine model, hence has degree `< 2^D`. -/
theorem additiveModel_isDegreeLtFullPoly {D : ℕ} (hD : 1 ≤ D)
    (φ : Fin (2 ^ D) → ℝ → ℝ) :
    IsDegreeLtFullPoly D (fun x => ∑ i : Fin (2 ^ D), φ i (pm1 (x i))) := by
  let b : ℝ := ∑ i : Fin (2 ^ D), (φ i 1 + φ i (-1)) / 2
  let wt : Fin (2 ^ D) → ℝ := fun i => (φ i 1 - φ i (-1)) / 2
  have heq : (fun x : HBool D => ∑ i : Fin (2 ^ D), φ i (pm1 (x i))) =
      fun x => b + ∑ i : Fin (2 ^ D), wt i * pm1 (x i) := by
    funext x
    dsimp only [b, wt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp [pm1] <;> ring
  rw [heq]
  exact linearModel_isDegreeLtFullPoly hD b wt

/-- **Flat / Shallow Barrier (Exact Orthogonality & `MSE ≥ 1` for All Degree-`< 2^D` Models)**:
reuses `Foundations.Analysis.BooleanFourier.walshCharBool_orthogonal`. -/
theorem hierTree_low_degree_orthogonality_and_mse {D : ℕ} (spec : HierTreeSpec D)
    (hs : spec.IsSignTree) {f : HBool D → ℝ} (hf : IsDegreeLtFullPoly D f) :
    hypercubeMean (fun x => f x * spec.eval (embedHBool x)) = 0 ∧
    hypercubeMean (fun x => (f x - spec.eval (embedHBool x)) ^ 2) =
      hypercubeMean (fun x => f x ^ 2) + 1 ∧
    (1 : ℝ) ≤ hypercubeMean (fun x => (f x - spec.eval (embedHBool x)) ^ 2) := by
  obtain ⟨coeff, htop, hf_eq⟩ := hf
  have htree : ∀ x : HBool D,
      spec.eval (embedHBool x) = spec.weightProd * walshCharBool Finset.univ x := by
    intro x
    rw [spec.eval_eq_weightProd_mul_prod (embedHBool x)]
    rfl
  have horth : hypercubeMean (fun x => f x * spec.eval (embedHBool x)) = 0 := by
    have hfun : (fun x : HBool D => f x * spec.eval (embedHBool x)) =
        fun x => ∑ S : Finset (Fin (2 ^ D)),
          (coeff S * spec.weightProd) * (walshCharBool S x * walshCharBool Finset.univ x) := by
      funext x
      rw [hf_eq x, htree x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hfun, hypercubeMean_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [hypercubeMean_smul]
    by_cases hSu : S = Finset.univ
    · subst hSu
      have hc0 : coeff Finset.univ = 0 := htop Finset.univ (by simp)
      simp [hc0]
    · rw [walshCharBool_orthogonal hSu, mul_zero]
  have hsq_tree : ∀ x : HBool D, spec.eval (embedHBool x) ^ 2 = 1 := by
    intro x
    rw [htree x, mul_pow]
    have hw2 : spec.weightProd ^ 2 = 1 := by
      rcases spec.weightProd_sign hs with h | h <;> simp [h]
    have hchi2 : walshCharBool Finset.univ x ^ 2 = 1 := by
      rw [sq]; exact walshCharBool_sq Finset.univ x
    rw [hw2, hchi2, one_mul]
  have hmse : hypercubeMean (fun x => (f x - spec.eval (embedHBool x)) ^ 2) =
      hypercubeMean (fun x => f x ^ 2) + 1 := by
    have hexp : (fun x : HBool D => (f x - spec.eval (embedHBool x)) ^ 2) =
        fun x => (f x ^ 2 + (-2) * (f x * spec.eval (embedHBool x))) + 1 := by
      funext x
      have := hsq_tree x
      nlinarith
    rw [hexp, hypercubeMean_add, hypercubeMean_add, hypercubeMean_smul, horth,
      hypercubeMean_const]
    ring
  have hge1 : (1 : ℝ) ≤ hypercubeMean (fun x => (f x - spec.eval (embedHBool x)) ^ 2) := by
    rw [hmse]
    have hnn : 0 ≤ hypercubeMean (fun x => f x ^ 2) := hypercubeMean_nonneg fun x => sq_nonneg (f x)
    linarith
  exact ⟨horth, hmse, hge1⟩

/-- Every linear / affine model on `{±1}^{2^D}` (`D ≥ 1`) suffers `MSE ≥ 1` on `hierTree`. -/
theorem hierTree_linear_mse_ge_one {D : ℕ} (hD : 1 ≤ D) (spec : HierTreeSpec D)
    (hs : spec.IsSignTree) (b : ℝ) (wt : Fin (2 ^ D) → ℝ) :
    (1 : ℝ) ≤ hypercubeMean (fun x =>
      ((b + ∑ i : Fin (2 ^ D), wt i * pm1 (x i)) - spec.eval (embedHBool x)) ^ 2) :=
  (hierTree_low_degree_orthogonality_and_mse spec hs (linearModel_isDegreeLtFullPoly hD b wt)).2.2

/-- Every arbitrary nonlinear additive model `∑ i, φ i (x_i)` (`D ≥ 1`) suffers `MSE ≥ 1`. -/
theorem hierTree_additive_mse_ge_one {D : ℕ} (hD : 1 ≤ D) (spec : HierTreeSpec D)
    (hs : spec.IsSignTree) (φ : Fin (2 ^ D) → ℝ → ℝ) :
    (1 : ℝ) ≤ hypercubeMean (fun x =>
      ((∑ i : Fin (2 ^ D), φ i (pm1 (x i))) - spec.eval (embedHBool x)) ^ 2) :=
  (hierTree_low_degree_orthogonality_and_mse spec hs (additiveModel_isDegreeLtFullPoly hD φ)).2.2

/-- **Doubly-Exponential Flat Lookup Barrier vs `O(2^D)` Compositional Tree**: -/
theorem hierTree_vs_flatLookup_doubly_exponential (D : ℕ) (spec : HierTreeSpec D) :
    Fintype.card (HBool D) = 2 ^ (2 ^ D) ∧
    Module.finrank ℝ (HBool D → ℝ) = 2 ^ (2 ^ D) ∧
    spec.paramCount = 2 ^ D ∧
    spec.paramCount < 2 ^ (2 ^ D) := by
  have hcard : Fintype.card (HBool D) = 2 ^ (2 ^ D) := by simp [HBool]
  refine ⟨hcard, ?_, spec.paramCount_eq, ?_⟩
  · rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hcard,
      Module.finrank_self, smul_eq_mul, mul_one]
  · rw [spec.paramCount_eq]
    exact Nat.lt_two_pow_self

end FlatShallowBarrier

/-! ### Section 2C: Hierarchical Bottom-Up Layerwise 1-Step GD Feature Recovery -/

section LayerwiseFeatureLearning

/-- Intermediate feature vector at height `h ≤ d` (`h = d` is the leaf layer of width `2^d`,
`h = 0` is the single root node). -/
def HierTreeSpec.heightState : {d : ℕ} → HierTreeSpec d → (h : ℕ) → h ≤ d →
    (Fin (2 ^ d) → ℝ) → (Fin (2 ^ h) → ℝ)
  | 0, .root _, h, hh, x => fun j => x (Fin.cast (congrArg (2 ^ ·) (Nat.eq_zero_of_le_zero hh)) j)
  | d + 1, .branch perm gateW parent, h, hh, x =>
    if heq : h = d + 1 then
      fun j => x (Fin.cast (congrArg (2 ^ ·) heq) j)
    else
      parent.heightState h (by omega) (treeMulLayer perm gateW x)

/-- At height `h < d`, extract the hidden sibling pair `(a, b)` in `Fin (2^(h + 1))` and gate weight
`s` forming node `j : Fin (2^h)`. -/
def HierTreeSpec.heightNodePair : {d : ℕ} → HierTreeSpec d → (h : ℕ) → h < d →
    Fin (2 ^ h) → Fin (2 ^ (h + 1)) × Fin (2 ^ (h + 1)) × ℝ
  | 0, .root _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | d + 1, .branch perm gateW parent, h, hh, j =>
    if heq : h = d then
      (Fin.cast (congrArg (fun n => 2 ^ (n + 1)) heq.symm)
        (perm ⟨2 * j.val, by
          have hj : j.val < 2 ^ d := by simpa [heq] using j.isLt
          rw [pow_succ']; omega⟩),
       Fin.cast (congrArg (fun n => 2 ^ (n + 1)) heq.symm)
        (perm ⟨2 * j.val + 1, by
          have hj : j.val < 2 ^ d := by simpa [heq] using j.isLt
          rw [pow_succ']; omega⟩),
       gateW (Fin.cast (congrArg (2 ^ ·) heq) j))
    else
      parent.heightNodePair h (by omega) j

/-- Support block of node `j : Fin (2^h)` at height `h ≤ d` inside the leaf indices `Fin (2^d)`. -/
def HierTreeSpec.heightBlock : {d : ℕ} → HierTreeSpec d → (h : ℕ) → h ≤ d →
    Fin (2 ^ h) → Finset (Fin (2 ^ d))
  | 0, .root _, h, hh, j => {Fin.cast (congrArg (2 ^ ·) (Nat.eq_zero_of_le_zero hh)) j}
  | d + 1, .branch perm _ parent, h, hh, j =>
    if heq : h = d + 1 then
      {Fin.cast (congrArg (2 ^ ·) heq) j}
    else
      (parent.heightBlock h (by omega) j).biUnion fun m =>
        {perm ⟨2 * m.val, by have := m.isLt; rw [pow_succ']; omega⟩,
         perm ⟨2 * m.val + 1, by have := m.isLt; rw [pow_succ']; omega⟩}

/-- Sign of node `j : Fin (2^h)` at height `h ≤ d` in its Walsh character representation. -/
def HierTreeSpec.heightSign : {d : ℕ} → HierTreeSpec d → (h : ℕ) → h ≤ d →
    Fin (2 ^ h) → ℝ
  | 0, .root _, _, _, _ => 1
  | d + 1, .branch _ gateW parent, h, hh, j =>
    if heq : h = d + 1 then
      1
    else
      parent.heightSign h (by omega) j * ∏ m ∈ parent.heightBlock h (by omega) j, gateW m

theorem HierTreeSpec.heightState_top {d : ℕ} (spec : HierTreeSpec d) (x : Fin (2 ^ d) → ℝ) :
    spec.heightState d le_rfl x = x := by
  cases spec with
  | root _ => funext j; rfl
  | branch _ _ _ => funext j; simp [HierTreeSpec.heightState]

theorem HierTreeSpec.heightState_branch_lt {d : ℕ} (perm : Equiv.Perm (Fin (2 ^ (d + 1))))
    (gateW : Fin (2 ^ d) → ℝ) (parent : HierTreeSpec d) {h : ℕ} (hh : h ≤ d)
    (x : Fin (2 ^ (d + 1)) → ℝ) :
    (HierTreeSpec.branch perm gateW parent).heightState h (Nat.le_succ_of_le hh) x =
      parent.heightState h hh (treeMulLayer perm gateW x) := by
  have hne : h ≠ d + 1 := by omega
  simp [HierTreeSpec.heightState, hne]

theorem HierTreeSpec.heightState_eq_pair {d : ℕ} (spec : HierTreeSpec d) :
    ∀ (h : ℕ) (hh : h < d) (x : Fin (2 ^ d) → ℝ) (j : Fin (2 ^ h)),
      spec.heightState h (Nat.le_of_lt hh) x j =
        (spec.heightNodePair h hh j).2.2 *
          (spec.heightState (h + 1) hh x (spec.heightNodePair h hh j).1 *
           spec.heightState (h + 1) hh x (spec.heightNodePair h hh j).2.1) := by
  induction spec with
  | root _ => intro h hh; exact absurd hh (Nat.not_lt_zero h)
  | @branch d perm gateW parent ih =>
    intro h hh x j
    by_cases heq : h = d
    · subst heq
      simp only [HierTreeSpec.heightNodePair, ↓reduceDIte, Fin.cast_refl]
      rw [HierTreeSpec.heightState_branch_lt perm gateW parent le_rfl x,
        parent.heightState_top (treeMulLayer perm gateW x),
        (HierTreeSpec.branch perm gateW parent).heightState_top x]
      rfl
    · have hlt : h < d := by omega
      simp only [HierTreeSpec.heightNodePair, heq, ↓reduceDIte]
      rw [HierTreeSpec.heightState_branch_lt perm gateW parent (Nat.le_of_lt hlt) x,
        HierTreeSpec.heightState_branch_lt perm gateW parent hlt x]
      exact ih h hlt (treeMulLayer perm gateW x) j

theorem HierTreeSpec.heightNodePair_disjoint {d : ℕ} (spec : HierTreeSpec d) :
    ∀ (h : ℕ) (hh : h < d),
      (∀ j, (spec.heightNodePair h hh j).1 ≠ (spec.heightNodePair h hh j).2.1) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        Disjoint ({(spec.heightNodePair h hh j₁).1, (spec.heightNodePair h hh j₁).2.1} :
            Finset (Fin (2 ^ (h + 1))))
          {(spec.heightNodePair h hh j₂).1, (spec.heightNodePair h hh j₂).2.1}) := by
  induction spec with
  | root _ => intro h hh; exact absurd hh (Nat.not_lt_zero h)
  | @branch d perm gateW parent ih =>
    intro h hh
    by_cases heq : h = d
    · subst heq
      refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
      · intro heq_p
        simp only [HierTreeSpec.heightNodePair, ↓reduceDIte, Fin.cast_refl] at heq_p
        have hv := congrArg Fin.val (perm.injective heq_p)
        dsimp at hv; omega
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [HierTreeSpec.heightNodePair, ↓reduceDIte, Fin.cast_refl,
          Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h1 | h1 <;>
          (have hv := congrArg Fin.val (perm.injective h1); dsimp at hv;
           exact hne (Fin.ext (by omega)))
    · have hlt : h < d := by omega
      simp only [HierTreeSpec.heightNodePair, heq, ↓reduceDIte]
      exact ih h hlt

theorem HierTreeSpec.heightNodePair_sign {d : ℕ} (spec : HierTreeSpec d) (hs : spec.IsSignTree) :
    ∀ (h : ℕ) (hh : h < d) (j : Fin (2 ^ h)),
      (spec.heightNodePair h hh j).2.2 = 1 ∨ (spec.heightNodePair h hh j).2.2 = -1 := by
  induction spec with
  | root _ => intro h hh; exact absurd hh (Nat.not_lt_zero h)
  | @branch d perm gateW parent ih =>
    intro h hh j
    by_cases heq : h = d
    · subst heq
      simp only [HierTreeSpec.heightNodePair, ↓reduceDIte, Fin.cast_refl]
      exact hs.1 j
    · simp only [HierTreeSpec.heightNodePair, heq, ↓reduceDIte]
      exact ih hs.2 h (by omega) j

/-- **Structural Walsh Partition Theorem for Intermediate Tree Nodes**: -/
theorem HierTreeSpec.heightState_walsh_structure {d : ℕ} (spec : HierTreeSpec d)
    (hs : spec.IsSignTree) :
    ∀ (h : ℕ) (hh : h ≤ d),
      (∀ j, (spec.heightBlock h hh j).card = 2 ^ (d - h)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (spec.heightBlock h hh j₁) (spec.heightBlock h hh j₂)) ∧
      (∀ j, spec.heightSign h hh j = 1 ∨ spec.heightSign h hh j = -1) ∧
      (∀ (x : HBool d) (j : Fin (2 ^ h)),
        spec.heightState h hh (embedHBool x) j =
          spec.heightSign h hh j * walshCharBool (spec.heightBlock h hh j) x) := by
  induction spec with
  | root outW =>
    intro h hh
    have hh0 : h = 0 := by omega
    subst hh0
    refine ⟨fun _ => by simp [HierTreeSpec.heightBlock],
      fun j₁ j₂ hne => absurd (Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)) hne,
      fun _ => Or.inl rfl,
      fun x j => by
        simp [HierTreeSpec.heightState, HierTreeSpec.heightSign, HierTreeSpec.heightBlock,
          embedHBool, walshCharBool]⟩
  | @branch d perm gateW parent ih =>
    intro h hh
    by_cases heq : h = d + 1
    · subst heq
      refine ⟨fun j => by simp [HierTreeSpec.heightBlock],
        fun j₁ j₂ hne => by
          simp only [HierTreeSpec.heightBlock, ↓reduceDIte, Fin.cast_refl, Finset.disjoint_singleton]
          exact hne,
        fun _ => Or.inl (by simp [HierTreeSpec.heightSign]),
        fun x j => by
          simp [HierTreeSpec.heightState, HierTreeSpec.heightSign, HierTreeSpec.heightBlock,
            embedHBool, walshCharBool]⟩
    · have hh' : h ≤ d := by omega
      obtain ⟨hcard', hdisj', hsign', heval'⟩ := ih hs.2 h hh'
      let pairB : Fin (2 ^ d) → Finset (Fin (2 ^ (d + 1))) := fun m =>
        {perm ⟨2 * m.val, by have := m.isLt; rw [pow_succ']; omega⟩,
         perm ⟨2 * m.val + 1, by have := m.isLt; rw [pow_succ']; omega⟩}
      have hpair_card : ∀ m, (pairB m).card = 2 := by
        intro m
        refine Finset.card_pair ?_
        intro heq_p
        have hv := congrArg Fin.val (perm.injective heq_p)
        dsimp at hv; omega
      have hpair_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (pairB m₁) (pairB m₂) := by
        intro m₁ m₂ hne
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [pairB, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h1 | h1 <;>
          (have hv := congrArg Fin.val (perm.injective h1); dsimp at hv;
           exact hne (Fin.ext (by omega)))
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        simp only [HierTreeSpec.heightBlock, heq, ↓reduceDIte]
        change ((parent.heightBlock h hh' j).biUnion pairB).card = 2 ^ (d + 1 - h)
        rw [Finset.card_biUnion (fun m₁ _ m₂ _ hne => hpair_disj m₁ m₂ hne)]
        have hsub_eq : d + 1 - h = (d - h) + 1 := by omega
        calc ∑ m ∈ parent.heightBlock h hh' j, (pairB m).card
            = ∑ _m ∈ parent.heightBlock h hh' j, 2 :=
              Finset.sum_congr rfl fun m _ => hpair_card m
          _ = (parent.heightBlock h hh' j).card * 2 := by simp
          _ = 2 ^ (d - h) * 2 := by rw [hcard' j]
          _ = 2 ^ (d + 1 - h) := by rw [hsub_eq, pow_succ]
      · intro j₁ j₂ hne
        simp only [HierTreeSpec.heightBlock, heq, ↓reduceDIte]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_biUnion.mp hu1 with ⟨m₁, hm₁, hu_m1⟩
        rcases Finset.mem_biUnion.mp hu2 with ⟨m₂, hm₂, hu_m2⟩
        have hm_ne : m₁ ≠ m₂ := fun hm => by
          subst hm; exact Finset.disjoint_left.mp (hdisj' j₁ j₂ hne) hm₁ hm₂
        exact Finset.disjoint_left.mp (hpair_disj m₁ m₂ hm_ne) hu_m1 hu_m2
      · intro j
        simp only [HierTreeSpec.heightSign, heq, ↓reduceDIte]
        have hpg : ∀ I : Finset (Fin (2 ^ d)),
            (∏ m ∈ I, gateW m) = 1 ∨ (∏ m ∈ I, gateW m) = -1 := by
          intro I
          induction I using Finset.induction_on with
          | empty => exact Or.inl rfl
          | @insert a I ha ihI =>
            rw [Finset.prod_insert ha]
            rcases hs.1 a with h1 | h1 <;> rcases ihI with h2 | h2 <;> simp [h1, h2]
        rcases hsign' j with h1 | h1 <;> rcases hpg (parent.heightBlock h hh' j) with h2 | h2 <;>
          simp [h1, h2]
      · intro x j
        let x' : HBool d := fun m => decide (treeMulLayer perm gateW (embedHBool x) m = 1)
        have hx'_eq : embedHBool x' = treeMulLayer perm gateW (embedHBool x) := by
          funext m
          have hpm1 : treeMulLayer perm gateW (embedHBool x) m = 1 ∨
              treeMulLayer perm gateW (embedHBool x) m = -1 := by
            unfold treeMulLayer embedHBool
            have ha := pm1_eq_pos_or_neg
              (x (perm ⟨2 * m.val, by have := m.isLt; rw [pow_succ']; omega⟩))
            have hb := pm1_eq_pos_or_neg
              (x (perm ⟨2 * m.val + 1, by have := m.isLt; rw [pow_succ']; omega⟩))
            rcases hs.1 m with h1 | h1 <;> rcases ha with h2 | h2 <;> rcases hb with h3 | h3 <;>
              simp [h1, h2, h3]
          rcases hpm1 with hv | hv
          · simp [embedHBool, x', pm1, hv]
          · simp only [embedHBool, x', pm1, hv]; norm_num
        have hstep := heval' x' j
        rw [hx'_eq] at hstep
        rw [HierTreeSpec.heightState_branch_lt perm gateW parent hh' (embedHBool x), hstep]
        simp only [HierTreeSpec.heightSign, HierTreeSpec.heightBlock, heq, ↓reduceDIte]
        change parent.heightSign h hh' j * walshCharBool (parent.heightBlock h hh' j) x' =
          (parent.heightSign h hh' j * ∏ m ∈ parent.heightBlock h hh' j, gateW m) *
            walshCharBool ((parent.heightBlock h hh' j).biUnion pairB) x
        unfold walshCharBool
        rw [Finset.prod_biUnion (fun m₁ _ m₂ _ hne => hpair_disj m₁ m₂ hne)]
        have hprod_eq : (∏ m ∈ parent.heightBlock h hh' j, pm1 (x' m)) =
            (∏ m ∈ parent.heightBlock h hh' j, gateW m) *
              ∏ m ∈ parent.heightBlock h hh' j, ∏ i ∈ pairB m, pm1 (x i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun m _ => ?_
          have hxm : pm1 (x' m) = treeMulLayer perm gateW (embedHBool x) m := congrFun hx'_eq m
          rw [hxm]
          unfold treeMulLayer embedHBool
          have hne_pair : perm ⟨2 * m.val, by have := m.isLt; rw [pow_succ']; omega⟩ ≠
              perm ⟨2 * m.val + 1, by have := m.isLt; rw [pow_succ']; omega⟩ := by
            intro heq_p; have hv := congrArg Fin.val (perm.injective heq_p); dsimp at hv; omega
          change gateW m * _ = gateW m * ∏ i ∈ pairB m, pm1 (x i)
          congr 1
          simp only [pairB, Finset.prod_pair hne_pair]
        rw [hprod_eq]
        ring

theorem HierTreeSpec.heightState_eq_pos_or_neg {d : ℕ} (spec : HierTreeSpec d)
    (hs : spec.IsSignTree) (h : ℕ) (hh : h ≤ d) (x : HBool d) (j : Fin (2 ^ h)) :
    spec.heightState h hh (embedHBool x) j = 1 ∨ spec.heightState h hh (embedHBool x) j = -1 := by
  obtain ⟨_, _, hsign, heval⟩ := spec.heightState_walsh_structure hs h hh
  rw [heval x j]
  rcases hsign j with h1 | h1 <;>
    rcases walshCharBool_eq_pos_or_neg (spec.heightBlock h hh j) x with h2 | h2 <;>
    simp [h1, h2]

/-- Single-scalar hierarchical staircase target summing all `2^D - 1` internal tree nodes across
heights `h = 0, ..., D - 1`. -/
def hierStaircaseTarget {D : ℕ} (spec : HierTreeSpec D) (x : HBool D) : ℝ :=
  ∑ h : Fin D, ∑ j : Fin (2 ^ h.val), spec.heightState h.val (Nat.le_of_lt h.isLt) (embedHBool x) j

theorem hierStaircaseTarget_mem_Icc {D : ℕ} (spec : HierTreeSpec D) (hs : spec.IsSignTree)
    (x : HBool D) :
    hierStaircaseTarget spec x ∈ Set.Icc (-(2 ^ D : ℝ)) (2 ^ D : ℝ) := by
  have hsum_pow : ∀ k : ℕ, ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
  have hcount : ∑ h : Fin D, 2 ^ h.val = 2 ^ D - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => 2 ^ r) D, hsum_pow D]
  have habs : |hierStaircaseTarget spec x| ≤ (2 ^ D : ℝ) := by
    calc |hierStaircaseTarget spec x|
        ≤ ∑ h : Fin D, |∑ j : Fin (2 ^ h.val),
            spec.heightState h.val (Nat.le_of_lt h.isLt) (embedHBool x) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h : Fin D, ∑ j : Fin (2 ^ h.val),
            |spec.heightState h.val (Nat.le_of_lt h.isLt) (embedHBool x) j| :=
          Finset.sum_le_sum fun h _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ h : Fin D, ∑ _j : Fin (2 ^ h.val), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => ?_
          rcases spec.heightState_eq_pos_or_neg hs h.val (Nat.le_of_lt h.isLt) x j with h1 | h1 <;>
            simp [h1]
      _ = ((∑ h : Fin D, 2 ^ h.val : ℕ) : ℝ) := by simp
      _ = ((2 ^ D - 1 : ℕ) : ℝ) := by rw [hcount]
      _ ≤ (2 ^ D : ℝ) := by exact_mod_cast Nat.sub_le (2 ^ D) 1
  exact abs_le.mp habs

/-- **Exact Population Signal-vs-Orthogonality for Multi-Scale Node Targets**: -/
theorem hierTree_node_pair_correlation {D : ℕ} (spec : HierTreeSpec D) (hs : spec.IsSignTree)
    (h : ℕ) (hh : h < D) (j : Fin (2 ^ h)) (a b : Fin (2 ^ (h + 1))) (hab : a ≠ b) :
    hypercubeMean (fun x =>
      spec.heightState h (Nat.le_of_lt hh) (embedHBool x) j *
        (spec.heightState (h + 1) hh (embedHBool x) a *
         spec.heightState (h + 1) hh (embedHBool x) b)) =
    if ({a, b} : Finset (Fin (2 ^ (h + 1)))) =
        {(spec.heightNodePair h hh j).1, (spec.heightNodePair h hh j).2.1}
    then (spec.heightNodePair h hh j).2.2
    else 0 := by
  let a' := (spec.heightNodePair h hh j).1
  let b' := (spec.heightNodePair h hh j).2.1
  let s' := (spec.heightNodePair h hh j).2.2
  have hrec : ∀ x : HBool D,
      spec.heightState h (Nat.le_of_lt hh) (embedHBool x) j =
        s' * (spec.heightState (h + 1) hh (embedHBool x) a' *
              spec.heightState (h + 1) hh (embedHBool x) b') :=
    fun x => spec.heightState_eq_pair h hh (embedHBool x) j
  by_cases hpair : ({a, b} : Finset (Fin (2 ^ (h + 1)))) = {a', b'}
  · have hpair' : ({a, b} : Finset (Fin (2 ^ (h + 1)))) =
        {(spec.heightNodePair h hh j).1, (spec.heightNodePair h hh j).2.1} := hpair
    simp only [hpair', ↓reduceIte]
    have hprod_eq : ∀ x : HBool D,
        spec.heightState (h + 1) hh (embedHBool x) a *
          spec.heightState (h + 1) hh (embedHBool x) b =
        spec.heightState (h + 1) hh (embedHBool x) a' *
          spec.heightState (h + 1) hh (embedHBool x) b' := by
      intro x
      have ha_mem : a ∈ ({a', b'} : Finset _) := by rw [← hpair]; simp
      have hb_mem : b ∈ ({a', b'} : Finset _) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · ring
      · exact absurd rfl hab
    have hconst : (fun x : HBool D =>
        spec.heightState h (Nat.le_of_lt hh) (embedHBool x) j *
          (spec.heightState (h + 1) hh (embedHBool x) a *
           spec.heightState (h + 1) hh (embedHBool x) b)) = fun _ => s' := by
      funext x
      rw [hrec x, hprod_eq x]
      rcases spec.heightState_eq_pos_or_neg hs (h + 1) hh x a' with h1 | h1 <;>
        rcases spec.heightState_eq_pos_or_neg hs (h + 1) hh x b' with h2 | h2 <;>
        simp [h1, h2]
    rw [hconst, hypercubeMean_const]
  · have hpair' : ({a, b} : Finset (Fin (2 ^ (h + 1)))) ≠
        {(spec.heightNodePair h hh j).1, (spec.heightNodePair h hh j).2.1} := hpair
    simp only [hpair', ↓reduceIte]
    obtain ⟨hcard, hdisj, _, heval⟩ := spec.heightState_walsh_structure hs (h + 1) hh
    have hB_ab : ∀ x : HBool D,
        walshCharBool (spec.heightBlock (h + 1) hh a) x *
          walshCharBool (spec.heightBlock (h + 1) hh b) x =
        walshCharBool (spec.heightBlock (h + 1) hh a ∪ spec.heightBlock (h + 1) hh b) x := by
      intro x
      rw [walshCharBool_mul]
      have hd := hdisj a b hab
      congr 1; ext i
      simp only [Finset.mem_symmDiff, Finset.mem_union]
      have hnotboth := Finset.disjoint_left.mp hd
      tauto
    have hab' : a' ≠ b' := (spec.heightNodePair_disjoint h hh).1 j
    have hB_ab' : ∀ x : HBool D,
        walshCharBool (spec.heightBlock (h + 1) hh a') x *
          walshCharBool (spec.heightBlock (h + 1) hh b') x =
        walshCharBool (spec.heightBlock (h + 1) hh a' ∪ spec.heightBlock (h + 1) hh b') x := by
      intro x
      rw [walshCharBool_mul]
      have hd := hdisj a' b' hab'
      congr 1; ext i
      simp only [Finset.mem_symmDiff, Finset.mem_union]
      have hnotboth := Finset.disjoint_left.mp hd
      tauto
    have hne_union : spec.heightBlock (h + 1) hh a ∪ spec.heightBlock (h + 1) hh b ≠
        spec.heightBlock (h + 1) hh a' ∪ spec.heightBlock (h + 1) hh b' := by
      intro heq_u
      apply hpair
      have hne_block : ∀ u, (spec.heightBlock (h + 1) hh u).Nonempty := by
        intro u; rw [← Finset.card_pos, hcard u]; exact pow_pos (by omega) _
      have hsub1 : ∀ u ∈ ({a, b} : Finset _), u ∈ ({a', b'} : Finset _) := by
        intro u hu
        obtain ⟨z, hz⟩ := hne_block u
        have hzU : z ∈ spec.heightBlock (h + 1) hh a' ∪ spec.heightBlock (h + 1) hh b' := by
          rw [← heq_u]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_union_left _ hz
          · exact Finset.mem_union_right _ hz
        rcases Finset.mem_union.mp hzU with hz' | hz'
        · have : u = a' := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj u a' hne) hz hz'
          simp [this]
        · have : u = b' := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj u b' hne) hz hz'
          simp [this]
      have hsub2 : ∀ u ∈ ({a', b'} : Finset _), u ∈ ({a, b} : Finset _) := by
        intro u hu
        obtain ⟨z, hz⟩ := hne_block u
        have hzU : z ∈ spec.heightBlock (h + 1) hh a ∪ spec.heightBlock (h + 1) hh b := by
          rw [heq_u]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_union_left _ hz
          · exact Finset.mem_union_right _ hz
        rcases Finset.mem_union.mp hzU with hz' | hz'
        · have : u = a := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj u a hne) hz hz'
          simp [this]
        · have : u = b := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj u b hne) hz hz'
          simp [this]
      exact Finset.Subset.antisymm hsub1 hsub2
    let c_sign : ℝ := s' * spec.heightSign (h + 1) hh a' *
      spec.heightSign (h + 1) hh b' * spec.heightSign (h + 1) hh a *
      spec.heightSign (h + 1) hh b
    have hfun : (fun x : HBool D =>
        spec.heightState h (Nat.le_of_lt hh) (embedHBool x) j *
          (spec.heightState (h + 1) hh (embedHBool x) a *
           spec.heightState (h + 1) hh (embedHBool x) b)) =
        fun x => c_sign *
          (walshCharBool (spec.heightBlock (h + 1) hh a ∪ spec.heightBlock (h + 1) hh b) x *
           walshCharBool (spec.heightBlock (h + 1) hh a' ∪ spec.heightBlock (h + 1) hh b') x) := by
      funext x
      rw [hrec x, heval x a', heval x b', heval x a, heval x b]
      have h1 := hB_ab x
      have h2 := hB_ab' x
      dsimp only [c_sign]
      calc s' * (spec.heightSign (h + 1) hh a' *
              walshCharBool (spec.heightBlock (h + 1) hh a') x *
            (spec.heightSign (h + 1) hh b' *
              walshCharBool (spec.heightBlock (h + 1) hh b') x)) *
          (spec.heightSign (h + 1) hh a *
              walshCharBool (spec.heightBlock (h + 1) hh a) x *
            (spec.heightSign (h + 1) hh b *
              walshCharBool (spec.heightBlock (h + 1) hh b) x))
          = (s' * spec.heightSign (h + 1) hh a' * spec.heightSign (h + 1) hh b' *
              spec.heightSign (h + 1) hh a * spec.heightSign (h + 1) hh b) *
            ((walshCharBool (spec.heightBlock (h + 1) hh a) x *
              walshCharBool (spec.heightBlock (h + 1) hh b) x) *
             (walshCharBool (spec.heightBlock (h + 1) hh a') x *
              walshCharBool (spec.heightBlock (h + 1) hh b') x)) := by ring
        _ = _ := by rw [h1, h2]
    rw [hfun, hypercubeMean_smul, walshCharBool_orthogonal hne_union, mul_zero]

/-- **Exact Population Signal-vs-Orthogonality for the Single-Scalar Hierarchical Staircase**: -/
theorem hierStaircase_pair_correlation {D : ℕ} (spec : HierTreeSpec D) (hs : spec.IsSignTree)
    (h : Fin D) (a b : Fin (2 ^ (h.val + 1))) (hab : a ≠ b) :
    hypercubeMean (fun x =>
      hierStaircaseTarget spec x *
        (spec.heightState (h.val + 1) h.isLt (embedHBool x) a *
         spec.heightState (h.val + 1) h.isLt (embedHBool x) b)) =
    ∑ j : Fin (2 ^ h.val),
      if ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
          {(spec.heightNodePair h.val h.isLt j).1, (spec.heightNodePair h.val h.isLt j).2.1}
      then (spec.heightNodePair h.val h.isLt j).2.2
      else 0 := by
  have hdecomp : (fun x : HBool D =>
      hierStaircaseTarget spec x *
        (spec.heightState (h.val + 1) h.isLt (embedHBool x) a *
         spec.heightState (h.val + 1) h.isLt (embedHBool x) b)) =
      fun x => ∑ h' : Fin D, ∑ j : Fin (2 ^ h'.val),
        spec.heightState h'.val (Nat.le_of_lt h'.isLt) (embedHBool x) j *
          (spec.heightState (h.val + 1) h.isLt (embedHBool x) a *
           spec.heightState (h.val + 1) h.isLt (embedHBool x) b) := by
    funext x
    unfold hierStaircaseTarget
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => Finset.sum_mul _ _ _
  rw [hdecomp, hypercubeMean_sum]
  have hother : ∀ h' : Fin D, h' ≠ h →
      hypercubeMean (fun x => ∑ j : Fin (2 ^ h'.val),
        spec.heightState h'.val (Nat.le_of_lt h'.isLt) (embedHBool x) j *
          (spec.heightState (h.val + 1) h.isLt (embedHBool x) a *
           spec.heightState (h.val + 1) h.isLt (embedHBool x) b)) = 0 := by
    intro h' hne
    rw [hypercubeMean_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨hcard_h, hdisj_h, _, heval_h⟩ := spec.heightState_walsh_structure hs (h.val + 1) h.isLt
    obtain ⟨hcard_h', _, _, heval_h'⟩ :=
      spec.heightState_walsh_structure hs h'.val (Nat.le_of_lt h'.isLt)
    have hcard_union : (spec.heightBlock (h.val + 1) h.isLt a ∪
        spec.heightBlock (h.val + 1) h.isLt b).card = 2 ^ (D - h.val) := by
      have hsub : D - h.val = (D - (h.val + 1)) + 1 := by omega
      rw [Finset.card_union_of_disjoint (hdisj_h a b hab), hcard_h a, hcard_h b, hsub, pow_succ']
      ring
    have hne_set : spec.heightBlock h'.val (Nat.le_of_lt h'.isLt) j ≠
        spec.heightBlock (h.val + 1) h.isLt a ∪ spec.heightBlock (h.val + 1) h.isLt b := by
      intro heq_s
      have hceq := congrArg Finset.card heq_s
      rw [hcard_h' j, hcard_union] at hceq
      have hpow_inj : D - h'.val = D - h.val := Nat.pow_right_injective (by omega : 2 ≤ 2) hceq
      exact hne (Fin.ext (by omega))
    let c_s : ℝ := spec.heightSign h'.val (Nat.le_of_lt h'.isLt) j *
      spec.heightSign (h.val + 1) h.isLt a * spec.heightSign (h.val + 1) h.isLt b
    have hfun : (fun x : HBool D =>
        spec.heightState h'.val (Nat.le_of_lt h'.isLt) (embedHBool x) j *
          (spec.heightState (h.val + 1) h.isLt (embedHBool x) a *
           spec.heightState (h.val + 1) h.isLt (embedHBool x) b)) =
        fun x => c_s * (walshCharBool (spec.heightBlock h'.val (Nat.le_of_lt h'.isLt) j) x *
          walshCharBool (spec.heightBlock (h.val + 1) h.isLt a ∪
                     spec.heightBlock (h.val + 1) h.isLt b) x) := by
      funext x
      rw [heval_h' x j, heval_h x a, heval_h x b]
      have hmul : walshCharBool (spec.heightBlock (h.val + 1) h.isLt a) x *
          walshCharBool (spec.heightBlock (h.val + 1) h.isLt b) x =
          walshCharBool (spec.heightBlock (h.val + 1) h.isLt a ∪
                     spec.heightBlock (h.val + 1) h.isLt b) x := by
        rw [walshCharBool_mul]
        congr 1; ext i
        simp only [Finset.mem_symmDiff, Finset.mem_union]
        have hnb := Finset.disjoint_left.mp (hdisj_h a b hab)
        tauto
      dsimp only [c_s]
      calc spec.heightSign h'.val (Nat.le_of_lt h'.isLt) j *
            walshCharBool (spec.heightBlock h'.val (Nat.le_of_lt h'.isLt) j) x *
            (spec.heightSign (h.val + 1) h.isLt a *
              walshCharBool (spec.heightBlock (h.val + 1) h.isLt a) x *
            (spec.heightSign (h.val + 1) h.isLt b *
              walshCharBool (spec.heightBlock (h.val + 1) h.isLt b) x))
          = (spec.heightSign h'.val (Nat.le_of_lt h'.isLt) j *
              spec.heightSign (h.val + 1) h.isLt a *
              spec.heightSign (h.val + 1) h.isLt b) *
            (walshCharBool (spec.heightBlock h'.val (Nat.le_of_lt h'.isLt) j) x *
              (walshCharBool (spec.heightBlock (h.val + 1) h.isLt a) x *
               walshCharBool (spec.heightBlock (h.val + 1) h.isLt b) x)) := by ring
        _ = _ := by rw [hmul]
    rw [hfun, hypercubeMean_smul, walshCharBool_orthogonal hne_set, mul_zero]
  rw [Finset.sum_eq_single h (fun h' _ hne => hother h' hne)
      (fun hm => absurd (Finset.mem_univ h) hm),
    hypercubeMean_sum]
  refine Finset.sum_congr rfl fun j _ =>
    hierTree_node_pair_correlation spec hs h.val h.isLt j a b hab

/-- Two-sided Hoeffding inequality for `n` IID samples from a finite discrete probability law `D`. -/
theorem sampleMean_abs_sub_ge_le {Z : Type*} [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    [Countable Z]
    (D : Measure Z) [IsProbabilityMeasure D] (f : Z → ℝ) {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hbound : ∀ z, f z ∈ Set.Icc (-B) B) (n : ℕ) :
    sampleLaw D n {s : Sample Z n |
        t ≤ |(∑ i : Fin n, f (s i)) / (n : ℝ) - ∫ z, f z ∂D|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    have h12 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact le_trans prob_le_one h12
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hupper : ∀ (g : Z → ℝ), (∀ z, g z ∈ Set.Icc (-B) B) →
      sampleLaw D n {s : Sample Z n |
          t ≤ (∑ i : Fin n, g (s i)) / (n : ℝ) - ∫ z, g z ∂D} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2))) := by
    intro g hg
    set μ : Measure (Sample Z n) := sampleLaw D n
    set meanG : ℝ := ∫ z, g z ∂D
    have hg_meas : Measurable g := measurable_of_countable g
    have hmean : ∀ i : Fin n, ∫ s, g (s i) ∂μ = meanG := by
      intro i
      have hmap := (measurePreserving_eval_sampleLaw (D := D) (n := n) i).map_eq
      rw [show meanG = ∫ z, g z ∂D from rfl, ← hmap,
        integral_map (measurable_pi_apply i).aemeasurable
          (by rw [hmap]; exact hg_meas.aestronglyMeasurable)]
    let cB : ℝ≥0 := ⟨B ^ 2, sq_nonneg B⟩
    have hsub : ∀ i : Fin n, HasSubgaussianMGF (fun s : Sample Z n => g (s i) - meanG) cB μ := by
      intro i
      have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := -B) (b := B)
        (X := fun s : Sample Z n => g (s i))
        (hg_meas.comp (measurable_pi_apply i)).aemeasurable
        (Filter.Eventually.of_forall fun s => hg (s i))
      have hprox : ((‖B - (-B)‖₊ / 2) ^ 2 : ℝ≥0) = cB := by
        apply NNReal.eq
        change (((‖B - (-B)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = B ^ 2
        push_cast
        rw [sub_neg_eq_add, show B + B = 2 * B by ring, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 2 * B)]
        ring
      rw [hprox] at h
      simpa only [hmean i] using h
    have hindep : iIndepFun (fun (i : Fin n) (s : Sample Z n) => g (s i) - meanG) μ := by
      have := (iIndepFun_eval_sampleLaw (D := D) (n := n)).comp
        (fun _ : Fin n => fun z : Z => g z - meanG) (fun _ => hg_meas.sub_const meanG)
      simpa [μ, Function.comp_def] using this
    have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
      (c := fun _ : Fin n => cB) (s := Finset.univ) (fun i _ => hsub i)
      (ε := (n : ℝ) * t) (by positivity)
    have hc : ((∑ _i : Fin n, cB : ℝ≥0) : ℝ) = (n : ℝ) * B ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast [cB]; rfl
    rw [hc] at hH
    have hexp : -((n : ℝ) * t) ^ 2 / (2 * ((n : ℝ) * B ^ 2)) = -(n : ℝ) * t ^ 2 / (2 * B ^ 2) := by
      have hB_ne : B ≠ 0 := ne_of_gt hB
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hnR
      field_simp [hB_ne, hn_ne]
    rw [hexp] at hH
    have hsubset : {s : Sample Z n | t ≤ (∑ i : Fin n, g (s i)) / (n : ℝ) - meanG} ⊆
        {s : Sample Z n | (n : ℝ) * t ≤ ∑ i : Fin n, (g (s i) - meanG)} := by
      intro s hs
      simp only [Set.mem_ofPred_eq] at hs ⊢
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h1 : t + meanG ≤ (∑ i : Fin n, g (s i)) / (n : ℝ) := by linarith
      have h2 := (le_div_iff₀ hnR).mp h1
      linarith
    calc μ {s | t ≤ (∑ i : Fin n, g (s i)) / (n : ℝ) - meanG}
        ≤ μ {s | (n : ℝ) * t ≤ ∑ i : Fin n, (g (s i) - meanG)} := measure_mono hsubset
      _ = ENNReal.ofReal (μ.real {s | (n : ℝ) * t ≤ ∑ i : Fin n, (g (s i) - meanG)}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2))) := ENNReal.ofReal_le_ofReal hH
  have h1 := hupper f hbound
  have h2 := hupper (fun z => -f z) (fun z => ⟨by linarith [(hbound z).2], by linarith [(hbound z).1]⟩)
  have hsub : {s : Sample Z n | t ≤ |(∑ i : Fin n, f (s i)) / (n : ℝ) - ∫ z, f z ∂D|} ⊆
      {s : Sample Z n | t ≤ (∑ i : Fin n, f (s i)) / (n : ℝ) - ∫ z, f z ∂D} ∪
      {s : Sample Z n | t ≤ (∑ i : Fin n, (-f (s i))) / (n : ℝ) - ∫ z, (-f z) ∂D} := by
    intro s hs
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hs ⊢
    rw [integral_neg, Finset.sum_neg_distrib, neg_div]
    rcases le_abs.mp hs with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by linarith)
  calc sampleLaw D n {s | t ≤ |(∑ i : Fin n, f (s i)) / (n : ℝ) - ∫ z, f z ∂D|}
      ≤ sampleLaw D n {s | t ≤ (∑ i : Fin n, f (s i)) / (n : ℝ) - ∫ z, f z ∂D} +
        sampleLaw D n {s | t ≤ (∑ i : Fin n, (-f (s i))) / (n : ℝ) - ∫ z, (-f z) ∂D} :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2))) +
        ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2))) := by
        rw [← ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)), ← two_mul]

/-- One-step GD weight update on empirical squared loss for pair feature `φ(x)_a * φ(x)_b`. -/
def oneStepGDPairWeight {D n M : ℕ} (η : ℝ) (S : Sample (HBool D) n)
    (φ : HBool D → Fin M → ℝ) (y : HBool D → ℝ) (a b : Fin M) : ℝ :=
  η * ((∑ t : Fin n, y (S t) * (φ (S t) a * φ (S t) b)) / (n : ℝ))

/-- **Hierarchical Bottom-Up Layerwise 1-Step GD Recovery (Multi-Scale Node Observables)**:
grounded directly on `Foundations.Analysis.BooleanFourier.unifBoolCube (2 ^ D)`. -/
theorem hierTree_multiscale_layerwise_gd_recovery {D n : ℕ} (spec : HierTreeSpec D)
    (Y : ∀ (h : ℕ), h < D → Fin (2 ^ h) → HBool D → ℝ)
    {B γ η δ : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hη : 0 < η) (hδ : 0 < δ)
    (hs : spec.IsSignTree)
    (hY_bd : ∀ (h : ℕ) (hh : h < D) (j : Fin (2 ^ h)) (x : HBool D),
      Y h hh j x ∈ Set.Icc (-B) B)
    (hY_corr : ∀ (h : ℕ) (hh : h < D) (j : Fin (2 ^ h)) (a b : Fin (2 ^ (h + 1))), a ≠ b →
      hypercubeMean (fun x => Y h hh j x *
        (spec.heightState (h + 1) hh (embedHBool x) a *
         spec.heightState (h + 1) hh (embedHBool x) b)) =
      if ({a, b} : Finset (Fin (2 ^ (h + 1)))) =
          {(spec.heightNodePair h hh j).1, (spec.heightNodePair h hh j).2.1}
      then γ * (spec.heightNodePair h hh j).2.2
      else 0)
    (hn : (8 * B ^ 2 / γ ^ 2) * Real.log (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ) ≤ (n : ℝ)) :
    sampleLaw (unifBoolCube (2 ^ D)) n
      {S : Sample (HBool D) n |
        ¬(∀ (h : Fin D) (j : Fin (2 ^ h.val)) (a b : Fin (2 ^ (h.val + 1))), a ≠ b →
          let wt := oneStepGDPairWeight η S
            (fun x => spec.heightState (h.val + 1) h.isLt (embedHBool x))
            (Y h.val h.isLt j) a b
          if ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
              {(spec.heightNodePair h.val h.isLt j).1, (spec.heightNodePair h.val h.isLt j).2.1}
          then η * (γ / 2) < (spec.heightNodePair h.val h.isLt j).2.2 * wt
          else |wt| < η * (γ / 2))} ≤
      ENNReal.ofReal δ := by
  let μ := sampleLaw (unifBoolCube (2 ^ D)) n
  let badAt : ∀ (h : Fin D) (j : Fin (2 ^ h.val)) (a b : Fin (2 ^ (h.val + 1))),
      Set (Sample (HBool D) n) :=
    fun h j a b =>
      {S : Sample (HBool D) n |
        γ / 2 ≤ |(∑ t : Fin n,
          Y h.val h.isLt j (S t) *
            (spec.heightState (h.val + 1) h.isLt (embedHBool (S t)) a *
             spec.heightState (h.val + 1) h.isLt (embedHBool (S t)) b)) / (n : ℝ) -
          ∫ x, Y h.val h.isLt j x *
            (spec.heightState (h.val + 1) h.isLt (embedHBool x) a *
             spec.heightState (h.val + 1) h.isLt (embedHBool x) b) ∂(unifBoolCube (2 ^ D))|}
  have hsub : {S : Sample (HBool D) n |
        ¬(∀ (h : Fin D) (j : Fin (2 ^ h.val)) (a b : Fin (2 ^ (h.val + 1))), a ≠ b →
          let wt := oneStepGDPairWeight η S
            (fun x => spec.heightState (h.val + 1) h.isLt (embedHBool x))
            (Y h.val h.isLt j) a b
          if ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
              {(spec.heightNodePair h.val h.isLt j).1, (spec.heightNodePair h.val h.isLt j).2.1}
          then η * (γ / 2) < (spec.heightNodePair h.val h.isLt j).2.2 * wt
          else |wt| < η * (γ / 2))} ⊆
      ⋃ (h : Fin D) (j : Fin (2 ^ h.val))
        (a : Fin (2 ^ (h.val + 1))) (b : Fin (2 ^ (h.val + 1))), badAt h j a b := by
    intro S hS
    simp only [Set.mem_ofPred_eq, not_forall] at hS
    obtain ⟨h, j, a, b, hab, hfail⟩ := hS
    refine Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
      ⟨a, Set.mem_iUnion.mpr ⟨b, ?_⟩⟩⟩⟩
    by_contra hgood
    simp only [badAt, Set.mem_ofPred_eq, not_le, integral_unifBoolCube_eq_hypercubeMean] at hgood
    rw [hY_corr h.val h.isLt j a b hab] at hgood
    apply hfail
    dsimp only [oneStepGDPairWeight]
    by_cases hpair : ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
        {(spec.heightNodePair h.val h.isLt j).1, (spec.heightNodePair h.val h.isLt j).2.1}
    · simp only [hpair, ↓reduceIte] at hgood ⊢
      have hs' := spec.heightNodePair_sign hs h.val h.isLt j
      set emp : ℝ := (∑ t : Fin n,
          Y h.val h.isLt j (S t) *
            (spec.heightState (h.val + 1) h.isLt (embedHBool (S t)) a *
             spec.heightState (h.val + 1) h.isLt (embedHBool (S t)) b)) / (n : ℝ)
      rcases hs' with h1 | h1
      · rw [h1] at hgood ⊢
        have hlt : γ / 2 < emp := by linarith [(abs_lt.mp hgood).1]
        nlinarith
      · rw [h1] at hgood ⊢
        have hlt : emp < -(γ / 2) := by linarith [(abs_lt.mp hgood).2]
        nlinarith
    · simp only [hpair, ↓reduceIte, sub_zero] at hgood ⊢
      rw [abs_mul, abs_of_pos hη]
      exact mul_lt_mul_of_pos_left hgood hη
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · have hemp : (⋃ (h : Fin 0) (j : Fin (2 ^ h.val))
        (a : Fin (2 ^ (h.val + 1))) (b : Fin (2 ^ (h.val + 1))), badAt h j a b) = ∅ :=
      Set.iUnion_of_empty _
    calc μ _ ≤ μ ∅ := hemp ▸ measure_mono hsub
      _ = 0 := measure_empty
      _ ≤ ENNReal.ofReal δ := bot_le
  have hsingle : ∀ (h : Fin D) (j : Fin (2 ^ h.val)) (a b : Fin (2 ^ (h.val + 1))),
      μ (badAt h j a b) ≤ ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2))) := by
    intro h j a b
    refine sampleMean_abs_sub_ge_le (unifBoolCube (2 ^ D))
      (fun x => Y h.val h.isLt j x *
        (spec.heightState (h.val + 1) h.isLt (embedHBool x) a *
         spec.heightState (h.val + 1) h.isLt (embedHBool x) b))
      hB (by linarith) (fun x => ?_) n
    have hY := hY_bd h.val h.isLt j x
    rcases spec.heightState_eq_pos_or_neg hs (h.val + 1) h.isLt x a with h1 | h1 <;>
      rcases spec.heightState_eq_pos_or_neg hs (h.val + 1) h.isLt x b with h2 | h2 <;>
      simp only [h1, h2, mul_one, mul_neg, neg_neg] <;>
      exact ⟨by linarith [hY.1, hY.2], by linarith [hY.1, hY.2]⟩
  have hunion_bd :
      μ (⋃ (h : Fin D) (j : Fin (2 ^ h.val))
          (a : Fin (2 ^ (h.val + 1))) (b : Fin (2 ^ (h.val + 1))), badAt h j a b) ≤
        ENNReal.ofReal ((D : ℝ) * (2 ^ (3 * D) : ℝ) *
          (2 * Real.exp (-(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2)))) := by
    let p : ℝ := 2 * Real.exp (-(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2))
    have hlevel : ∀ h : Fin D,
        μ (⋃ (j : Fin (2 ^ h.val))
            (a : Fin (2 ^ (h.val + 1))) (b : Fin (2 ^ (h.val + 1))), badAt h j a b) ≤
          ((2 ^ (3 * D) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p := by
      intro h
      calc μ (⋃ j, ⋃ a, ⋃ b, badAt h j a b)
          ≤ ∑ j : Fin (2 ^ h.val), μ (⋃ a, ⋃ b, badAt h j a b) := measure_iUnion_fintype_le μ _
        _ ≤ ∑ j : Fin (2 ^ h.val), ∑ a : Fin (2 ^ (h.val + 1)), μ (⋃ b, badAt h j a b) :=
            Finset.sum_le_sum fun j _ => measure_iUnion_fintype_le μ _
        _ ≤ ∑ j : Fin (2 ^ h.val), ∑ a : Fin (2 ^ (h.val + 1)),
              ∑ b : Fin (2 ^ (h.val + 1)), μ (badAt h j a b) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => measure_iUnion_fintype_le μ _
        _ ≤ ∑ _j : Fin (2 ^ h.val), ∑ _a : Fin (2 ^ (h.val + 1)),
              ∑ _b : Fin (2 ^ (h.val + 1)), ENNReal.ofReal p :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun b _ => hsingle h j a b
        _ = ((2 ^ h.val * (2 ^ (h.val + 1) * 2 ^ (h.val + 1)) : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal p := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ ((2 ^ (3 * D) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p := by
            gcongr
            have hle_exp : h.val + (h.val + 1) + (h.val + 1) ≤ 3 * D := by omega
            calc 2 ^ h.val * (2 ^ (h.val + 1) * 2 ^ (h.val + 1))
                = 2 ^ (h.val + (h.val + 1) + (h.val + 1)) := by
                  rw [← pow_add, ← pow_add]; congr 1; omega
              _ ≤ 2 ^ (3 * D) := Nat.pow_le_pow_right (by omega) hle_exp
    calc μ (⋃ h, ⋃ j, ⋃ a, ⋃ b, badAt h j a b)
        ≤ ∑ h : Fin D, μ (⋃ j, ⋃ a, ⋃ b, badAt h j a b) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _h : Fin D, ((2 ^ (3 * D) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p :=
          Finset.sum_le_sum fun h _ => hlevel h
      _ = ((D : ℝ≥0∞) * ((2 ^ (3 * D) : ℕ) : ℝ≥0∞)) * ENNReal.ofReal p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ = ENNReal.ofReal ((D : ℝ) * (2 ^ (3 * D) : ℝ) * p) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (D : ℝ) * (2 ^ (3 * D) : ℝ)),
            ENNReal.ofReal_mul (Nat.cast_nonneg D)]
          simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          norm_cast
  have hreal_le : (D : ℝ) * (2 ^ (3 * D) : ℝ) *
      (2 * Real.exp (-(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2))) ≤ δ := by
    have hcoeff_pos : (0 : ℝ) < 2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) := by positivity
    have hratio_pos : (0 : ℝ) < 2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ := div_pos hcoeff_pos hδ
    have hexp_le : Real.exp (-(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2)) ≤
        δ / (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ)) := by
      have harg : Real.log (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ) ≤
          (n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2) := by
        have hpos_f : (0 : ℝ) < γ ^ 2 / (8 * B ^ 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hn (le_of_lt hpos_f)
        have hlhs : γ ^ 2 / (8 * B ^ 2) *
            ((8 * B ^ 2 / γ ^ 2) * Real.log (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ)) =
            Real.log (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ) := by
          field_simp [ne_of_gt hB, ne_of_gt hγ]
        have hrhs : γ ^ 2 / (8 * B ^ 2) * (n : ℝ) = (n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2) := by
          ring
        linarith
      have hneg : -(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2) ≤
          -Real.log (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ) := by
        have : -(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2) = -((n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2)) := by
          ring
        linarith
      calc Real.exp (-(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2))
          ≤ Real.exp (-Real.log (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ)) :=
            Real.exp_le_exp.mpr hneg
        _ = (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hratio_pos]
        _ = δ / (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ)) := by field_simp
    calc (D : ℝ) * (2 ^ (3 * D) : ℝ) *
            (2 * Real.exp (-(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2)))
        = (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ)) *
            Real.exp (-(n : ℝ) * (γ / 2) ^ 2 / (2 * B ^ 2)) := by ring
      _ ≤ (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ)) *
            (δ / (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt hcoeff_pos)
      _ = δ := mul_div_cancel₀ δ (ne_of_gt hcoeff_pos)
  exact le_trans (measure_mono hsub) (le_trans hunion_bd (ENNReal.ofReal_le_ofReal hreal_le))

/-- **Single-Scalar Hierarchical Staircase Bottom-Up 1-Step GD Recovery**:
polynomial sample complexity `O((2^D)^2 * log(D * 2^(2D) / δ))` without intermediate labels. -/
theorem hierTree_scalar_staircase_layerwise_gd_recovery {D n : ℕ} (spec : HierTreeSpec D)
    (hs : spec.IsSignTree) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hn : 8 * ((2 ^ D : ℝ) ^ 2) * Real.log (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ) / δ) ≤ (n : ℝ)) :
    sampleLaw (unifBoolCube (2 ^ D)) n
      {S : Sample (HBool D) n |
        ¬(∀ (h : Fin D) (a b : Fin (2 ^ (h.val + 1))), a ≠ b →
          let wt := oneStepGDPairWeight η S
            (fun x => spec.heightState (h.val + 1) h.isLt (embedHBool x))
            (hierStaircaseTarget spec) a b
          (∀ j : Fin (2 ^ h.val),
            ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
              {(spec.heightNodePair h.val h.isLt j).1, (spec.heightNodePair h.val h.isLt j).2.1} →
            η / 2 < (spec.heightNodePair h.val h.isLt j).2.2 * wt) ∧
          ((∀ j : Fin (2 ^ h.val),
            ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) ≠
              {(spec.heightNodePair h.val h.isLt j).1, (spec.heightNodePair h.val h.isLt j).2.1}) →
            |wt| < η / 2))} ≤
      ENNReal.ofReal δ := by
  let μ := sampleLaw (unifBoolCube (2 ^ D)) n
  let B : ℝ := (2 ^ D : ℝ)
  have hB : 0 < B := by positivity
  let badAt : ∀ (h : Fin D) (a b : Fin (2 ^ (h.val + 1))), Set (Sample (HBool D) n) :=
    fun h a b =>
      {S : Sample (HBool D) n |
        (1 / 2 : ℝ) ≤ |(∑ t : Fin n,
          hierStaircaseTarget spec (S t) *
            (spec.heightState (h.val + 1) h.isLt (embedHBool (S t)) a *
             spec.heightState (h.val + 1) h.isLt (embedHBool (S t)) b)) / (n : ℝ) -
          ∫ x, hierStaircaseTarget spec x *
            (spec.heightState (h.val + 1) h.isLt (embedHBool x) a *
             spec.heightState (h.val + 1) h.isLt (embedHBool x) b) ∂(unifBoolCube (2 ^ D))|}
  have hsub : {S : Sample (HBool D) n |
        ¬(∀ (h : Fin D) (a b : Fin (2 ^ (h.val + 1))), a ≠ b →
          let wt := oneStepGDPairWeight η S
            (fun x => spec.heightState (h.val + 1) h.isLt (embedHBool x))
            (hierStaircaseTarget spec) a b
          (∀ j : Fin (2 ^ h.val),
            ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
              {(spec.heightNodePair h.val h.isLt j).1, (spec.heightNodePair h.val h.isLt j).2.1} →
            η / 2 < (spec.heightNodePair h.val h.isLt j).2.2 * wt) ∧
          ((∀ j : Fin (2 ^ h.val),
            ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) ≠
              {(spec.heightNodePair h.val h.isLt j).1, (spec.heightNodePair h.val h.isLt j).2.1}) →
            |wt| < η / 2))} ⊆
      ⋃ (h : Fin D) (a : Fin (2 ^ (h.val + 1))) (b : Fin (2 ^ (h.val + 1))), badAt h a b := by
    intro S hS
    simp only [Set.mem_ofPred_eq, not_forall] at hS
    obtain ⟨h, a, b, hab, hfail⟩ := hS
    refine Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, ?_⟩⟩⟩
    by_contra hgood
    simp only [badAt, Set.mem_ofPred_eq, not_le, integral_unifBoolCube_eq_hypercubeMean] at hgood
    rw [hierStaircase_pair_correlation spec hs h a b hab] at hgood
    apply hfail
    refine ⟨fun j hpair => ?_, fun hnone => ?_⟩
    · have hsum_j : (∑ j' : Fin (2 ^ h.val),
          if ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
              {(spec.heightNodePair h.val h.isLt j').1, (spec.heightNodePair h.val h.isLt j').2.1}
          then (spec.heightNodePair h.val h.isLt j').2.2 else 0) =
          (spec.heightNodePair h.val h.isLt j).2.2 := by
        rw [Finset.sum_eq_single j]
        · simp [hpair]
        · intro j' _ hne
          have hdisj := (spec.heightNodePair_disjoint h.val h.isLt).2 j j' hne.symm
          have hneq : ({a, b} : Finset _) ≠
              {(spec.heightNodePair h.val h.isLt j').1, (spec.heightNodePair h.val h.isLt j').2.1} := by
            intro heq_p
            rw [hpair] at heq_p
            have hmem : (spec.heightNodePair h.val h.isLt j).1 ∈
                ({(spec.heightNodePair h.val h.isLt j').1,
                  (spec.heightNodePair h.val h.isLt j').2.1} : Finset _) := by
              rw [← heq_p]; simp
            exact Finset.disjoint_left.mp hdisj (by simp) hmem
          simp [hneq]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [hsum_j] at hgood
      dsimp only [oneStepGDPairWeight]
      rcases spec.heightNodePair_sign hs h.val h.isLt j with h1 | h1
      · rw [h1] at hgood ⊢
        have := (abs_lt.mp hgood).1
        nlinarith
      · rw [h1] at hgood ⊢
        have := (abs_lt.mp hgood).2
        nlinarith
    · have hsum0 : (∑ j' : Fin (2 ^ h.val),
          if ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
              {(spec.heightNodePair h.val h.isLt j').1, (spec.heightNodePair h.val h.isLt j').2.1}
          then (spec.heightNodePair h.val h.isLt j').2.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j' _ => by simp [hnone j']
      rw [hsum0, sub_zero] at hgood
      dsimp only [oneStepGDPairWeight]
      rw [abs_mul, abs_of_pos hη]
      nlinarith
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · have hemp : (⋃ (h : Fin 0) (a : Fin (2 ^ (h.val + 1))) (b : Fin (2 ^ (h.val + 1))),
        badAt h a b) = ∅ := Set.iUnion_of_empty _
    calc μ _ ≤ μ ∅ := hemp ▸ measure_mono hsub
      _ = 0 := measure_empty
      _ ≤ ENNReal.ofReal δ := bot_le
  have hsingle : ∀ (h : Fin D) (a b : Fin (2 ^ (h.val + 1))),
      μ (badAt h a b) ≤ ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2))) := by
    intro h a b
    refine sampleMean_abs_sub_ge_le (unifBoolCube (2 ^ D))
      (fun x => hierStaircaseTarget spec x *
        (spec.heightState (h.val + 1) h.isLt (embedHBool x) a *
         spec.heightState (h.val + 1) h.isLt (embedHBool x) b))
      hB (by norm_num) (fun x => ?_) n
    have hY := hierStaircaseTarget_mem_Icc spec hs x
    rcases spec.heightState_eq_pos_or_neg hs (h.val + 1) h.isLt x a with h1 | h1 <;>
      rcases spec.heightState_eq_pos_or_neg hs (h.val + 1) h.isLt x b with h2 | h2 <;>
      simp only [h1, h2, mul_one, mul_neg, neg_neg] <;>
      exact ⟨by linarith [hY.1, hY.2], by linarith [hY.1, hY.2]⟩
  have hunion_bd :
      μ (⋃ (h : Fin D) (a : Fin (2 ^ (h.val + 1))) (b : Fin (2 ^ (h.val + 1))), badAt h a b) ≤
        ENNReal.ofReal ((D : ℝ) * (2 ^ (2 * D) : ℝ) *
          (2 * Real.exp (-(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2)))) := by
    let p : ℝ := 2 * Real.exp (-(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2))
    have hlevel : ∀ h : Fin D,
        μ (⋃ (a : Fin (2 ^ (h.val + 1))) (b : Fin (2 ^ (h.val + 1))), badAt h a b) ≤
          ((2 ^ (2 * D) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p := by
      intro h
      calc μ (⋃ a, ⋃ b, badAt h a b)
          ≤ ∑ a : Fin (2 ^ (h.val + 1)), μ (⋃ b, badAt h a b) := measure_iUnion_fintype_le μ _
        _ ≤ ∑ a : Fin (2 ^ (h.val + 1)), ∑ b : Fin (2 ^ (h.val + 1)), μ (badAt h a b) :=
            Finset.sum_le_sum fun a _ => measure_iUnion_fintype_le μ _
        _ ≤ ∑ _a : Fin (2 ^ (h.val + 1)), ∑ _b : Fin (2 ^ (h.val + 1)), ENNReal.ofReal p :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hsingle h a b
        _ = ((2 ^ (h.val + 1) * 2 ^ (h.val + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ ((2 ^ (2 * D) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p := by
            gcongr
            calc 2 ^ (h.val + 1) * 2 ^ (h.val + 1)
                = 2 ^ ((h.val + 1) + (h.val + 1)) := (pow_add 2 _ _).symm
              _ ≤ 2 ^ (2 * D) := Nat.pow_le_pow_right (by omega) (by omega)
    calc μ (⋃ h, ⋃ a, ⋃ b, badAt h a b)
        ≤ ∑ h : Fin D, μ (⋃ a, ⋃ b, badAt h a b) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _h : Fin D, ((2 ^ (2 * D) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p :=
          Finset.sum_le_sum fun h _ => hlevel h
      _ = ((D : ℝ≥0∞) * ((2 ^ (2 * D) : ℕ) : ℝ≥0∞)) * ENNReal.ofReal p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ = ENNReal.ofReal ((D : ℝ) * (2 ^ (2 * D) : ℝ) * p) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (D : ℝ) * (2 ^ (2 * D) : ℝ)),
            ENNReal.ofReal_mul (Nat.cast_nonneg D)]
          simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          norm_cast
  have hreal_le : (D : ℝ) * (2 ^ (2 * D) : ℝ) *
      (2 * Real.exp (-(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2))) ≤ δ := by
    have hcoeff_pos : (0 : ℝ) < 2 * (D : ℝ) * (2 ^ (2 * D) : ℝ) := by positivity
    have hratio_pos : (0 : ℝ) < 2 * (D : ℝ) * (2 ^ (2 * D) : ℝ) / δ := div_pos hcoeff_pos hδ
    have hexp_le : Real.exp (-(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2)) ≤
        δ / (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ)) := by
      have harg : Real.log (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ) / δ) ≤
          (n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2) := by
        have hpos_f : (0 : ℝ) < 1 / (8 * B ^ 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hn (le_of_lt hpos_f)
        have hlhs : 1 / (8 * B ^ 2) *
            (8 * B ^ 2 * Real.log (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ) / δ)) =
            Real.log (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ) / δ) := by
          field_simp [ne_of_gt hB]
        have hrhs : 1 / (8 * B ^ 2) * (n : ℝ) = (n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2) := by ring
        linarith
      have hneg : -(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2) ≤
          -Real.log (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ) / δ) := by
        have : -(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2) = -((n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2)) := by
          ring
        linarith
      calc Real.exp (-(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2))
          ≤ Real.exp (-Real.log (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ) / δ)) :=
            Real.exp_le_exp.mpr hneg
        _ = (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hratio_pos]
        _ = δ / (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ)) := by field_simp
    calc (D : ℝ) * (2 ^ (2 * D) : ℝ) *
            (2 * Real.exp (-(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2)))
        = (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ)) *
            Real.exp (-(n : ℝ) * (1 / 2) ^ 2 / (2 * B ^ 2)) := by ring
      _ ≤ (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ)) *
            (δ / (2 * (D : ℝ) * (2 ^ (2 * D) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt hcoeff_pos)
      _ = δ := mul_div_cancel₀ δ (ne_of_gt hcoeff_pos)
  exact le_trans (measure_mono hsub) (le_trans hunion_bd (ENNReal.ofReal_le_ofReal hreal_le))

/-- **Multi-Scale Sample Complexity `O(D * 2^D * log(2^D / δ))`**: -/
theorem hierTree_multiscale_gd_poly_sample_complexity {D n : ℕ} (hD : 1 ≤ D)
    (spec : HierTreeSpec D) (hs : spec.IsSignTree) {η δ : ℝ} (hη : 0 < η)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : 40 * (D : ℝ) * (2 ^ D : ℝ) * Real.log ((2 ^ D : ℝ) / δ) ≤ (n : ℝ)) :
    sampleLaw (unifBoolCube (2 ^ D)) n
      {S : Sample (HBool D) n |
        ¬(∀ (h : Fin D) (j : Fin (2 ^ h.val)) (a b : Fin (2 ^ (h.val + 1))), a ≠ b →
          let wt := oneStepGDPairWeight η S
            (fun x => spec.heightState (h.val + 1) h.isLt (embedHBool x))
            (fun x => spec.heightState h.val (Nat.le_of_lt h.isLt) (embedHBool x) j) a b
          if ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
              {(spec.heightNodePair h.val h.isLt j).1, (spec.heightNodePair h.val h.isLt j).2.1}
          then η * (1 / 2) < (spec.heightNodePair h.val h.isLt j).2.2 * wt
          else |wt| < η * (1 / 2))} ≤
      ENNReal.ofReal δ := by
  have hlog_bd : (8 * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) *
      Real.log (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ) ≤
      40 * (D : ℝ) * (2 ^ D : ℝ) * Real.log ((2 ^ D : ℝ) / δ) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
    have h2D_ge2 : (2 : ℝ) ≤ (2 ^ D : ℝ) := by
      have : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) hD
      exact_mod_cast this
    have hD_le_2D : (D : ℝ) ≤ (2 ^ D : ℝ) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hratio_ge1 : (1 : ℝ) ≤ (2 ^ D : ℝ) / δ := by rw [one_le_div hδ0]; linarith
    have hlog_nn : 0 ≤ Real.log ((2 ^ D : ℝ) / δ) := Real.log_nonneg hratio_ge1
    have hprod_le : 2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ ≤ ((2 ^ D : ℝ) / δ) ^ 5 := by
      have h1 : (2 : ℝ) * (D : ℝ) * (2 ^ (3 * D) : ℝ) ≤ (2 ^ D : ℝ) ^ 5 := by
        have h3 : (2 ^ (3 * D) : ℝ) = (2 ^ D : ℝ) ^ 3 := by rw [mul_comm, pow_mul]
        rw [h3]
        have h2p : (2 : ℝ) * (D : ℝ) ≤ (2 ^ D : ℝ) * (2 ^ D : ℝ) :=
          mul_le_mul h2D_ge2 hD_le_2D (by positivity) (by positivity)
        have h3p : (0 : ℝ) ≤ (2 ^ D : ℝ) ^ 3 := by positivity
        calc 2 * (D : ℝ) * (2 ^ D : ℝ) ^ 3
            ≤ ((2 ^ D : ℝ) * (2 ^ D : ℝ)) * (2 ^ D : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right h2p h3p
          _ = (2 ^ D : ℝ) ^ 5 := by ring
      have hδ_pow : δ ^ 5 ≤ δ := by
        have h4 : δ ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
        calc δ ^ 5 = δ * δ ^ 4 := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left h4 (le_of_lt hδ0)
          _ = δ := mul_one δ
      rw [div_pow]
      calc 2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ
          ≤ (2 ^ D : ℝ) ^ 5 / δ := div_le_div_of_nonneg_right h1 (le_of_lt hδ0)
        _ ≤ (2 ^ D : ℝ) ^ 5 / δ ^ 5 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hδ_pow
    have hlog_le : Real.log (2 * (D : ℝ) * (2 ^ (3 * D) : ℝ) / δ) ≤
        5 * Real.log ((2 ^ D : ℝ) / δ) := by
      have h1 := Real.log_le_log (by positivity) hprod_le
      rw [Real.log_pow] at h1
      simpa using h1
    have h40 : 8 * (5 * Real.log ((2 ^ D : ℝ) / δ)) ≤
        40 * (D : ℝ) * (2 ^ D : ℝ) * Real.log ((2 ^ D : ℝ) / δ) := by
      have hD2D : (1 : ℝ) ≤ (D : ℝ) * (2 ^ D : ℝ) := by nlinarith
      nlinarith
    have h8 : (8 * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) = 8 := by norm_num
    rw [h8]; linarith
  refine hierTree_multiscale_layerwise_gd_recovery spec
    (fun h hh j x => spec.heightState h (Nat.le_of_lt hh) (embedHBool x) j)
    zero_lt_one zero_lt_one hη hδ0 hs
    (fun h hh j x => by
      rcases spec.heightState_eq_pos_or_neg hs h (Nat.le_of_lt hh) x j with h1 | h1 <;>
        simp [h1])
    (fun h hh j a b hab => by
      have hc := hierTree_node_pair_correlation spec hs h hh j a b hab
      simpa [one_mul] using hc)
    (le_trans hlog_bd hn)

end LayerwiseFeatureLearning

/-! ## Part 3: Concrete Non-Vacuous Witnesses & `Problems.TheoremFamily` Dominance Lattice -/

section ConcreteWitnesses

/-- **Concrete Witness 1A — Telgarsky Separation at `D = 6`, `m = 10`**: -/
theorem witness_telgarsky_depth6_width10 (net : ShallowReLUNet 10) :
    Arch.numParams (sawtoothABI 6) = 70 ∧
    (Continuous ((sawtoothArch 6).apply (sawtoothPack 6)) ∧
      IsPiecewiseAffine ((sawtoothArch 6).apply (sawtoothPack 6))) ∧
    (∫ x in Set.Icc (0 : ℝ) 1,
      |evalArch1D (sawtoothArch 6) (sawtoothPack 6) x - sawtooth 6 x| = 0) ∧
    (21 ≤ dyadicMisclassCount 6 net.eval ∧
      (1 / 4 : ℝ) ≤ dyadicMisclassRate 6 net.eval ∧
      (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |net.eval x - sawtooth 6 x|) := by
  have hsep := telgarsky_exponential_depth_separation_shallow (D := 6) (m := 10) (by omega)
    (by norm_num) net
  have hparams : Arch.numParams (sawtoothABI 6) = 70 := by rw [sawtoothArch_numParams]
  refine ⟨hparams, sawtoothArch_continuous_and_piecewiseAffine 6 (sawtoothPack 6), hsep.2.1,
    ⟨by simpa using hsep.2.2.1, hsep.2.2.2.1, hsep.2.2.2.2⟩⟩

/-- **Concrete Witness 1B — Grammar MLP Lower Bound & Weight-Shared Realization at `D = 6, m = 10`**: -/
theorem witness_telgarsky_depth6_grammar_mlp10
    (p : TensorPack ℝ (NN.GraphSpec.Models.mlpParams 1 10 1)) :
    (∀ x : ℝ, evalArch1D (sawtoothSharedArch 6) mirrorMlpPack x = sawtooth 6 x) ∧
    Arch.numParams (NN.GraphSpec.Models.mlpParams 1 3 1) = 10 ∧
    (1 / 4 : ℝ) ≤ dyadicMisclassRate 6 (evalArch1D (Zoo.mlp 1 10 1) p) ∧
    (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |evalArch1D (Zoo.mlp 1 10 1) p x - sawtooth 6 x| := by
  have hmlp := telgarsky_grammar_mlp_lower_bound (D := 6) (m := 10) (by omega) (by norm_num) p
  exact ⟨fun x => (sawtoothSharedArch_eval_exact 6 x).1, (sawtoothSharedArch_eval_exact 6 0).2,
    hmlp.1, hmlp.2⟩

/-- **Concrete Witness 2 — Multi-Layer Telgarsky Separation at `D = 6`, 2 Hidden Layers, Width `3`**: -/
theorem witness_telgarsky_depth6_threeLayer_width3 (net : DeepReLUNet1D 1 3) :
    16 ≤ dyadicMisclassCount 6 net.eval ∧
    (1 / 4 : ℝ) ≤ dyadicMisclassRate 6 net.eval ∧
    (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |net.eval x - sawtooth 6 x| := by
  have hsep := telgarsky_exponential_depth_separation_deep (D := 6) (L := 1) (m := 3) (by omega)
    (by norm_num) net
  exact ⟨by simpa using hsep.1, hsep.2.1, hsep.2.2⟩

/-- Concrete nontrivial depth-`3` (`N = 8`) binary hierarchical tree. -/
def witnessTree3 : HierTreeSpec 3 :=
  HierTreeSpec.branch
    (Equiv.swap (0 : Fin 8) (3 : Fin 8))
    (fun j : Fin 4 => if j.val % 2 = 0 then (1 : ℝ) else -1)
    (HierTreeSpec.branch
      (Equiv.swap (1 : Fin 4) (2 : Fin 4))
      (fun j : Fin 2 => if j.val = 0 then (-1 : ℝ) else 1)
      (HierTreeSpec.branch
        (Equiv.refl (Fin 2))
        (fun _ : Fin 1 => (1 : ℝ))
        (HierTreeSpec.root (-1))))

theorem witnessTree3_isSignTree : witnessTree3.IsSignTree := by
  refine ⟨fun j => by fin_cases j <;> simp,
    ⟨fun j => by fin_cases j <;> simp,
      ⟨fun _ => Or.inl rfl, Or.inr rfl⟩⟩⟩

private lemma log_le_nat_of_le_two_pow {x : ℝ} {k : ℕ} (hx : 0 < x) (hle : x ≤ (2 ^ k : ℝ)) :
    Real.log x ≤ (k : ℝ) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : (2 ^ k : ℝ) ≤ Real.exp (k : ℝ) := by
    calc (2 ^ k : ℝ) ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2e k
      _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
      _ = Real.exp (k : ℝ) := by rw [mul_one]
  calc Real.log x ≤ Real.log (Real.exp (k : ℝ)) := Real.log_le_log hx (le_trans hle hpow)
    _ = (k : ℝ) := Real.log_exp (k : ℝ)

/-- **Concrete Witness 3 — Nonlinear Hierarchical Tree Separation at `D = 3`, `N = 8`**: -/
theorem witness_hierTree_depth3_dim8_separation {f : HBool 3 → ℝ} (hf : IsDegreeLtFullPoly 3 f)
    (b : ℝ) (wt : Fin 8 → ℝ) :
    witnessTree3.paramCount = 8 ∧
    Fintype.card (HBool 3) = 256 ∧
    Module.finrank ℝ (HBool 3 → ℝ) = 256 ∧
    (∀ x : HBool 3, witnessTree3.evalReLU (embedHBool x) = witnessTree3.eval (embedHBool x)) ∧
    (1 : ℝ) ≤ hypercubeMean (fun x => (f x - witnessTree3.eval (embedHBool x)) ^ 2) ∧
    (1 : ℝ) ≤ hypercubeMean (fun x =>
      ((b + ∑ i : Fin 8, wt i * pm1 (x i)) - witnessTree3.eval (embedHBool x)) ^ 2) := by
  have hup := hierTree_compositional_upper_bound witnessTree3 witnessTree3_isSignTree
  have hflat := hierTree_vs_flatLookup_doubly_exponential 3 witnessTree3
  have hpoly := hierTree_low_degree_orthogonality_and_mse witnessTree3 witnessTree3_isSignTree hf
  have hlin := hierTree_linear_mse_ge_one (D := 3) (by omega) witnessTree3 witnessTree3_isSignTree b wt
  refine ⟨by exact hflat.2.2.1, by exact hflat.1, by exact hflat.2.1, hup.2.2, hpoly.2.2, hlin⟩

/-- **Concrete Witness 4 — Finite-Sample Layerwise 1-Step GD Recovery at `D = 3`, `N = 8`, `δ = 1/100`**: -/
theorem witness_hierTree_depth3_dim8_gd_recovery :
    sampleLaw (unifBoolCube (2 ^ 3)) 152
      {S : Sample (HBool 3) 152 |
        ¬(∀ (h : Fin 3) (j : Fin (2 ^ h.val)) (a b : Fin (2 ^ (h.val + 1))), a ≠ b →
          let wt := oneStepGDPairWeight 1 S
            (fun x => witnessTree3.heightState (h.val + 1) h.isLt (embedHBool x))
            (fun x => witnessTree3.heightState h.val (Nat.le_of_lt h.isLt) (embedHBool x) j) a b
          if ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
              {(witnessTree3.heightNodePair h.val h.isLt j).1,
               (witnessTree3.heightNodePair h.val h.isLt j).2.1}
          then (1 : ℝ) * (1 / 2) < (witnessTree3.heightNodePair h.val h.isLt j).2.2 * wt
          else |wt| < (1 : ℝ) * (1 / 2))} ≤ ENNReal.ofReal (1 / 100) ∧
    sampleLaw (unifBoolCube (2 ^ 3)) 8192
      {S : Sample (HBool 3) 8192 |
        ¬(∀ (h : Fin 3) (a b : Fin (2 ^ (h.val + 1))), a ≠ b →
          let wt := oneStepGDPairWeight 1 S
            (fun x => witnessTree3.heightState (h.val + 1) h.isLt (embedHBool x))
            (hierStaircaseTarget witnessTree3) a b
          (∀ j : Fin (2 ^ h.val),
            ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) =
              {(witnessTree3.heightNodePair h.val h.isLt j).1,
               (witnessTree3.heightNodePair h.val h.isLt j).2.1} →
            (1 : ℝ) / 2 < (witnessTree3.heightNodePair h.val h.isLt j).2.2 * wt) ∧
          ((∀ j : Fin (2 ^ h.val),
            ({a, b} : Finset (Fin (2 ^ (h.val + 1)))) ≠
              {(witnessTree3.heightNodePair h.val h.isLt j).1,
               (witnessTree3.heightNodePair h.val h.isLt j).2.1}) →
            |wt| < (1 : ℝ) / 2))} ≤ ENNReal.ofReal (1 / 100) := by
  refine ⟨?_, ?_⟩
  · have hlog1 : Real.log (2 * (3 : ℝ) * (2 ^ (3 * 3) : ℝ) / (1 / 100 : ℝ)) ≤ 19 :=
      log_le_nat_of_le_two_pow (k := 19) (by positivity) (by norm_num)
    have hn1 : (8 * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) *
        Real.log (2 * (3 : ℝ) * (2 ^ (3 * 3) : ℝ) / (1 / 100 : ℝ)) ≤ (152 : ℝ) := by linarith
    exact hierTree_multiscale_layerwise_gd_recovery witnessTree3
      (fun h hh j x => witnessTree3.heightState h (Nat.le_of_lt hh) (embedHBool x) j)
      zero_lt_one zero_lt_one zero_lt_one (by norm_num) witnessTree3_isSignTree
      (fun h hh j x => by
        rcases witnessTree3.heightState_eq_pos_or_neg witnessTree3_isSignTree h (Nat.le_of_lt hh)
          x j with h1 | h1 <;> simp [h1])
      (fun h hh j a b hab => by
        have hc := hierTree_node_pair_correlation witnessTree3 witnessTree3_isSignTree h hh j a b hab
        simpa [one_mul] using hc)
      hn1
  · have hlog2 : Real.log (2 * (3 : ℝ) * (2 ^ (2 * 3) : ℝ) / (1 / 100 : ℝ)) ≤ 16 :=
      log_le_nat_of_le_two_pow (k := 16) (by positivity) (by norm_num)
    have hn2 : 8 * ((2 ^ 3 : ℝ) ^ 2) *
        Real.log (2 * (3 : ℝ) * (2 ^ (2 * 3) : ℝ) / (1 / 100 : ℝ)) ≤ (8192 : ℝ) := by linarith
    exact hierTree_scalar_staircase_layerwise_gd_recovery witnessTree3 witnessTree3_isSignTree
      zero_lt_one (by norm_num) hn2

end ConcreteWitnesses

/-! ## Canonical `Problems.TheoremFamily` Exports & Dominance Lattice -/

section TheoremFamilies

/-- Canonical `TheoremFamily`: general `IsReLUArch W` (`reluStageCount ≤ L`) Telgarsky exponential
depth separation on `Objects.Setup`. -/
def telgarskyReLUArchSeparationFamily {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (Tensor ℝ [1])] [MeasurableSpace U] [MeasurableSpace D_data]
    {D W L : ℕ} (hD : 2 ≤ D) (hW : 1 ≤ W) (hbudget : (2 * W) ^ L ≤ 2 ^ (D - 2)) :
    TheoremFamily (Setup (Tensor ℝ [1]) ℝ (Tensor ℝ [1]) Θ U T D_data) where
  region := {s | ∃ (ps : List Shape) (t : Arch ps [[1]] [[1]]),
      ArchitectureIs t s.model ∧ IsReLUArch W t ∧ reluStageCount t ≤ L}
  conclusion := fun s =>
    ∀ θ : Θ,
      2 ^ (D - 1) - (2 * W) ^ L ≤
        dyadicMisclassCount D (fun r => Tensor.getScalar (s.model θ (Torch.vector fun _ => r)) 0) ∧
      (1 / 4 : ℝ) ≤
        dyadicMisclassRate D (fun r => Tensor.getScalar (s.model θ (Torch.vector fun _ => r)) 0)
  family := .approximation
  signature := {
    observable := .resourceTradeoff
    operator := .pairedSeparation
    quantifier := .deterministic
    modality := .separation
  }
  proved := fun _ ⟨_, t, ⟨decode, hd⟩, hrelu, hL⟩ θ => by
    have heq : (fun r => Tensor.getScalar (t.apply (decode θ) (Torch.vector fun _ => r)) 0) =
        evalArch1D t (decode θ) := rfl
    rw [hd θ, heq]
    have h := telgarsky_reluArch_lower_bound hD hW t hrelu hL hbudget (decode θ)
    exact ⟨h.1, h.2.1⟩

/-- Specialized `TheoremFamily`: `DeepMLP .relu 1 hs 1` Telgarsky separation. -/
def telgarskyDeepMlpSeparationFamily {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (Tensor ℝ [1])] [MeasurableSpace U] [MeasurableSpace D_data]
    {D W : ℕ} (hD : 2 ≤ D) (hW : 1 ≤ W) (hs : List ℕ) (hhs : ∀ h ∈ hs, h ≤ W)
    (hbudget : (2 * W) ^ hs.length ≤ 2 ^ (D - 2)) :
    TheoremFamily (Setup (Tensor ℝ [1]) ℝ (Tensor ℝ [1]) Θ U T D_data) where
  region := {s | DeepMLP .relu 1 hs 1 s.model}
  conclusion := fun s =>
    ∀ θ : Θ,
      2 ^ (D - 1) - (2 * W) ^ hs.length ≤
        dyadicMisclassCount D (fun r => Tensor.getScalar (s.model θ (Torch.vector fun _ => r)) 0) ∧
      (1 / 4 : ℝ) ≤
        dyadicMisclassRate D (fun r => Tensor.getScalar (s.model θ (Torch.vector fun _ => r)) 0)
  family := .approximation
  signature := {
    observable := .resourceTradeoff
    operator := .pairedSeparation
    quantifier := .deterministic
    modality := .separation
  }
  proved := fun _ hdeep θ => by
    obtain ⟨decode, hd⟩ := hdeep.architectureIs
    rw [hd θ]
    exact telgarsky_deepMlp_lower_bound hD hW hs hhs hbudget (decode θ)

/-- Specialized `TheoremFamily`: `GrammarMLP 1 m 1` Telgarsky separation. -/
def telgarskyGrammarMlpSeparationFamily {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (Tensor ℝ [1])] [MeasurableSpace U] [MeasurableSpace D_data]
    {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) (hbudget : (2 * m) ^ 1 ≤ 2 ^ (D - 2)) :
    TheoremFamily (Setup (Tensor ℝ [1]) ℝ (Tensor ℝ [1]) Θ U T D_data) where
  region := {s | GrammarMLP 1 m 1 s.model}
  conclusion := fun s =>
    ∀ θ : Θ,
      2 ^ (D - 1) - (2 * m) ^ 1 ≤
        dyadicMisclassCount D (fun r => Tensor.getScalar (s.model θ (Torch.vector fun _ => r)) 0) ∧
      (1 / 4 : ℝ) ≤
        dyadicMisclassRate D (fun r => Tensor.getScalar (s.model θ (Torch.vector fun _ => r)) 0)
  family := .approximation
  signature := {
    observable := .resourceTradeoff
    operator := .pairedSeparation
    quantifier := .deterministic
    modality := .separation
  }
  proved := fun _ hmlp θ => by
    obtain ⟨decode, hd⟩ := hmlp.deepMLP.architectureIs
    rw [hd θ]
    exact telgarsky_deepMlp_lower_bound hD hm [m] (fun h hh => by
      simp only [List.mem_singleton] at hh; exact le_of_eq hh) hbudget (decode θ)

/-- Kernel-checked dominance edge: general `IsReLUArch` Telgarsky separation dominates
`DeepMLP .relu 1 hs 1`. -/
theorem telgarskyReLUArch_dominates_deepMlp {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (Tensor ℝ [1])] [MeasurableSpace U] [MeasurableSpace D_data]
    {D W : ℕ} (hD : 2 ≤ D) (hW : 1 ≤ W) (hs : List ℕ) (hhs : ∀ h ∈ hs, h ≤ W)
    (hbudget : (2 * W) ^ hs.length ≤ 2 ^ (D - 2)) :
    Dominates
      (telgarskyReLUArchSeparationFamily (Θ := Θ) (U := U) (T := T) (D_data := D_data)
        hD hW hbudget).toClaimSpec
      (telgarskyDeepMlpSeparationFamily hD hW hs hhs hbudget).toClaimSpec := by
  refine ⟨fun s hdeep => ?_, fun _ _ h => h⟩
  have hstruct := deepMlp_relu_isReLUArch 1 hs 1 hhs
  exact ⟨Zoo.deepMlpParams 1 hs 1, Zoo.deepMlp .relu 1 hs 1, hdeep.architectureIs,
    hstruct.1, le_of_eq hstruct.2⟩

/-- Kernel-checked dominance edge: `DeepMLP .relu 1 [m] 1` Telgarsky separation dominates
`GrammarMLP 1 m 1`. -/
theorem telgarskyDeepMlp_dominates_grammarMlp {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (Tensor ℝ [1])] [MeasurableSpace U] [MeasurableSpace D_data]
    {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) (hbudget : (2 * m) ^ 1 ≤ 2 ^ (D - 2)) :
    Dominates
      (telgarskyDeepMlpSeparationFamily (Θ := Θ) (U := U) (T := T) (D_data := D_data)
        hD hm [m] (fun h hh => by simp only [List.mem_singleton] at hh; exact le_of_eq hh)
        hbudget).toClaimSpec
      (telgarskyGrammarMlpSeparationFamily hD hm hbudget).toClaimSpec :=
  ⟨fun _ hmlp => hmlp.deepMLP, fun _ _ h => h⟩

/-- Canonical `TheoremFamily`: flat/shallow degree-`< 2^D` polynomial barrier (`MSE ≥ 1`) on
`HierTreeSpec D`. -/
def hierTreeLowDegreeBarrierFamily {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (HBool D)] [MeasurableSpace U] [MeasurableSpace D_data]
    (spec : HierTreeSpec D) (hs : spec.IsSignTree) :
    TheoremFamily (Setup (HBool D) ℝ ℝ Θ U T D_data) where
  region := {s | ∀ θ : Θ, IsDegreeLtFullPoly D (s.model θ)}
  conclusion := fun s =>
    ∀ θ : Θ, (1 : ℝ) ≤ hypercubeMean (fun x => (s.model θ x - spec.eval (embedHBool x)) ^ 2)
  family := .approximation
  signature := {
    observable := .approximation
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun _ hdeg θ =>
    (hierTree_low_degree_orthogonality_and_mse spec hs (hdeg θ)).2.2

/-- Specialized `TheoremFamily`: arbitrary additive models suffer `MSE ≥ 1` on `HierTreeSpec D`. -/
def hierTreeAdditiveBarrierFamily {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (HBool D)] [MeasurableSpace U] [MeasurableSpace D_data]
    (hD : 1 ≤ D) (spec : HierTreeSpec D) (hs : spec.IsSignTree) :
    TheoremFamily (Setup (HBool D) ℝ ℝ Θ U T D_data) where
  region := {s | ∀ θ : Θ, ∃ φ : Fin (2 ^ D) → ℝ → ℝ,
      s.model θ = fun x => ∑ i : Fin (2 ^ D), φ i (pm1 (x i))}
  conclusion := fun s =>
    ∀ θ : Θ, (1 : ℝ) ≤ hypercubeMean (fun x => (s.model θ x - spec.eval (embedHBool x)) ^ 2)
  family := .approximation
  signature := {
    observable := .approximation
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun _ hadd θ => by
    obtain ⟨φ, hφ⟩ := hadd θ
    rw [hφ]
    exact hierTree_additive_mse_ge_one hD spec hs φ

/-- Specialized `TheoremFamily`: affine / linear models suffer `MSE ≥ 1` on `HierTreeSpec D`. -/
def hierTreeLinearBarrierFamily {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (HBool D)] [MeasurableSpace U] [MeasurableSpace D_data]
    (hD : 1 ≤ D) (spec : HierTreeSpec D) (hs : spec.IsSignTree) :
    TheoremFamily (Setup (HBool D) ℝ ℝ Θ U T D_data) where
  region := {s | ∀ θ : Θ, ∃ (b : ℝ) (wt : Fin (2 ^ D) → ℝ),
      s.model θ = fun x => b + ∑ i : Fin (2 ^ D), wt i * pm1 (x i)}
  conclusion := fun s =>
    ∀ θ : Θ, (1 : ℝ) ≤ hypercubeMean (fun x => (s.model θ x - spec.eval (embedHBool x)) ^ 2)
  family := .approximation
  signature := {
    observable := .approximation
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun _ hlin θ => by
    obtain ⟨b, wt, hbw⟩ := hlin θ
    rw [hbw]
    exact hierTree_linear_mse_ge_one hD spec hs b wt

/-- Kernel-checked dominance edge: degree-`< 2^D` barrier dominates the additive barrier. -/
theorem hierTreeLowDegree_dominates_additive {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (HBool D)] [MeasurableSpace U] [MeasurableSpace D_data]
    (hD : 1 ≤ D) (spec : HierTreeSpec D) (hs : spec.IsSignTree) :
    Dominates
      (hierTreeLowDegreeBarrierFamily (Θ := Θ) (U := U) (T := T) (D_data := D_data)
        spec hs).toClaimSpec
      (hierTreeAdditiveBarrierFamily hD spec hs).toClaimSpec := by
  refine ⟨fun s hadd θ => ?_, fun _ _ h => h⟩
  obtain ⟨φ, hφ⟩ := hadd θ
  rw [hφ]
  exact additiveModel_isDegreeLtFullPoly hD φ

/-- Kernel-checked dominance edge: additive barrier dominates the linear barrier (`D ≥ 1`). -/
theorem hierTreeAdditive_dominates_linear {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (HBool D)] [MeasurableSpace U] [MeasurableSpace D_data]
    (hD : 1 ≤ D) (spec : HierTreeSpec D) (hs : spec.IsSignTree) :
    Dominates
      (hierTreeAdditiveBarrierFamily (Θ := Θ) (U := U) (T := T) (D_data := D_data)
        hD spec hs).toClaimSpec
      (hierTreeLinearBarrierFamily hD spec hs).toClaimSpec := by
  refine ⟨fun s hlin θ => ?_, fun _ _ h => h⟩
  obtain ⟨b, wt, hbw⟩ := hlin θ
  refine ⟨fun i z => (if i.val = 0 then b else 0) + wt i * z, ?_⟩
  rw [hbw]
  funext x
  rw [Finset.sum_add_distrib]
  congr 1
  have h0 : (⟨0, pow_pos (by omega : 0 < 2) D⟩ : Fin (2 ^ D)) ∈ (Finset.univ : Finset (Fin (2 ^ D))) :=
    Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, pow_pos (by omega : 0 < 2) D⟩]
  · simp
  · intro i _ hi
    have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
    simp [hne]
  · intro hm; exact absurd h0 hm

end TheoremFamilies

end OpenTheory.Theorems.Approximation
