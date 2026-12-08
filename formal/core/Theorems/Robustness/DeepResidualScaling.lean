import Assumptions.Learner.Architecture
import Foundations.LinearAlgebra.ProjectionAlignment
import Objects.Architecture.Feedforward
import Objects.Architecture.Syntax
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Theorems.Robustness.MLPLipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deep Residual Scaling, Lipschitz Stability, and Depth-Independent Signal Propagation

This module grounds deep residual Lipschitz stability and representation-norm preservation onto
the Stage 2/3 canonical vocabulary:

1. **Normed-Space Residual Rollouts (`Assumptions.Learner.Architecture.DepthScaledResidual`)**:
   Single-step and multi-step upper/lower norm bounds (`residualRollout_norm_window`,
   `residualRollout_norm_ge_pow`) showing that `1/L`-depth-scaled residual networks preserve
   representation norms in `[(1 - c₀/L)^L ‖x‖, exp(c₀) ‖x‖]` uniformly across depths `L`.
2. **Closed Architecture Grammar (`Objects.Architecture.Arch.{residual,stack,iterate}`)**:
   Exact semantic bridges proving that both untied `Arch.stack (Arch.residual f) L` and
   weight-shared `Arch.iterate (Arch.residual f) L` evaluate as `residualRollout`, inheriting
   depth-independent `exp(c₀)` global Lipschitz stability (`archStackResidual_lipschitz_exp`,
   `archIterateResidual_lipschitz_exp`) and `1/√L` per-step Lipschitz control.
3. **Concrete Matrix–Activation Residual Branches (`Foundations.LinearAlgebra.frobeniusSq`)**:
   Explicit `l2Norm` and `EuclideanSpace ℝ (Fin d)` Lipschitz bounds `L_σ * √(frobeniusSq W)`,
   `1/√L` scaling (`scaledResidualStep_sqrt_depth_scaling`), Euler inequality
   `one_add_div_pow_le_exp`, depth-independent `exp(c)` global stability, and signal-propagation
   norm window without any bespoke legacy architecture structs.
4. **Canonical `Problems.TheoremFamily` Exports & Dominance Edges**:
   Exports general rollout, stacked grammar residual, and weight-shared iterated grammar residual
   families with kernel-checked `Dominates` edges.
-/

noncomputable section

open scoped BigOperators NNReal
open Spec TorchLean
open OpenTheory.Objects OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.Learner.Architecture
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Problems

namespace OpenTheory.Theorems.Robustness

/-! ## Section 1: `l2Norm` Algebraic and Triangle Inequalities -/

section L2NormAlgebra

variable {d : ℕ}

/-- `l2Norm` scales by `|a|` under scalar multiplication. -/
lemma l2Norm_smul (a : ℝ) (u : Fin d → ℝ) :
    l2Norm (fun i => a * u i) = |a| * l2Norm u := by
  unfold l2Norm
  have hsum : (∑ i : Fin d, (a * u i) ^ 2) = a ^ 2 * ∑ i : Fin d, u i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- `l2Norm` is invariant under negation. -/
lemma l2Norm_neg (u : Fin d → ℝ) :
    l2Norm (fun i => -u i) = l2Norm u := by
  simpa using l2Norm_smul (-1) u

/-- Symmetry of `l2Norm` distance. -/
lemma l2Norm_sub_comm (u v : Fin d → ℝ) :
    l2Norm (fun i => u i - v i) = l2Norm (fun i => v i - u i) := by
  unfold l2Norm
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Cauchy–Schwarz inequality for `dotProduct` and `l2Norm`:
`∑ i, u i * v i ≤ l2Norm u * l2Norm v`. -/
lemma dotProduct_le_l2Norm_mul_l2Norm (u v : Fin d → ℝ) :
    dotProduct u v ≤ l2Norm u * l2Norm v := by
  by_cases hpos : 0 ≤ dotProduct u v
  · have hcs : dotProduct u v ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by
      rw [mul_pow, l2Norm_sq, l2Norm_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    exact (sq_le_sq₀ hpos (mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v))).mp hcs
  · exact le_trans (le_of_not_ge hpos) (mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v))

/-- Triangle inequality for `l2Norm` on `Fin d → ℝ`. -/
theorem l2Norm_add_le (u v : Fin d → ℝ) :
    l2Norm (fun i => u i + v i) ≤ l2Norm u + l2Norm v := by
  have hcs := dotProduct_le_l2Norm_mul_l2Norm u v
  have hsq : l2Norm (fun i => u i + v i) ^ 2 ≤ (l2Norm u + l2Norm v) ^ 2 := by
    rw [l2Norm_sq]
    have hexp : (∑ i : Fin d, (u i + v i) ^ 2) =
        (∑ i : Fin d, u i ^ 2) + 2 * dotProduct u v + (∑ i : Fin d, v i ^ 2) := by
      unfold dotProduct
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, ← l2Norm_sq u, ← l2Norm_sq v]
    linarith
  exact (sq_le_sq₀ (l2Norm_nonneg _) (add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v))).mp hsq

/-- Triangle inequality for differences in `l2Norm`. -/
theorem l2Norm_sub_le (u v w : Fin d → ℝ) :
    l2Norm (fun i => u i - w i) ≤
      l2Norm (fun i => u i - v i) + l2Norm (fun i => v i - w i) := by
  have heq : (fun i => u i - w i) = (fun i => (u i - v i) + (v i - w i)) := by
    ext i; ring
  rw [heq]
  exact l2Norm_add_le (fun i => u i - v i) (fun i => v i - w i)

/-- Reverse triangle inequality for `l2Norm`: `l2Norm u - l2Norm v ≤ l2Norm (u + v)`. -/
theorem l2Norm_add_ge (u v : Fin d → ℝ) :
    l2Norm u - l2Norm v ≤ l2Norm (fun i => u i + v i) := by
  have h : l2Norm u ≤ l2Norm (fun i => u i + v i) + l2Norm (fun i => -v i) := by
    have heq : u = (fun i => (u i + v i) + (-v i)) := by ext i; ring
    conv_lhs => rw [heq]
    exact l2Norm_add_le (fun i => u i + v i) (fun i => -v i)
  rw [l2Norm_neg] at h
  linarith

end L2NormAlgebra

/-! ## Section 2: Normed-Space Residual Rollout & Representation-Norm Window -/

section NormedRollout

/-- Fundamental Euler-to-exponential inequality: for `0 < L` and `0 ≤ c`,
`(1 + c / L)^L ≤ exp(c)`. -/
theorem one_add_div_pow_le_exp {L : ℕ} (hL : 0 < L) {c : ℝ} (hc : 0 ≤ c) :
    (1 + c / (L : ℝ)) ^ L ≤ Real.exp c := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hbase_nonneg : 0 ≤ 1 + c / (L : ℝ) := by positivity
  have h1 : 1 + c / (L : ℝ) ≤ Real.exp (c / (L : ℝ)) := by
    linarith [Real.add_one_le_exp (c / (L : ℝ))]
  calc
    (1 + c / (L : ℝ)) ^ L ≤ (Real.exp (c / (L : ℝ))) ^ L :=
      pow_le_pow_left₀ hbase_nonneg h1 L
    _ = Real.exp ((L : ℝ) * (c / (L : ℝ))) := by
      rw [← Real.exp_nat_mul]
    _ = Real.exp c := by
      congr 1
      field_simp [ne_of_gt hL_pos]

/-- If every residual branch vanishes at `0`, then `residualRollout` fixes `0`. -/
theorem residualRollout_zero {E : Type*} [AddCommMonoid E] :
    ∀ {L : ℕ} (branch : Fin L → E → E),
      (∀ t : Fin L, branch t 0 = 0) →
      residualRollout branch (0 : E) = 0
  | 0, _, _ => rfl
  | k + 1, branch, h0 => by
    simp only [residualRollout, Fin.foldl_succ, h0 0, add_zero]
    exact residualRollout_zero (fun i : Fin k => branch i.succ) (fun i => h0 i.succ)

/-- Single-step anti-collapse lower bound on any `SeminormedAddCommGroup E`:
if `branch` is `K`-Lipschitz and fixes `0`, then `(1 - K) * ‖h‖ ≤ ‖h + branch h‖`. -/
theorem residual_step_norm_ge {E : Type*} [SeminormedAddCommGroup E] {K : ℝ≥0}
    {branch : E → E} (hlip : LipschitzWith K branch) (h0 : branch 0 = 0) (h : E) :
    (1 - (K : ℝ)) * ‖h‖ ≤ ‖h + branch h‖ := by
  have hbr : ‖branch h‖ ≤ (K : ℝ) * ‖h‖ := by
    have hd := hlip.dist_le_mul h 0
    rw [h0, dist_zero_right, dist_zero_right] at hd
    exact hd
  have hrev : ‖h‖ - ‖branch h‖ ≤ ‖h + branch h‖ := by
    have htri : ‖h‖ ≤ ‖h + branch h‖ + ‖-branch h‖ := by
      simpa [add_assoc] using norm_add_le (h + branch h) (-branch h)
    rw [norm_neg] at htri
    linarith
  linarith

/-- Multi-step anti-collapse lower bound for `residualRollout` when each branch is `K`-Lipschitz
with `K ≤ 1` and vanishes at `0`: `(1 - K)^L * ‖x‖ ≤ ‖residualRollout branch x‖`. -/
theorem residualRollout_norm_ge_pow {E : Type*} [SeminormedAddCommGroup E] {K : ℝ≥0}
    (hK : (K : ℝ) ≤ 1) :
    ∀ {L : ℕ} (branch : Fin L → E → E),
      (∀ t : Fin L, LipschitzWith K (branch t)) →
      (∀ t : Fin L, branch t 0 = 0) →
      ∀ x : E, (1 - (K : ℝ)) ^ L * ‖x‖ ≤ ‖residualRollout branch x‖
  | 0, _, _, _, x => by
    simp [residualRollout]
  | k + 1, branch, hlip, h0, x => by
    have hhead : (1 - (K : ℝ)) * ‖x‖ ≤ ‖x + branch 0 x‖ :=
      residual_step_norm_ge (hlip 0) (h0 0) x
    have htail := residualRollout_norm_ge_pow hK (fun i : Fin k => branch i.succ)
      (fun i => hlip i.succ) (fun i => h0 i.succ) (x + branch 0 x)
    have hnonneg : 0 ≤ (1 - (K : ℝ)) ^ k := pow_nonneg (by linarith) k
    have hcomp : residualRollout branch x =
        residualRollout (fun i : Fin k => branch i.succ) (x + branch 0 x) := by
      simp [residualRollout, Fin.foldl_succ]
    rw [hcomp]
    calc
      (1 - (K : ℝ)) ^ (k + 1) * ‖x‖
        = (1 - (K : ℝ)) ^ k * ((1 - (K : ℝ)) * ‖x‖) := by rw [pow_succ]; ring
      _ ≤ (1 - (K : ℝ)) ^ k * ‖x + branch 0 x‖ := mul_le_mul_of_nonneg_left hhead hnonneg
      _ ≤ ‖residualRollout (fun i : Fin k => branch i.succ) (x + branch 0 x)‖ := htail

/-- **Normed-Space Signal-Propagation Window (`DepthScaledResidual`)**:
under `DepthScaledResidual L c₀ branch` with `branch t 0 = 0`, the `L`-layer residual rollout
preserves norms uniformly below `exp(c₀) * ‖x‖`, every step satisfies the anti-collapse lower
bound `(1 - c₀/L) * ‖h‖ ≤ ‖h + branch t h‖`, and when `c₀/L ≤ 1` the full rollout satisfies
`(1 - c₀/L)^L * ‖x‖ ≤ ‖residualRollout branch x‖`. -/
theorem residualRollout_norm_window {E : Type*} [SeminormedAddCommGroup E]
    {L : ℕ} {c₀ : ℝ≥0} {branch : Fin L → E → E}
    (hres : DepthScaledResidual L c₀ branch) (h0 : ∀ t : Fin L, branch t 0 = 0) (x : E) :
    ‖residualRollout branch x‖ ≤ Real.exp (c₀ : ℝ) * ‖x‖ ∧
      (∀ (t : Fin L) (h : E), (1 - (c₀ : ℝ) / (L : ℝ)) * ‖h‖ ≤ ‖h + branch t h‖) ∧
      ((c₀ : ℝ) / (L : ℝ) ≤ 1 →
        (1 - (c₀ : ℝ) / (L : ℝ)) ^ L * ‖x‖ ≤ ‖residualRollout branch x‖) := by
  refine ⟨?_, ?_, ?_⟩
  · have hlip := hres.rollout_lipschitz_exp.dist_le_mul x 0
    rw [residualRollout_zero branch h0, dist_zero_right, dist_zero_right] at hlip
    exact hlip
  · intro t h
    simpa [NNReal.coe_div, NNReal.coe_natCast] using residual_step_norm_ge (hres t) (h0 t) h
  · intro hle
    have hK : ((c₀ / (L : ℝ≥0) : ℝ≥0) : ℝ) ≤ 1 := by
      simpa [NNReal.coe_div, NNReal.coe_natCast] using hle
    simpa [NNReal.coe_div, NNReal.coe_natCast] using
      residualRollout_norm_ge_pow hK branch hres h0 x

end NormedRollout

/-! ## Section 3: Closed Architecture Grammar (`Arch.residual`, `Arch.stack`, `Arch.iterate`) -/

section GrammarResidual

/-- Over `ℝ`, `Objects.Architecture.Arch.residual` computes exact tensor addition
`x + f.apply p x`. -/
theorem apply_arch_residual_real {ps : List Shape} {s : Shape}
    (f : Arch ps [s] [s]) (p : TensorPack ℝ ps) (x : Tensor ℝ s) :
    (Arch.residual f).apply p x = x + f.apply p x := by
  rw [Arch.eval_residual, Tensor.addSpec_eq_add]
  rfl

/-- An untied `L`-layer stack `Arch.stack (Arch.residual f) L` evaluates identically to
`Assumptions.Learner.Architecture.residualRollout`. -/
theorem apply_arch_stack_residual_eq_rollout {ps : List Shape} {s : Shape}
    (f : Arch ps [s] [s]) :
    ∀ {L : ℕ} (packs : Fin L → TensorPack ℝ ps) (x : Tensor ℝ s),
      (Arch.stack (Arch.residual f) L).apply (Arch.stackPack packs) x =
        residualRollout (fun t => f.apply (packs t)) x
  | 0, _, _ => rfl
  | k + 1, packs, x => by
    change ((Arch.residual f).seq ((Arch.residual f).stack k)).apply
      ((packs 0).append (Arch.stackPack fun i => packs i.succ)) x = _
    rw [Arch.apply_seq_append, apply_arch_residual_real,
      apply_arch_stack_residual_eq_rollout f (fun i : Fin k => packs i.succ)
        (x + f.apply (packs 0) x)]
    simp only [residualRollout, Fin.foldl_succ]
    rfl

/-- A weight-shared `L`-layer iterate `Arch.iterate (Arch.residual f) L` evaluates identically to
`Arch.stack (Arch.residual f) L` with constant parameter packs `fun _ => p`. -/
theorem apply_arch_iterate_residual_eq_stack {ps : List Shape} {s : Shape}
    (f : Arch ps [s] [s]) :
    ∀ (L : ℕ) (p : TensorPack ℝ ps) (x : Tensor ℝ s),
      (Arch.iterate (Arch.residual f) L).apply p x =
        (Arch.stack (Arch.residual f) L).apply (Arch.stackPack (fun _ : Fin L => p)) x
  | 0, _, _ => rfl
  | k + 1, p, x => by
    unfold Arch.apply
    simp only [Arch.iterate, Arch.eval_reparam, Arch.replicate, ParamMap.map_replicate,
      replicatePack, Arch.stackPack]
    rw [Arch.eval_stack_succ, Arch.eval_stack_succ, Arch.eval_single]
    exact apply_arch_iterate_residual_eq_stack f k p ((Arch.residual f).apply p x)

/-- A weight-shared `L`-layer iterate `Arch.iterate (Arch.residual f) L` evaluates identically to
`residualRollout` with constant branch `fun _ => f.apply p`. -/
theorem apply_arch_iterate_residual_eq_rollout {ps : List Shape} {s : Shape}
    (f : Arch ps [s] [s]) (L : ℕ) (p : TensorPack ℝ ps) (x : Tensor ℝ s) :
    (Arch.iterate (Arch.residual f) L).apply p x =
      residualRollout (fun _ : Fin L => f.apply p) x := by
  rw [apply_arch_iterate_residual_eq_stack, apply_arch_stack_residual_eq_rollout]

/-- **Depth-Independent `exp(c₀)` Lipschitz Stability for `Arch.stack (Arch.residual f) L`**:
if the `L` stacked branch blocks satisfy `DepthScaledResidual L c₀`, then the entire stacked
grammar architecture is globally `exp(c₀)`-Lipschitz uniformly across all depths `L`. -/
theorem archStackResidual_lipschitz_exp {ps : List Shape} {s : Shape}
    (f : Arch ps [s] [s]) {L : ℕ} {c₀ : ℝ≥0} (packs : Fin L → TensorPack ℝ ps)
    (hres : DepthScaledResidual L c₀ (fun t => f.apply (packs t))) :
    LipschitzWith ⟨Real.exp (c₀ : ℝ), (Real.exp_pos _).le⟩
      ((Arch.stack (Arch.residual f) L).apply (Arch.stackPack packs)) := by
  have heq : (Arch.stack (Arch.residual f) L).apply (Arch.stackPack packs) =
      residualRollout (fun t => f.apply (packs t)) :=
    funext fun x => apply_arch_stack_residual_eq_rollout f packs x
  rw [heq]
  exact hres.rollout_lipschitz_exp

/-- **Depth-Independent `exp(c₀)` Lipschitz Stability for Weight-Shared `Arch.iterate (Arch.residual f) L`**:
if a single shared branch block `f.apply p` is `(c₀ / L)`-Lipschitz, then its `L`-fold weight-shared
residual iteration is globally `exp(c₀)`-Lipschitz uniformly across all depths `L`. -/
theorem archIterateResidual_lipschitz_exp {ps : List Shape} {s : Shape}
    (f : Arch ps [s] [s]) {L : ℕ} {c₀ : ℝ≥0} (p : TensorPack ℝ ps)
    (hstep : LipschitzWith (c₀ / (L : ℝ≥0)) (f.apply p)) :
    LipschitzWith ⟨Real.exp (c₀ : ℝ), (Real.exp_pos _).le⟩
      ((Arch.iterate (Arch.residual f) L).apply p) := by
  have heq : (Arch.iterate (Arch.residual f) L).apply p =
      residualRollout (fun _ : Fin L => f.apply p) :=
    funext fun x => apply_arch_iterate_residual_eq_rollout f L p x
  rw [heq]
  exact DepthScaledResidual.rollout_lipschitz_exp (fun _ : Fin L => hstep)

/-- Under `SqrtDepthScaledResidual L c₀`, every individual residual block `(Arch.residual f).apply`
is `(1 + c₀ / √L)`-Lipschitz. -/
theorem archResidual_sqrt_step_lipschitz {ps : List Shape} {s : Shape}
    (f : Arch ps [s] [s]) {L : ℕ} {c₀ : ℝ≥0} (packs : Fin L → TensorPack ℝ ps)
    (hres : SqrtDepthScaledResidual L c₀ (fun t => f.apply (packs t))) (t : Fin L) :
    LipschitzWith (1 + c₀ / ⟨Real.sqrt (L : ℝ), Real.sqrt_nonneg _⟩)
      ((Arch.residual f).apply (packs t)) := by
  have heq : (Arch.residual f).apply (packs t) = fun x => x + f.apply (packs t) x :=
    funext fun x => apply_arch_residual_real f (packs t) x
  rw [heq]
  exact LipschitzWith.id.add (hres t)

/-- Norm preservation window for `Arch.stack (Arch.residual f) L` when every branch fixes `0`. -/
theorem archStackResidual_norm_window {ps : List Shape} {s : Shape}
    (f : Arch ps [s] [s]) {L : ℕ} {c₀ : ℝ≥0} (packs : Fin L → TensorPack ℝ ps)
    (hres : DepthScaledResidual L c₀ (fun t => f.apply (packs t)))
    (h0 : ∀ t : Fin L, f.apply (packs t) 0 = 0) (x : Tensor ℝ s) :
    ‖(Arch.stack (Arch.residual f) L).apply (Arch.stackPack packs) x‖ ≤
        Real.exp (c₀ : ℝ) * ‖x‖ ∧
      (∀ (t : Fin L) (h : Tensor ℝ s),
        (1 - (c₀ : ℝ) / (L : ℝ)) * ‖h‖ ≤ ‖(Arch.residual f).apply (packs t) h‖) ∧
      ((c₀ : ℝ) / (L : ℝ) ≤ 1 →
        (1 - (c₀ : ℝ) / (L : ℝ)) ^ L * ‖x‖ ≤
          ‖(Arch.stack (Arch.residual f) L).apply (Arch.stackPack packs) x‖) := by
  have hw := residualRollout_norm_window hres h0 x
  rw [← apply_arch_stack_residual_eq_rollout f packs x] at hw
  refine ⟨hw.1, fun t h => ?_, hw.2.2⟩
  rw [apply_arch_residual_real]
  exact hw.2.1 t h

end GrammarResidual

/-! ## Section 4: Concrete Matrix–Activation Residual Branches (`frobeniusSq`) -/

section ConcreteMatrixBranches

variable {d : ℕ}

/-- Nonlinear residual branch map `x ↦ σ(W x)` parameterized directly by a weight matrix
`W : Matrix (Fin d) (Fin d) ℝ` and scalar activation `σ : ℝ → ℝ`. -/
def residualBranchMap (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => σ (∑ j : Fin d, W i j * x j)

/-- Single scaled residual step `x ↦ x + scale * σ(W x)` on `Fin d → ℝ`. -/
def scaledResidualStep (x : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ → ℝ) (scale : ℝ) :
    Fin d → ℝ :=
  fun i => x i + scale * residualBranchMap W σ x i

/-- Scaled matrix–activation residual branch lifted onto `EuclideanSpace ℝ (Fin d)`. -/
def euclideanScaledBranch (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ → ℝ) (scale : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => scale * residualBranchMap W σ (fun j => x j) i)

/-- **Branch Lipschitz Bound (`residualBranchMap_l2Norm_le`)**:
if `σ` is `L_σ`-Lipschitz (`0 ≤ L_σ`), then `residualBranchMap W σ` is Lipschitz in `l2Norm` with
constant `L_σ * √(frobeniusSq W)`. -/
theorem residualBranchMap_l2Norm_le (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ → ℝ)
    {L_σ : ℝ} (hL : 0 ≤ L_σ) (hLip : ∀ a b : ℝ, |σ a - σ b| ≤ L_σ * |a - b|)
    (x y : Fin d → ℝ) :
    l2Norm (fun i => residualBranchMap W σ x i - residualBranchMap W σ y i) ≤
      L_σ * Real.sqrt (frobeniusSq W) * l2Norm (fun j => x j - y j) := by
  have hrow : ∀ i : Fin d,
      (residualBranchMap W σ x i - residualBranchMap W σ y i) ^ 2 ≤
        L_σ ^ 2 * (∑ j : Fin d, W i j ^ 2) * (∑ j : Fin d, (x j - y j) ^ 2) := by
    intro i
    have h1 : |residualBranchMap W σ x i - residualBranchMap W σ y i| ≤
        L_σ * |∑ j : Fin d, W i j * (x j - y j)| := by
      unfold residualBranchMap
      have hsub : (∑ j : Fin d, W i j * x j) - (∑ j : Fin d, W i j * y j) =
          ∑ j : Fin d, W i j * (x j - y j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simpa [hsub] using hLip (∑ j : Fin d, W i j * x j) (∑ j : Fin d, W i j * y j)
    have h2 : (residualBranchMap W σ x i - residualBranchMap W σ y i) ^ 2 ≤
        L_σ ^ 2 * (∑ j : Fin d, W i j * (x j - y j)) ^ 2 := by
      have hsq := mul_self_le_mul_self (abs_nonneg _) h1
      calc
        (residualBranchMap W σ x i - residualBranchMap W σ y i) ^ 2
          = |residualBranchMap W σ x i - residualBranchMap W σ y i| ^ 2 := (sq_abs _).symm
        _ ≤ (L_σ * |∑ j : Fin d, W i j * (x j - y j)|) ^ 2 := by
          simpa [sq] using hsq
        _ = L_σ ^ 2 * |∑ j : Fin d, W i j * (x j - y j)| ^ 2 := by ring
        _ = L_σ ^ 2 * (∑ j : Fin d, W i j * (x j - y j)) ^ 2 := by rw [sq_abs]
    have hcs : (∑ j : Fin d, W i j * (x j - y j)) ^ 2 ≤
        (∑ j : Fin d, W i j ^ 2) * (∑ j : Fin d, (x j - y j) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => W i j) (fun j => x j - y j)
    calc
      (residualBranchMap W σ x i - residualBranchMap W σ y i) ^ 2
        ≤ L_σ ^ 2 * (∑ j : Fin d, W i j * (x j - y j)) ^ 2 := h2
      _ ≤ L_σ ^ 2 * ((∑ j : Fin d, W i j ^ 2) * (∑ j : Fin d, (x j - y j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg L_σ)
      _ = L_σ ^ 2 * (∑ j : Fin d, W i j ^ 2) * (∑ j : Fin d, (x j - y j) ^ 2) := by ring
  have hsum : (∑ i : Fin d, (residualBranchMap W σ x i - residualBranchMap W σ y i) ^ 2) ≤
      L_σ ^ 2 * frobeniusSq W * (∑ j : Fin d, (x j - y j) ^ 2) := by
    calc
      (∑ i : Fin d, (residualBranchMap W σ x i - residualBranchMap W σ y i) ^ 2)
        ≤ ∑ i : Fin d,
            L_σ ^ 2 * (∑ j : Fin d, W i j ^ 2) * (∑ j : Fin d, (x j - y j) ^ 2) :=
        Finset.sum_le_sum fun i _ => hrow i
      _ = L_σ ^ 2 * (∑ i : Fin d, ∑ j : Fin d, W i j ^ 2) *
            (∑ j : Fin d, (x j - y j) ^ 2) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = L_σ ^ 2 * frobeniusSq W * (∑ j : Fin d, (x j - y j) ^ 2) := rfl
  have hrhs_nonneg : 0 ≤ L_σ * Real.sqrt (frobeniusSq W) * l2Norm (fun j => x j - y j) :=
    mul_nonneg (mul_nonneg hL (Real.sqrt_nonneg _)) (l2Norm_nonneg _)
  have hsq_final :
      l2Norm (fun i => residualBranchMap W σ x i - residualBranchMap W σ y i) ^ 2 ≤
        (L_σ * Real.sqrt (frobeniusSq W) * l2Norm (fun j => x j - y j)) ^ 2 := by
    rw [l2Norm_sq, mul_pow, mul_pow, Real.sq_sqrt (frobeniusSq_nonneg W), l2Norm_sq]
    exact hsum
  exact (sq_le_sq₀ (l2Norm_nonneg _) hrhs_nonneg).mp hsq_final

/-- Euclidean `LipschitzWith` bridge for `euclideanScaledBranch` connecting `frobeniusSq` directly
into `DepthScaledResidual` and `SqrtDepthScaledResidual`. -/
theorem euclideanScaledBranch_lipschitzWith (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ → ℝ)
    (scale : ℝ) {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hLip : ∀ a b : ℝ, |σ a - σ b| ≤ L_σ * |a - b|) :
    LipschitzWith
      ⟨|scale| * (L_σ * Real.sqrt (frobeniusSq W)),
        mul_nonneg (abs_nonneg _) (mul_nonneg hL (Real.sqrt_nonneg _))⟩
      (euclideanScaledBranch W σ scale) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hdist_lhs : dist (euclideanScaledBranch W σ scale x) (euclideanScaledBranch W σ scale y) =
      |scale| * l2Norm (fun i =>
        residualBranchMap W σ (fun j => x j) i - residualBranchMap W σ (fun j => y j) i) := by
    rw [dist_eq_norm, ← l2Norm_eq_euclideanNorm]
    have hfun : (euclideanScaledBranch W σ scale x - euclideanScaledBranch W σ scale y).ofLp =
        (fun i => scale * (residualBranchMap W σ (fun j => x j) i -
          residualBranchMap W σ (fun j => y j) i)) := by
      funext i
      simp only [PiLp.sub_apply, euclideanScaledBranch]
      ring
    rw [hfun, l2Norm_smul]
  have hdist_rhs : dist x y = l2Norm (fun j => x j - y j) := by
    rw [dist_eq_norm, ← l2Norm_eq_euclideanNorm]
    rfl
  rw [hdist_lhs, hdist_rhs]
  change |scale| * l2Norm _ ≤ |scale| * (L_σ * Real.sqrt (frobeniusSq W)) * l2Norm _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (residualBranchMap_l2Norm_le W σ hL hLip (fun j => x j) (fun j => y j)) (abs_nonneg scale)

/-- Any family of `L` matrix–activation branches with `1/L` depth scaling and Frobenius budget
`L_σ t * √(frobeniusSq (W t)) ≤ c₀` satisfies `Assumptions.Learner.Architecture.DepthScaledResidual`
on `EuclideanSpace ℝ (Fin d)`. -/
theorem depthScaledResidual_of_frobeniusSq {L : ℕ} {c₀ : ℝ≥0}
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (σ : Fin L → ℝ → ℝ) (L_σ : Fin L → ℝ)
    (hL_σ : ∀ t : Fin L, 0 ≤ L_σ t)
    (hLip : ∀ t : Fin L, ∀ a b : ℝ, |σ t a - σ t b| ≤ L_σ t * |a - b|)
    (hW : ∀ t : Fin L, L_σ t * Real.sqrt (frobeniusSq (W t)) ≤ (c₀ : ℝ)) :
    DepthScaledResidual L c₀ (fun t => euclideanScaledBranch (W t) (σ t) (1 / (L : ℝ))) := by
  intro t
  refine (euclideanScaledBranch_lipschitzWith (W t) (σ t) (1 / (L : ℝ)) (hL_σ t) (hLip t)).weaken ?_
  change |1 / (L : ℝ)| * (L_σ t * Real.sqrt (frobeniusSq (W t))) ≤ (c₀ : ℝ) / (L : ℝ)
  have hnn : 0 ≤ (1 : ℝ) / (L : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg L)
  rw [abs_of_nonneg hnn, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hW t) (Nat.cast_nonneg L)

/-- Under `1/√L` depth scaling and Frobenius budget `L_σ t * √(frobeniusSq (W t)) ≤ c₀`, the
branches satisfy `Assumptions.Learner.Architecture.SqrtDepthScaledResidual` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem sqrtDepthScaledResidual_of_frobeniusSq {L : ℕ} {c₀ : ℝ≥0}
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (σ : Fin L → ℝ → ℝ) (L_σ : Fin L → ℝ)
    (hL_σ : ∀ t : Fin L, 0 ≤ L_σ t)
    (hLip : ∀ t : Fin L, ∀ a b : ℝ, |σ t a - σ t b| ≤ L_σ t * |a - b|)
    (hW : ∀ t : Fin L, L_σ t * Real.sqrt (frobeniusSq (W t)) ≤ (c₀ : ℝ)) :
    SqrtDepthScaledResidual L c₀
      (fun t => euclideanScaledBranch (W t) (σ t) (1 / Real.sqrt (L : ℝ))) := by
  intro t
  refine (euclideanScaledBranch_lipschitzWith (W t) (σ t) (1 / Real.sqrt (L : ℝ))
    (hL_σ t) (hLip t)).weaken ?_
  change |1 / Real.sqrt (L : ℝ)| * (L_σ t * Real.sqrt (frobeniusSq (W t))) ≤
    (c₀ : ℝ) / Real.sqrt (L : ℝ)
  have hnn : 0 ≤ (1 : ℝ) / Real.sqrt (L : ℝ) := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hnn, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hW t) (Real.sqrt_nonneg _)

/-- Single-step `l2Norm` Lipschitz bound for `scaledResidualStep`. -/
theorem scaledResidualStep_l2Norm_le (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ → ℝ) (scale : ℝ)
    {L_σ : ℝ} (hL : 0 ≤ L_σ) (hLip : ∀ a b : ℝ, |σ a - σ b| ≤ L_σ * |a - b|)
    (x y : Fin d → ℝ) :
    l2Norm (fun i => scaledResidualStep x W σ scale i - scaledResidualStep y W σ scale i) ≤
      (1 + |scale| * (L_σ * Real.sqrt (frobeniusSq W))) * l2Norm (fun j => x j - y j) := by
  have hdecomp :
      (fun i => scaledResidualStep x W σ scale i - scaledResidualStep y W σ scale i) =
      (fun i => (x i - y i) +
        scale * (residualBranchMap W σ x i - residualBranchMap W σ y i)) := by
    ext i
    simp only [scaledResidualStep, residualBranchMap]
    ring
  rw [hdecomp]
  have htri := l2Norm_add_le (fun i => x i - y i)
    (fun i => scale * (residualBranchMap W σ x i - residualBranchMap W σ y i))
  have hsmul := l2Norm_smul scale (fun i => residualBranchMap W σ x i - residualBranchMap W σ y i)
  have hbranch := residualBranchMap_l2Norm_le W σ hL hLip x y
  calc
    l2Norm (fun i => (x i - y i) +
        scale * (residualBranchMap W σ x i - residualBranchMap W σ y i))
      ≤ l2Norm (fun i => x i - y i) +
          l2Norm (fun i => scale * (residualBranchMap W σ x i - residualBranchMap W σ y i)) := htri
    _ = l2Norm (fun i => x i - y i) +
          |scale| * l2Norm (fun i => residualBranchMap W σ x i - residualBranchMap W σ y i) := by
      rw [hsmul]
    _ ≤ l2Norm (fun i => x i - y i) +
          |scale| * (L_σ * Real.sqrt (frobeniusSq W) * l2Norm (fun j => x j - y j)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hbranch (abs_nonneg scale)) _
    _ = (1 + |scale| * (L_σ * Real.sqrt (frobeniusSq W))) * l2Norm (fun j => x j - y j) := by ring

/-- Convenience form of `scaledResidualStep_l2Norm_le` under a budget `L_σ * √(frobeniusSq W) ≤ c`. -/
theorem scaledResidualStep_l2Norm_le_of_bound (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ → ℝ)
    (scale : ℝ) {L_σ c : ℝ} (hL : 0 ≤ L_σ)
    (hLip : ∀ a b : ℝ, |σ a - σ b| ≤ L_σ * |a - b|)
    (hc : L_σ * Real.sqrt (frobeniusSq W) ≤ c) (x y : Fin d → ℝ) :
    l2Norm (fun i => scaledResidualStep x W σ scale i - scaledResidualStep y W σ scale i) ≤
      (1 + |scale| * c) * l2Norm (fun j => x j - y j) := by
  refine (scaledResidualStep_l2Norm_le W σ scale hL hLip x y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (l2Norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg scale)]

/-- **Hayou et al. `1/√L` Residual Scaling (`scaledResidualStep_sqrt_depth_scaling`)**:
with `scale = 1 / √L` and branch Lipschitz budget `L_σ * √(frobeniusSq W) ≤ c`, a single residual
step has Lipschitz constant at most `1 + c / √L`. -/
theorem scaledResidualStep_sqrt_depth_scaling (L : ℕ) (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ → ℝ)
    {L_σ c : ℝ} (hL_σ : 0 ≤ L_σ) (hLip : ∀ a b : ℝ, |σ a - σ b| ≤ L_σ * |a - b|)
    (hW : L_σ * Real.sqrt (frobeniusSq W) ≤ c) (x y : Fin d → ℝ) :
    l2Norm (fun i =>
      scaledResidualStep x W σ (1 / Real.sqrt (L : ℝ)) i -
        scaledResidualStep y W σ (1 / Real.sqrt (L : ℝ)) i) ≤
      (1 + c / Real.sqrt (L : ℝ)) * l2Norm (fun j => x j - y j) := by
  have hstep := scaledResidualStep_l2Norm_le_of_bound W σ (1 / Real.sqrt (L : ℝ)) hL_σ hLip hW x y
  have hscale_nonneg : 0 ≤ 1 / Real.sqrt (L : ℝ) :=
    div_nonneg zero_le_one (Real.sqrt_nonneg (L : ℝ))
  have habs : (1 + |1 / Real.sqrt (L : ℝ)| * c) * l2Norm (fun j => x j - y j) =
      (1 + c / Real.sqrt (L : ℝ)) * l2Norm (fun j => x j - y j) := by
    rw [abs_of_nonneg hscale_nonneg]
    ring
  rwa [habs] at hstep

/-- `L`-layer residual rollout on `Fin d → ℝ` with per-layer matrices `W`, activations `σ`, and
branch scale `branchScale`. -/
def deepResidualRollout (L : ℕ) (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (σ : ℕ → ℝ → ℝ)
    (branchScale : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  match L with
  | 0 => x
  | t + 1 => scaledResidualStep (deepResidualRollout t W σ branchScale x) (W t) (σ t) branchScale

@[simp]
lemma deepResidualRollout_zero (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (σ : ℕ → ℝ → ℝ)
    (branchScale : ℝ) (x : Fin d → ℝ) : deepResidualRollout 0 W σ branchScale x = x := rfl

@[simp]
lemma deepResidualRollout_succ (t : ℕ) (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (σ : ℕ → ℝ → ℝ)
    (branchScale : ℝ) (x : Fin d → ℝ) :
    deepResidualRollout (t + 1) W σ branchScale x =
      scaledResidualStep (deepResidualRollout t W σ branchScale x) (W t) (σ t) branchScale := rfl

/-- Multi-layer Lipschitz bound `(1 + |branchScale| * c)^L` for `deepResidualRollout`. -/
theorem deepResidualRollout_l2Norm_le (L : ℕ) (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (σ : ℕ → ℝ → ℝ)
    (branchScale : ℝ) (L_σ : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hL_σ : ∀ t < L, 0 ≤ L_σ t)
    (hLip : ∀ t < L, ∀ a b : ℝ, |σ t a - σ t b| ≤ L_σ t * |a - b|)
    (hW : ∀ t < L, L_σ t * Real.sqrt (frobeniusSq (W t)) ≤ c) (x y : Fin d → ℝ) :
    l2Norm (fun i =>
      deepResidualRollout L W σ branchScale x i - deepResidualRollout L W σ branchScale y i) ≤
      (1 + |branchScale| * c) ^ L * l2Norm (fun j => x j - y j) := by
  induction L with
  | zero => simp [deepResidualRollout]
  | succ t ih =>
    have ih' := ih (fun k hk => hL_σ k (Nat.lt_succ_of_lt hk))
      (fun k hk => hLip k (Nat.lt_succ_of_lt hk))
      (fun k hk => hW k (Nat.lt_succ_of_lt hk))
    have hstep := scaledResidualStep_l2Norm_le_of_bound (W t) (σ t) branchScale
      (hL_σ t (Nat.lt_succ_self t)) (hLip t (Nat.lt_succ_self t)) (hW t (Nat.lt_succ_self t))
      (deepResidualRollout t W σ branchScale x) (deepResidualRollout t W σ branchScale y)
    have hfac_nonneg : 0 ≤ 1 + |branchScale| * c := by positivity
    calc
      l2Norm (fun i =>
        deepResidualRollout (t + 1) W σ branchScale x i -
          deepResidualRollout (t + 1) W σ branchScale y i)
        ≤ (1 + |branchScale| * c) *
            l2Norm (fun j =>
              deepResidualRollout t W σ branchScale x j -
                deepResidualRollout t W σ branchScale y j) := hstep
      _ ≤ (1 + |branchScale| * c) * ((1 + |branchScale| * c) ^ t * l2Norm (fun j => x j - y j)) :=
        mul_le_mul_of_nonneg_left ih' hfac_nonneg
      _ = (1 + |branchScale| * c) ^ (t + 1) * l2Norm (fun j => x j - y j) := by
        rw [pow_succ', mul_assoc]

/-- **Depth-Independent `exp(c)` Stability for `1/L`-Scaled Matrix Residual Chains**:
for every depth `L ≥ 1`, `deepResidualRollout L W σ (1 / L)` is uniformly `exp(c)`-Lipschitz in
`l2Norm`. -/
theorem deepResidualRollout_depth_independent_exp_bound {L : ℕ} (hL : 0 < L)
    (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hL_σ : ∀ t < L, 0 ≤ L_σ t)
    (hLip : ∀ t < L, ∀ a b : ℝ, |σ t a - σ t b| ≤ L_σ t * |a - b|)
    (hW : ∀ t < L, L_σ t * Real.sqrt (frobeniusSq (W t)) ≤ c) (x y : Fin d → ℝ) :
    l2Norm (fun i =>
      deepResidualRollout L W σ (1 / (L : ℝ)) x i -
        deepResidualRollout L W σ (1 / (L : ℝ)) y i) ≤
      Real.exp c * l2Norm (fun j => x j - y j) := by
  have hchain := deepResidualRollout_l2Norm_le L W σ (1 / (L : ℝ)) L_σ hc hL_σ hLip hW x y
  have hscale_nonneg : 0 ≤ 1 / (L : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg L)
  have habs : 1 + |1 / (L : ℝ)| * c = 1 + c / (L : ℝ) := by
    rw [abs_of_nonneg hscale_nonneg]
    ring
  rw [habs] at hchain
  exact hchain.trans (mul_le_mul_of_nonneg_right (one_add_div_pow_le_exp hL hc) (l2Norm_nonneg _))

/-- Single-step lower bound preventing representation collapse on `Fin d → ℝ`. -/
theorem scaledResidualStep_l2Norm_ge (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ → ℝ) (scale : ℝ)
    {L_σ c : ℝ} (hL : 0 ≤ L_σ) (hLip : ∀ a b : ℝ, |σ a - σ b| ≤ L_σ * |a - b|)
    (hW : L_σ * Real.sqrt (frobeniusSq W) ≤ c)
    (h0 : residualBranchMap W σ (fun _ => 0) = fun _ => 0) (x : Fin d → ℝ) :
    (1 - |scale| * c) * l2Norm x ≤ l2Norm (scaledResidualStep x W σ scale) := by
  have hrev := l2Norm_add_ge x (fun i => scale * residualBranchMap W σ x i)
  have hsmul := l2Norm_smul scale (residualBranchMap W σ x)
  have hbranch0 := residualBranchMap_l2Norm_le W σ hL hLip x (fun _ => 0)
  have hbx : l2Norm (residualBranchMap W σ x) ≤ c * l2Norm x := by
    have heq_lhs : (fun i => residualBranchMap W σ x i - residualBranchMap W σ (fun _ => 0) i) =
        residualBranchMap W σ x := by
      ext i
      have hi := congr_fun h0 i
      simp [hi]
    have heq_rhs : (fun j => x j - (0 : ℝ)) = x := by ext j; ring
    rw [heq_lhs, heq_rhs] at hbranch0
    exact hbranch0.trans (mul_le_mul_of_nonneg_right hW (l2Norm_nonneg x))
  have hscaled : l2Norm (fun i => scale * residualBranchMap W σ x i) ≤ |scale| * c * l2Norm x := by
    rw [hsmul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbx (abs_nonneg scale)
  calc
    (1 - |scale| * c) * l2Norm x = l2Norm x - |scale| * c * l2Norm x := by ring
    _ ≤ l2Norm x - l2Norm (fun i => scale * residualBranchMap W σ x i) := by linarith
    _ ≤ l2Norm (scaledResidualStep x W σ scale) := hrev

/-- If every branch fixes `0`, then `deepResidualRollout` fixes `0`. -/
lemma deepResidualRollout_zero_input (L : ℕ) (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (σ : ℕ → ℝ → ℝ)
    (branchScale : ℝ) (h0 : ∀ t < L, residualBranchMap (W t) (σ t) (fun _ => 0) = fun _ => 0) :
    deepResidualRollout L W σ branchScale (fun _ => 0) = fun _ => 0 := by
  induction L with
  | zero => rfl
  | succ t ih =>
    simp only [deepResidualRollout_succ]
    rw [ih (fun k hk => h0 k (Nat.lt_succ_of_lt hk))]
    ext i
    simp only [scaledResidualStep]
    have hi := congr_fun (h0 t (Nat.lt_succ_self t)) i
    rw [hi]
    ring

/-- **Signal-Propagation Norm Window (`deepResidualRollout_norm_window`)**:
when every layer branch fixes `0`, `1/L`-scaled deep residual networks satisfy the depth-independent
upper bound `l2Norm (deepResidualRollout L W σ (1 / L) x) ≤ exp(c) * l2Norm x` and per-layer
anti-collapse lower bound `(1 - |branchScale| * c) * l2Norm h ≤ l2Norm (scaledResidualStep h ...)`. -/
theorem deepResidualRollout_norm_window {L : ℕ} (hL : 0 < L)
    (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hL_σ : ∀ t < L, 0 ≤ L_σ t)
    (hLip : ∀ t < L, ∀ a b : ℝ, |σ t a - σ t b| ≤ L_σ t * |a - b|)
    (hW : ∀ t < L, L_σ t * Real.sqrt (frobeniusSq (W t)) ≤ c)
    (h0 : ∀ t < L, residualBranchMap (W t) (σ t) (fun _ => 0) = fun _ => 0) (x : Fin d → ℝ) :
    l2Norm (deepResidualRollout L W σ (1 / (L : ℝ)) x) ≤ Real.exp c * l2Norm x ∧
      ∀ t < L, ∀ (branchScale : ℝ) (h : Fin d → ℝ),
        (1 - |branchScale| * c) * l2Norm h ≤ l2Norm (scaledResidualStep h (W t) (σ t) branchScale) := by
  refine ⟨?_, ?_⟩
  · have hexp := deepResidualRollout_depth_independent_exp_bound hL W σ L_σ hc hL_σ hLip hW
      x (fun _ => 0)
    have hzero := deepResidualRollout_zero_input L W σ (1 / (L : ℝ)) h0
    have hlhs : (fun i =>
        deepResidualRollout L W σ (1 / (L : ℝ)) x i -
          deepResidualRollout L W σ (1 / (L : ℝ)) (fun _ => 0) i) =
        deepResidualRollout L W σ (1 / (L : ℝ)) x := by
      rw [hzero]
      ext i
      ring
    have hrhs : (fun j => x j - (0 : ℝ)) = x := by ext j; ring
    rw [hlhs, hrhs] at hexp
    exact hexp
  · intro t ht branchScale h
    exact scaledResidualStep_l2Norm_ge (W t) (σ t) branchScale (hL_σ t ht) (hLip t ht) (hW t ht)
      (h0 t ht) h

end ConcreteMatrixBranches

/-! ## Section 5: Canonical `Problems.TheoremFamily` Exports & Dominance Edges -/

section TheoremFamilies

/-- Canonical `TheoremFamily`: any `DepthScaledResidual L c₀` rollout model is uniformly
`exp(c₀)`-Lipschitz (`UniformInputLipschitz`) across all depths `L`. -/
def depthScaledResidualExpLipschitzFamily {E Y Θ U T D : Type*} [Zero T]
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (L : ℕ) (c₀ : ℝ≥0) :
    TheoremFamily (Setup E Y E Θ U T D) where
  region := {s | ∃ branch : Θ → Fin L → E → E,
      (∀ θ, DepthScaledResidual L c₀ (branch θ)) ∧
      ∀ θ, s.model θ = residualRollout (branch θ)}
  conclusion := fun s =>
    UniformInputLipschitz ⟨Real.exp (c₀ : ℝ), (Real.exp_pos _).le⟩ s.model
  family := .robustness
  signature := {
    observable := .perturbationRobustness
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ ⟨branch, hres, hmod⟩ θ => by
    rw [hmod θ]
    exact (hres θ).rollout_lipschitz_exp

/-- Weaker `InputLipschitz` corollary on the same `DepthScaledResidual` region. -/
def depthScaledResidualInputLipschitzFamily {E Y Θ U T D : Type*} [Zero T]
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (L : ℕ) (c₀ : ℝ≥0) :
    TheoremFamily (Setup E Y E Θ U T D) where
  region := {s | ∃ branch : Θ → Fin L → E → E,
      (∀ θ, DepthScaledResidual L c₀ (branch θ)) ∧
      ∀ θ, s.model θ = residualRollout (branch θ)}
  conclusion := fun s => InputLipschitz s.model
  family := .robustness
  signature := {
    observable := .perturbationRobustness
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ hs =>
    (depthScaledResidualExpLipschitzFamily L c₀).proved _ hs |>.inputLipschitz

/-- Canonical `TheoremFamily`: untied grammar stacks `Arch.stack (Arch.residual f) L` whose
branch blocks satisfy `DepthScaledResidual L c₀` are uniformly `exp(c₀)`-Lipschitz. -/
def archStackResidualExpLipschitzFamily {ps : List Shape} {s : Shape}
    {Y Θ U T D : Type*} [Zero T] [MeasurableSpace (Tensor ℝ s)]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (f : Arch ps [s] [s]) (L : ℕ) (c₀ : ℝ≥0) :
    TheoremFamily (Setup (Tensor ℝ s) Y (Tensor ℝ s) Θ U T D) where
  region := {st | ∃ decode : Θ → Fin L → TensorPack ℝ ps,
      (∀ θ, DepthScaledResidual L c₀ (fun t => f.apply (decode θ t))) ∧
      ∀ θ, st.model θ = (Arch.stack (Arch.residual f) L).apply (Arch.stackPack (decode θ))}
  conclusion := fun st =>
    UniformInputLipschitz ⟨Real.exp (c₀ : ℝ), (Real.exp_pos _).le⟩ st.model
  family := .robustness
  signature := {
    observable := .perturbationRobustness
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ ⟨decode, hres, hmod⟩ θ => by
    rw [hmod θ]
    exact archStackResidual_lipschitz_exp f (decode θ) (hres θ)

/-- Canonical `TheoremFamily`: weight-shared grammar iterates `Arch.iterate (Arch.residual f) L`
whose single shared branch is `(c₀ / L)`-Lipschitz are uniformly `exp(c₀)`-Lipschitz. -/
def archIterateResidualExpLipschitzFamily {ps : List Shape} {s : Shape}
    {Y Θ U T D : Type*} [Zero T] [MeasurableSpace (Tensor ℝ s)]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (f : Arch ps [s] [s]) (L : ℕ) (c₀ : ℝ≥0) :
    TheoremFamily (Setup (Tensor ℝ s) Y (Tensor ℝ s) Θ U T D) where
  region := {st | ∃ decode : Θ → TensorPack ℝ ps,
      (∀ θ, LipschitzWith (c₀ / (L : ℝ≥0)) (f.apply (decode θ))) ∧
      ∀ θ, st.model θ = (Arch.iterate (Arch.residual f) L).apply (decode θ)}
  conclusion := fun st =>
    UniformInputLipschitz ⟨Real.exp (c₀ : ℝ), (Real.exp_pos _).le⟩ st.model
  family := .robustness
  signature := {
    observable := .perturbationRobustness
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ ⟨decode, hstep, hmod⟩ θ => by
    rw [hmod θ]
    exact archIterateResidual_lipschitz_exp f (decode θ) (hstep θ)

/-- Kernel-checked dominance edge: uniform `exp(c₀)` Lipschitz stability dominates existential
per-parameter `InputLipschitz` on `DepthScaledResidual` models. -/
theorem depthScaledResidualExp_dominates_inputLipschitz {E Y Θ U T D : Type*} [Zero T]
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (L : ℕ) (c₀ : ℝ≥0) :
    Dominates (depthScaledResidualExpLipschitzFamily (E := E) (Y := Y) (Θ := Θ)
        (U := U) (T := T) (D := D) L c₀).toClaimSpec
      (depthScaledResidualInputLipschitzFamily L c₀).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ h => h.inputLipschitz⟩

/-- Kernel-checked dominance edge: general `DepthScaledResidual` rollout stability dominates
untied grammar stacks `Arch.stack (Arch.residual f) L`. -/
theorem depthScaledResidual_dominates_archStackResidual {ps : List Shape} {s : Shape}
    {Y Θ U T D : Type*} [Zero T] [MeasurableSpace (Tensor ℝ s)]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (f : Arch ps [s] [s]) (L : ℕ) (c₀ : ℝ≥0) :
    Dominates
      (depthScaledResidualExpLipschitzFamily (E := Tensor ℝ s) (Y := Y) (Θ := Θ)
        (U := U) (T := T) (D := D) L c₀).toClaimSpec
      (archStackResidualExpLipschitzFamily f L c₀).toClaimSpec := by
  refine ⟨fun st ⟨decode, hres, hmod⟩ => ?_, fun _ _ h => h⟩
  refine ⟨fun θ t => f.apply (decode θ t), hres, fun θ => ?_⟩
  funext x
  rw [hmod θ, apply_arch_stack_residual_eq_rollout]

/-- Kernel-checked dominance edge: untied `Arch.stack (Arch.residual f) L` dominates weight-shared
`Arch.iterate (Arch.residual f) L`. -/
theorem archStackResidual_dominates_archIterateResidual {ps : List Shape} {s : Shape}
    {Y Θ U T D : Type*} [Zero T] [MeasurableSpace (Tensor ℝ s)]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (f : Arch ps [s] [s]) (L : ℕ) (c₀ : ℝ≥0) :
    Dominates
      (archStackResidualExpLipschitzFamily (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D)
        f L c₀).toClaimSpec
      (archIterateResidualExpLipschitzFamily f L c₀).toClaimSpec := by
  refine ⟨fun st ⟨decode, hstep, hmod⟩ => ?_, fun _ _ h => h⟩
  refine ⟨fun θ _ => decode θ, fun θ _ => hstep θ, fun θ => ?_⟩
  funext x
  rw [hmod θ, apply_arch_iterate_residual_eq_stack]

end TheoremFamilies

end OpenTheory.Theorems.Robustness
