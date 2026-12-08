import Objects.Setup
import Objects.Architecture.Atom
import Objects.Architecture.Ops
import Objects.Architecture.Zoo2
import Objects.Architecture.Cut
import Objects.Architecture.Sequence
import Assumptions.Instances.ModArith
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Optimization.SpectralGDAndEmpiricalRidge
import Theorems.Instances.ModArith.RelabelledModAddNeural
import Theorems.Instances.ModArith.Architectures
import Theorems.Instances.ModArith.Dynamics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Six State-of-the-Art Neural Architectures on Modular Arithmetic (`Task 1` & `Task 2`)

Extends OpenTheory's modular-arithmetic architecture suite (`Architectures`,
`Dynamics`) with six additional modern neural architectures across both
Task 1 (`relabelTarget π (a, b) = π (π.symm a + π.symm b)`) and Task 2
(`relabelFoldedTarget π_in π_out (a, b) = π_out (((π_in.symm a + π_in.symm b) mod p) mod q)`):

1. **Architecture 7 — Genuine `Real.exp` Softmax Transformer with RoPE (`SoftmaxTransformer`):**
   normalized `Real.exp` softmax self-attention (`softmaxAttn_weights_prob`, quantitative
   concentration law `softmaxAttn_sharp_concentration`), exact `2 × 2` Rotary Positional Embeddings
   (`ropeRotate2D_orthogonal`, `ropeRotate2D_relative_pos`), finite-temperature (`β = 1`) exact
   Task-1 & Task-2 expressivity via gated-FFN harmonic doubling, `CostVector`, dimension lower bound,
   and spectral GD convergence.
2. **Architecture 8 — Gated-MLP / GLU & SwiGLU (`GLUNet`, `SwiGLUNet`):**
   exact Task-1 & Task-2 expressivity of `GLUNet` at width ONLY `2 * p` (strictly half `QuadMLP`'s
   `4 * p` width and `6 p²` vs. `12 p²` params), genuine `smoothSiLU` ReLU-approximation bound
   `|smoothSiLU(β z)/β - max z 0| ≤ 1 / (β e)` plus exact antisymmetric identity
   `smoothSiLU z - smoothSiLU (-z) = z` yielding exact zero 0-1 error for `SwiGLUNet` (width `4 * p`,
   `12 p² + 1` params), width lower bound `p ≤ m`, internal Fourier representation, and spectral GD
   convergence.
3. **Architecture 9 — Sparse Mixture-of-Experts (`SparseMoE`):**
   explicit top-`k` sparse routing driven by live linear router weights `routerW` (`routerScore`
   maximizers), top-`1` exact Task-1 & Task-2 expressivity with `2 p² + p` active dense-expert FLOPs
   (>4× active-FLOP reduction vs. dense `QuadMLP`'s `8 p (p + 1)` FLOPs, trading off `2 p³ + p²`
   total parameters), router `π`-gauge equivariance, per-expert width lower bound `p ≤ m_exp`, and
   native expert-feature spectral GD convergence.
4. **Architecture 10 — Genuine Sequential `1/L`-Scaled Deep Residual Network (`ScaledResNet`):**
   state-consuming sequential recursion `h_{ℓ+1} = h_ℓ + (1/L) · f_ℓ(h_ℓ)` starting from `h_0 = E_in x`,
   genuine sequential Discrete Gronwall exponential Lipschitz bound
   `‖h_L(x) - h_L(y)‖₂ ≤ (1 + K/L)^L · ‖h_0(x) - h_0(y)‖₂ ≤ exp(K) · ‖h_0(x) - h_0(y)‖₂` and
   depth-independent uniform norm bound for arbitrary state-coupled `K`-Lipschitz blocks, constructive
   two-register Fourier witness (`d = 4 * p`, `m_blk = 2 * p`, `24 L p² + 4 p²` params) with every
   sequential block actively contributing exact step norm `√p / L > 0`, exact Task-1 & Task-2
   expressivity for every `L ≥ 1`, width lower bound `p ≤ d`, and simultaneous all-`L`-layer spectral
   GD convergence at depth-independent step size `0 < η * (1 + wd) < 1`.
5. **Architecture 11 — Circular / Group-Equivariant 1D ConvNet (`CircularConvNet`, known-group `π = 1`):**
   exact circular convolution over `ZMod p`, discrete Fourier Convolution Theorem
   (`circularConv_fourier_diagonalization`), exact `p`-parameter (`p²` direct-conv FLOPs) Task-1
   expressivity on canonical `addMod p` & `p + p * q` Task-2 expressivity on `foldedModAdd p q`,
   strict `Ω(p)` architectural parameter separation vs. unstructured dense readouts and `QuadMLP` on
   known-group `π = 1`, **AND an exact impossibility theorem (`circularConvNet_cannot_solve_arbitrary_relabel`)**
   proving no `CircularConvNet p` (`p ≥ 4`) can solve arbitrary relabelled modular addition `relabelTarget π`,
   shift equivariance, and exact GD convergence.
6. **Architecture 12 — Message-Passing Graph Neural Network (`CayleyGNN`):**
   manifestly permutation-symmetric 2-node MPNN (`cayleyGNN_permutation_symmetric`), exact Task-1 &
   Task-2 expressivity at `d = 2 * p`, `CostVector`, dimension lower bound `p ≤ d`, internal Fourier
   representation, and spectral GD convergence.
7. **Unified 12-Architecture Comparative Trade-Off Theorem (`sota_twelve_arch_comparison`):**
   exact parameter and active-FLOP ordering across all 12 architectures (including the `p ≥ 16`
   `O(p²) < O(p³)` crossover into `SparseMoE` and the active-FLOP chain
   `CircularConvNet < SparseMoE < GLUNet < QuadMLP`). -/

noncomputable section

open Finset
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.SOTAArchs

open OpenTheory.Objects
open OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Problems
open OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddNeural
open OpenTheory.Theorems.Instances.ModArith.Architectures
open OpenTheory.Theorems.Instances.ModArith.Dynamics

/-! ## Section 0: Shared Spectral-GD Bridge Helpers -/

section SharedBridge

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Reusable Task-1 spectral GD convergence bridge for any architecture whose `2 * p`-dimensional
internal representation coincides identically with `fourierFeatureMap π`. -/
theorem fourier_backbone_gd_convergence_task1
    (π : Equiv.Perm (ZMod p))
    (feat : ZMod p × ZMod p → Fin (2 * p) → ℝ)
    (hfeat : feat = fourierFeatureMap π)
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ c : ZMod p, ∑ j : Fin (2 * p),
      (spectralGDTrajectory feat
        (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
        (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) ≤ ε ∧
    spectralLoss feat
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (spectralGDTrajectory feat
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss feat
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (fun c j => (1 / (1 + wd)) * fourierTask1Readout π c j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred feat
        (spectralGDTrajectory feat
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred feat
        (spectralGDTrajectory feat
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x)) := by
  subst hfeat
  have hG := fourierFeatureMap_isSpectralProjGram π
  have hzeroP : ∀ c : ZMod p, fourierSymProj (fun _ : Fin (2 * p) => (0 : ℝ)) = fun _ => 0 := by
    intro _; funext i; unfold fourierSymProj; dsimp only; split_ifs <;> ring
  have hconv := spectral_gd_convergence_time hG (fourierTask1Readout_proj π)
    (fourierTask1Readout_realizes π) hwd hr0 hr1 hε (fun _ _ => 0) hzeroP t ht_eps
  have hcls : ∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred (fourierFeatureMap π)
        (spectralGDTrajectory (fourierFeatureMap π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (fourierFeatureMap π)
        (spectralGDTrajectory (fourierFeatureMap π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x) := by
    refine spectral_gd_zero_class_error_after_T hG (relabelTarget π) (fourierTask1Readout_proj π)
      (fourierTask1Readout_realizes π) hwd hr0 hr1 (B₀ := 1 / (1 + wd)) (by positivity)
      (fun _ _ => 0) ?_ t ?_
    · intro x c
      unfold spectralPred
      simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
      by_cases h : c = relabelTarget π x
      · simp only [h, ↓reduceIte, mul_one]
        rw [abs_of_nonneg (by positivity)]
      · simp only [h, ↓reduceIte, mul_zero, abs_zero]
        positivity
    · have harg : 2 * (1 / (1 + wd)) * (1 + wd) / 1 = 2 := by
        have hne : (1 : ℝ) + wd ≠ 0 := by linarith
        field_simp [hne]
      rwa [harg]
  exact ⟨hconv.1, hconv.2, hcls⟩

/-- Reusable Task-2 spectral GD convergence bridge for any architecture whose `2 * p`-dimensional
internal representation coincides identically with `fourierFeatureMap π_in`. -/
theorem fourier_backbone_gd_convergence_task2
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (feat : ZMod p × ZMod p → Fin (2 * p) → ℝ)
    (hfeat : feat = fourierFeatureMap π_in)
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ j : Fin (2 * p),
      (spectralGDTrajectory feat
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t y j -
        (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
    spectralLoss feat
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) wd
        (spectralGDTrajectory feat
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss feat
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) wd
        (fun y j => (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
      spectralPred feat
        (spectralGDTrajectory feat
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred feat
        (spectralGDTrajectory feat
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget π_in π_out x)) := by
  subst hfeat
  have hG := fourierFeatureMap_isSpectralProjGram π_in
  have hzeroP : ∀ y : ZMod q, fourierSymProj (fun _ : Fin (2 * p) => (0 : ℝ)) = fun _ => 0 := by
    intro _; funext i; unfold fourierSymProj; dsimp only; split_ifs <;> ring
  have hconv := spectral_gd_convergence_time hG (fourierTask2Readout_proj π_in π_out)
    (fourierTask2Readout_realizes π_in π_out) hwd hr0 hr1 hε (fun _ _ => 0) hzeroP t ht_eps
  have hcls : ∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
      spectralPred (fourierFeatureMap π_in)
        (spectralGDTrajectory (fourierFeatureMap π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (fourierFeatureMap π_in)
        (spectralGDTrajectory (fourierFeatureMap π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget π_in π_out x) := by
    refine spectral_gd_zero_class_error_after_T hG (relabelFoldedTarget π_in π_out)
      (fourierTask2Readout_proj π_in π_out) (fourierTask2Readout_realizes π_in π_out)
      hwd hr0 hr1 (B₀ := 1 / (1 + wd)) (by positivity) (fun _ _ => 0) ?_ t ?_
    · intro x y
      unfold spectralPred
      simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
      by_cases h : y = relabelFoldedTarget π_in π_out x
      · simp only [h, ↓reduceIte, mul_one]
        rw [abs_of_nonneg (by positivity)]
      · simp only [h, ↓reduceIte, mul_zero, abs_zero]
        positivity
    · have harg : 2 * (1 / (1 + wd)) * (1 + wd) / 1 = 2 := by
        have hne : (1 : ℝ) + wd ≠ 0 := by linarith
        field_simp [hne]
      rwa [harg]
  exact ⟨hconv.1, hconv.2, hcls⟩

end SharedBridge

/-! ## Section 1: Architecture 7 — Genuine `Real.exp` Softmax Transformer with RoPE (`SoftmaxTransformer`) -/

section SoftmaxTransformerSection

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Genuine normalized `Real.exp` softmax self-attention weight over 2 sequence positions `{0, 1}`
at inverse temperature `β`. -/
def softmaxAttnWeight (β : ℝ) (scores : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  Real.exp (β * scores j) / (Real.exp (β * scores 0) + Real.exp (β * scores 1))

/-- **Probability Simplex Theorem for `softmaxAttnWeight`:** for every inverse temperature `β` and
every score pair `scores : Fin 2 → ℝ`, both attention weights are strictly positive and sum to `1`. -/
theorem softmaxAttn_weights_prob (β : ℝ) (scores : Fin 2 → ℝ) :
    (∀ j : Fin 2, 0 < softmaxAttnWeight β scores j) ∧
    (∑ j : Fin 2, softmaxAttnWeight β scores j = 1) := by
  have hden_pos : 0 < Real.exp (β * scores 0) + Real.exp (β * scores 1) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  refine ⟨fun j => div_pos (Real.exp_pos _) hden_pos, ?_⟩
  rw [Fin.sum_univ_two]
  unfold softmaxAttnWeight
  rw [← add_div, div_self (ne_of_gt hden_pos)]

/-- **Quantitative Softmax Attention Concentration Law:** when target position `j` beats the other
position `other` by margin `Δ ≤ scores j - scores other` (`0 < β`),
1. `softmaxAttnWeight β scores j ≥ 1 / (1 + Real.exp (-β * Δ))`, and
2. for every `0 < ε`, `0 < Δ`, and `β ≥ Real.log (1 / ε) / Δ`,
   `softmaxAttnWeight β scores j ≥ 1 - ε`. -/
theorem softmaxAttn_sharp_concentration {β Δ : ℝ} (scores : Fin 2 → ℝ) {j other : Fin 2}
    (hne : j ≠ other) (hβ : 0 < β) (hgap : Δ ≤ scores j - scores other) :
    1 / (1 + Real.exp (-β * Δ)) ≤ softmaxAttnWeight β scores j ∧
    (∀ ε : ℝ, 0 < ε → 0 < Δ → Real.log (1 / ε) / Δ ≤ β →
      1 - ε ≤ softmaxAttnWeight β scores j) := by
  have hsum_eq : Real.exp (β * scores 0) + Real.exp (β * scores 1) =
      Real.exp (β * scores j) + Real.exp (β * scores other) := by
    fin_cases j <;> fin_cases other
    · exact absurd rfl hne
    · rfl
    · exact add_comm _ _
    · exact absurd rfl hne
  have hexp_j_pos : 0 < Real.exp (β * scores j) := Real.exp_pos _
  have hratio : Real.exp (β * scores other) / Real.exp (β * scores j) ≤ Real.exp (-β * Δ) := by
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hden_eq : softmaxAttnWeight β scores j =
      1 / (1 + Real.exp (β * scores other) / Real.exp (β * scores j)) := by
    unfold softmaxAttnWeight
    rw [hsum_eq]
    field_simp [ne_of_gt hexp_j_pos]
  have hlb : 1 / (1 + Real.exp (-β * Δ)) ≤ softmaxAttnWeight β scores j := by
    rw [hden_eq]
    have hpos1 : 0 < 1 + Real.exp (β * scores other) / Real.exp (β * scores j) := by positivity
    have hpos2 : 0 < 1 + Real.exp (-β * Δ) := by positivity
    rw [div_le_div_iff₀ hpos2 hpos1]
    linarith
  refine ⟨hlb, ?_⟩
  intro ε hε hΔ hβlog
  have hβΔ : Real.log (1 / ε) ≤ β * Δ := by
    have h1 := mul_le_mul_of_nonneg_right hβlog (le_of_lt hΔ)
    rwa [div_mul_cancel₀ _ (ne_of_gt hΔ)] at h1
  have hexp_le : Real.exp (-β * Δ) ≤ ε := by
    have h1 : -β * Δ ≤ Real.log ε := by
      have hlog : Real.log (1 / ε) = -Real.log ε := by
        rw [one_div, Real.log_inv]
      linarith
    calc Real.exp (-β * Δ) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr h1
      _ = ε := Real.exp_log hε
  have h1m : 1 - ε ≤ 1 / (1 + Real.exp (-β * Δ)) := by
    have hpos : 0 < 1 + Real.exp (-β * Δ) := by positivity
    rw [le_div_iff₀ hpos]
    have hnn : 0 ≤ Real.exp (-β * Δ) := le_of_lt (Real.exp_pos _)
    nlinarith
  exact le_trans h1m hlb

/-- Exact `2 × 2` Rotary Positional Embedding (RoPE) rotation matrix `R(θ)` acting on a pair. -/
def ropeRotate2D (θ : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun r => if r.val = 0 then Real.cos θ * v 0 - Real.sin θ * v 1
           else Real.sin θ * v 0 + Real.cos θ * v 1

/-- **RoPE Orthogonality & Relative-Position Inner-Product Theorem:**
`R(θ)` preserves Euclidean norm identically, satisfies the rotation group law
`R(θ₁) (R(θ₂) v) = R(θ₁ + θ₂) v`, and the RoPE query-key inner product depends ONLY on the
relative positional displacement `(j - i) * θ`. -/
theorem ropeRotate2D_orthogonal_and_relative (θ₁ θ₂ : ℝ) (u v : Fin 2 → ℝ) :
    ((ropeRotate2D θ₁ u 0) ^ 2 + (ropeRotate2D θ₁ u 1) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2) ∧
    (ropeRotate2D θ₁ (ropeRotate2D θ₂ u) = ropeRotate2D (θ₁ + θ₂) u) ∧
    (ropeRotate2D θ₁ u 0 * ropeRotate2D θ₂ v 0 + ropeRotate2D θ₁ u 1 * ropeRotate2D θ₂ v 1 =
      u 0 * ropeRotate2D (θ₂ - θ₁) v 0 + u 1 * ropeRotate2D (θ₂ - θ₁) v 1) := by
  have hsq1 := Real.cos_sq_add_sin_sq θ₁
  refine ⟨?_, ?_, ?_⟩
  · unfold ropeRotate2D
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    linear_combination ((u 0) ^ 2 + (u 1) ^ 2) * hsq1
  · funext r
    unfold ropeRotate2D
    fin_cases r
    · simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        Real.cos_add, Real.sin_add]
      ring
    · simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        Real.cos_add, Real.sin_add]
      ring
  · unfold ropeRotate2D
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      Real.cos_sub, Real.sin_sub]
    ring

/-- Apply block-`2 × 2` RoPE rotations `R(pos * angles k)` across the `k : Fin p` frequency pairs
of a `d`-dimensional vector (`2 * p ≤ d`, leaving tail coordinates unchanged). -/
def ropeApply {d : ℕ} (angles : Fin p → ℝ) (pos : Fin 2) (v : Fin d → ℝ) (t : Fin d) : ℝ :=
  if ht : 2 * (t.val / 2) + 1 < d ∧ t.val / 2 < p then
    let k : Fin p := ⟨t.val / 2, ht.2⟩
    let i0 : Fin d := ⟨2 * (t.val / 2), by omega⟩
    let i1 : Fin d := ⟨2 * (t.val / 2) + 1, ht.1⟩
    let θ := (pos.val : ℝ) * angles k
    if t.val % 2 = 0 then Real.cos θ * v i0 - Real.sin θ * v i1
    else Real.sin θ * v i0 + Real.cos θ * v i1
  else v t

/-- Genuine `Real.exp` Softmax Transformer with RoPE positional encoding and gated-FFN + residual
block over 2-token sequences `(a, b)`:
* Token embedding `E : ZMod p → Fin d → ℝ`
* Inverse temperature `β : ℝ` and RoPE frequencies `ropeAngles : Fin p → ℝ`
* Query/Key/Value projections `WQ, WK, WV : Fin d → Fin d → ℝ`
* Gated FFN (`W_gate, W_up : Fin d_ff → Fin d → ℝ`, `W_down : Fin d → Fin d_ff → ℝ`) +
  residual linear projection `W_res : Fin d → Fin d → ℝ`
* Linear unembedding `U : ZMod p → Fin d → ℝ`. -/
structure SoftmaxTransformer (p d d_ff : ℕ) [NeZero p] where
  E : ZMod p → Fin d → ℝ
  β : ℝ
  ropeAngles : Fin p → ℝ
  WQ : Fin d → Fin d → ℝ
  WK : Fin d → Fin d → ℝ
  WV : Fin d → Fin d → ℝ
  W_gate : Fin d_ff → Fin d → ℝ
  W_up : Fin d_ff → Fin d → ℝ
  W_down : Fin d → Fin d_ff → ℝ
  W_res : Fin d → Fin d → ℝ
  U : ZMod p → Fin d → ℝ

/-- Sequence of embedded tokens `[E a, E b]` for `SoftmaxTransformer`. -/
def smtSeq {d d_ff : ℕ} (θ : SoftmaxTransformer p d d_ff) (x : ZMod p × ZMod p)
    (pos : Fin 2) (t : Fin d) : ℝ :=
  if pos = 0 then θ.E x.1 t else θ.E x.2 t

/-- RoPE-rotated query vector at position `pos`. -/
def smtQuery {d d_ff : ℕ} (θ : SoftmaxTransformer p d d_ff) (x : ZMod p × ZMod p)
    (pos : Fin 2) : Fin d → ℝ :=
  ropeApply θ.ropeAngles pos (fun t => ∑ s : Fin d, θ.WQ t s * smtSeq θ x pos s)

/-- RoPE-rotated key vector at position `pos`. -/
def smtKey {d d_ff : ℕ} (θ : SoftmaxTransformer p d d_ff) (x : ZMod p × ZMod p)
    (pos : Fin 2) : Fin d → ℝ :=
  ropeApply θ.ropeAngles pos (fun t => ∑ s : Fin d, θ.WK t s * smtSeq θ x pos s)

/-- Value vector at position `pos`. -/
def smtValue {d d_ff : ℕ} (θ : SoftmaxTransformer p d d_ff) (x : ZMod p × ZMod p)
    (pos : Fin 2) (t : Fin d) : ℝ :=
  ∑ s : Fin d, θ.WV t s * smtSeq θ x pos s

/-- RoPE-rotated dot-product attention score between query position `0` and key position `j`. -/
def smtAttnScore {d d_ff : ℕ} (θ : SoftmaxTransformer p d d_ff) (x : ZMod p × ZMod p)
    (j : Fin 2) : ℝ :=
  ∑ t : Fin d, smtQuery θ x 0 t * smtKey θ x j t

/-- Softmax-attended representation at query position `0`:
`∑_{j : Fin 2} softmaxAttnWeight β (smtAttnScore θ x) j * smtValue θ x j`. -/
def smtAttnOut {d d_ff : ℕ} (θ : SoftmaxTransformer p d d_ff) (x : ZMod p × ZMod p)
    (t : Fin d) : ℝ :=
  ∑ j : Fin 2, softmaxAttnWeight θ.β (smtAttnScore θ x) j * smtValue θ x j t

/-- Gated FFN hidden activation on the softmax-attended representation. -/
def smtFFNHidden {d d_ff : ℕ} (θ : SoftmaxTransformer p d d_ff) (x : ZMod p × ZMod p)
    (j : Fin d_ff) : ℝ :=
  (∑ t : Fin d, θ.W_gate j t * smtAttnOut θ x t) *
    (∑ t : Fin d, θ.W_up j t * smtAttnOut θ x t)

/-- Post-FFN + residual Transformer hidden representation `Fin d → ℝ`. -/
def smtHidden {d d_ff : ℕ} (θ : SoftmaxTransformer p d d_ff) (x : ZMod p × ZMod p)
    (t : Fin d) : ℝ :=
  (∑ j : Fin d_ff, θ.W_down t j * smtFFNHidden θ x j) +
    (∑ s : Fin d, θ.W_res t s * smtAttnOut θ x s)

/-- Output logits of `SoftmaxTransformer`. -/
def smtLogits {d d_ff : ℕ} (θ : SoftmaxTransformer p d d_ff) (x : ZMod p × ZMod p)
    (c : ZMod p) : ℝ :=
  ∑ t : Fin d, θ.U c t * smtHidden θ x t

/-- Canonical `Objects.Architecture.RepFactorization` exposing the post-FFN Transformer hidden
representation. -/
def smtRepFactorization (p d d_ff : ℕ) [NeZero p] :
    RepFactorization (SoftmaxTransformer p d d_ff) (ZMod p × ZMod p) (Fin d → ℝ) (ZMod p → ℝ)
      smtLogits where
  featureMap θ x := smtHidden θ x
  head θ h c := ∑ t : Fin d, θ.U c t * h t
  factor_eq _ _ := rfl

/-- Explicit finite-temperature (`β = 1`, zero `β → ∞` limit!) `SoftmaxTransformer` of model
dimension `d = 2 * p` and FFN width `d_ff = 2 * p` computing `relabelTarget π` identically:
* `WQ = WK` project onto the DC frequency `k = 0` (`ropeAngles 0 = 0`), producing equal RoPE scores
  `score 0 = score 1 = 1` and balanced `Real.exp` softmax weights `(1/2, 1/2)`.
* Softmax attention averages the Fourier embeddings to
  `x_k = (cos α_k + cos β_k)/2`, `y_k = (sin α_k + sin β_k)/2`.
* The gated FFN computes `(x_k + y_k)(x_k - y_k) = x_k² - y_k²` and `x_k * y_k`, and the residual
  harmonic-doubling projection subtracts `(x_{2k mod p}, y_{2k mod p})` to produce the EXACT
  Fourier character `(cos(α_k + β_k), sin(α_k + β_k))` at every frequency `k : Fin p`! -/
def fourierSoftmaxTransformer (π : Equiv.Perm (ZMod p)) :
    SoftmaxTransformer p (2 * p) (2 * p) where
  E a t :=
    let qr := (pairIdxEquiv p).symm t
    if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a)
    else Real.sin (fourierAngle π qr.1 a)
  β := 1
  ropeAngles k := 2 * Real.pi * (k.val : ℝ) / (p : ℝ)
  WQ t s := if t.val = 0 ∧ s.val = 0 then 1 else 0
  WK t s := if t.val = 0 ∧ s.val = 0 then 1 else 0
  WV t s := if t = s then 1 else 0
  W_gate j t :=
    let kj := ((pairIdxEquiv p).symm j).1
    let rj := ((pairIdxEquiv p).symm j).2
    let kt := ((pairIdxEquiv p).symm t).1
    let rt := ((pairIdxEquiv p).symm t).2
    if kt = kj then
      if rj.val = 0 then 1
      else if rt.val = 0 then 1 else 0
    else 0
  W_up j t :=
    let kj := ((pairIdxEquiv p).symm j).1
    let rj := ((pairIdxEquiv p).symm j).2
    let kt := ((pairIdxEquiv p).symm t).1
    let rt := ((pairIdxEquiv p).symm t).2
    if kt = kj then
      if rj.val = 0 then (if rt.val = 0 then 1 else -1)
      else if rt.val = 1 then 1 else 0
    else 0
  W_down t j :=
    if t = j then
      if ((pairIdxEquiv p).symm t).2.val = 0 then 2 else 4
    else 0
  W_res t s :=
    let kt := ((pairIdxEquiv p).symm t).1
    let rt := ((pairIdxEquiv p).symm t).2
    let ks := ((pairIdxEquiv p).symm s).1
    let rs := ((pairIdxEquiv p).symm s).2
    if ks.val = (2 * kt.val) % p ∧ rs = rt then -1 else 0
  U c t :=
    let qr := (pairIdxEquiv p).symm t
    if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
    else Real.sin (fourierAngle π qr.1 c)

/-- **Exact Internal Fourier Representation of `SoftmaxTransformer` (`β = 1`):**
the post-FFN hidden representation `smtHidden (fourierSoftmaxTransformer π)` equals
`fourierFeatureMap π` identically on all `p²` inputs! -/
theorem softmaxTransformer_internal_fourier_rep (π : Equiv.Perm (ZMod p)) :
    smtHidden (fourierSoftmaxTransformer π) = fourierFeatureMap π := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let θ := fourierSoftmaxTransformer π
  funext x t
  rcases x with ⟨a, b⟩
  -- Step 1: Balanced finite-temperature softmax weights = (1/2, 1/2)
  have hscore_eq : ∀ j : Fin 2, smtAttnScore θ (a, b) j = 1 := by
    intro j
    have h0_symm : (pairIdxEquiv p).symm (0 : Fin (2 * p)) = (0, 0) := by
      ext <;> simp [pairIdxEquiv]
    have hq_val : ∀ s : Fin (2 * p),
        (∑ u : Fin (2 * p), θ.WQ s u * smtSeq θ (a, b) 0 u) = if s = 0 then 1 else 0 := by
      intro s
      by_cases hs : s = 0
      · subst hs
        have hpt : ∀ u : Fin (2 * p), θ.WQ 0 u * smtSeq θ (a, b) 0 u =
            if u = 0 then smtSeq θ (a, b) 0 0 else 0 := by
          intro u
          by_cases hu : u = 0
          · subst hu; simp [θ, fourierSoftmaxTransformer]
          · simp [θ, fourierSoftmaxTransformer, hu]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp [smtSeq, θ, fourierSoftmaxTransformer, h0_symm, fourierAngle_zero_fin]
      · simp [θ, fourierSoftmaxTransformer, hs]
    have hk_val : ∀ s : Fin (2 * p),
        (∑ u : Fin (2 * p), θ.WK s u * smtSeq θ (a, b) j u) = if s = 0 then 1 else 0 := by
      intro s
      by_cases hs : s = 0
      · subst hs
        have hpt : ∀ u : Fin (2 * p), θ.WK 0 u * smtSeq θ (a, b) j u =
            if u = 0 then smtSeq θ (a, b) j 0 else 0 := by
          intro u
          by_cases hu : u = 0
          · subst hu; simp [θ, fourierSoftmaxTransformer]
          · simp [θ, fourierSoftmaxTransformer, hu]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        fin_cases j <;> simp [smtSeq, θ, fourierSoftmaxTransformer, h0_symm, fourierAngle_zero_fin]
      · simp [θ, fourierSoftmaxTransformer, hs]
    have hq_rope : ∀ s : Fin (2 * p), smtQuery θ (a, b) 0 s = if s = 0 then 1 else 0 := by
      intro s
      unfold smtQuery ropeApply
      simp_rw [hq_val]
      have hcond : 2 * (s.val / 2) + 1 < 2 * p ∧ s.val / 2 < p := by omega
      simp only [hcond, Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero,
        Real.sin_zero, one_mul, sub_zero, zero_add]
      by_cases hs : s = 0
      · subst hs; simp
      · have hval_ne : s.val ≠ 0 := fun h => hs (Fin.ext h)
        have h1 : s.val / 2 ≠ 0 ∨ s.val % 2 ≠ 0 := by omega
        rcases h1 with hdiv | hmod
        · have hne0 : (⟨2 * (s.val / 2), by omega⟩ : Fin (2 * p)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne1 : (⟨2 * (s.val / 2) + 1, hcond.1⟩ : Fin (2 * p)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          by_cases hm : s.val % 2 = 0 <;> simp [hs, hm, hne0, hne1]
        · have hne1 : (⟨2 * (s.val / 2) + 1, hcond.1⟩ : Fin (2 * p)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hs, hmod, hne1]
    have hk_rope : ∀ s : Fin (2 * p), smtKey θ (a, b) j s = if s = 0 then 1 else 0 := by
      intro s
      unfold smtKey ropeApply
      simp_rw [hk_val]
      have hcond : 2 * (s.val / 2) + 1 < 2 * p ∧ s.val / 2 < p := by omega
      simp only [hcond]
      have hangle0 : θ.ropeAngles (0 : Fin p) = 0 := by simp [θ, fourierSoftmaxTransformer]
      by_cases hs : s = 0
      · subst hs
        have h00 : (⟨(0 : ℕ) / 2, hcond.2⟩ : Fin p) = 0 := Fin.ext rfl
        have hi1 : (⟨2 * ((0 : ℕ) / 2) + 1, hcond.1⟩ : Fin (2 * p)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [h00, hi1, hangle0]
      · have hval_ne : s.val ≠ 0 := fun h => hs (Fin.ext h)
        by_cases hdiv0 : s.val / 2 = 0
        · have hmod1 : s.val % 2 = 1 := by omega
          have h00 : (⟨s.val / 2, hcond.2⟩ : Fin p) = 0 := Fin.ext hdiv0
          have hi0 : (⟨2 * (s.val / 2), by omega⟩ : Fin (2 * p)) = 0 := Fin.ext (by simp [hdiv0])
          have hi1 : (⟨2 * (s.val / 2) + 1, hcond.1⟩ : Fin (2 * p)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hs, hmod1, h00, hi0, hi1, hangle0]
        · have hne0 : (⟨2 * (s.val / 2), by omega⟩ : Fin (2 * p)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne1 : (⟨2 * (s.val / 2) + 1, hcond.1⟩ : Fin (2 * p)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          by_cases hm : s.val % 2 = 0 <;> simp [hs, hm, hne0, hne1]
    unfold smtAttnScore
    simp_rw [hq_rope, hk_rope]
    have hpt : ∀ s : Fin (2 * p),
        (if s = 0 then (1 : ℝ) else 0) * (if s = 0 then 1 else 0) =
          if s = 0 then 1 else 0 := by
      intro s; by_cases hs : s = 0 <;> simp [hs]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hw_half : ∀ j : Fin 2, softmaxAttnWeight θ.β (smtAttnScore θ (a, b)) j = 1 / 2 := by
    intro j
    unfold softmaxAttnWeight
    rw [hscore_eq j, hscore_eq 0, hscore_eq 1]
    have hexp_ne : Real.exp (θ.β * 1) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hexp_ne]
    ring
  -- Step 2: Softmax-attended embedding average `(E a + E b) / 2`
  have hval_eq : ∀ (j : Fin 2) (s : Fin (2 * p)), smtValue θ (a, b) j s = smtSeq θ (a, b) j s := by
    intro j s
    unfold smtValue
    have hpt : ∀ u : Fin (2 * p), θ.WV s u * smtSeq θ (a, b) j u =
        if u = s then smtSeq θ (a, b) j s else 0 := by
      intro u
      by_cases hu : u = s
      · subst hu; simp [θ, fourierSoftmaxTransformer]
      · have hne : s ≠ u := Ne.symm hu
        simp [θ, fourierSoftmaxTransformer, hu, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let xk : Fin p → ℝ := fun k => (Real.cos (fourierAngle π k a) + Real.cos (fourierAngle π k b)) / 2
  let yk : Fin p → ℝ := fun k => (Real.sin (fourierAngle π k a) + Real.sin (fourierAngle π k b)) / 2
  have hattn_pair : ∀ (k : Fin p) (r : Fin 2),
      smtAttnOut θ (a, b) (pairIdxEquiv p (k, r)) = if r.val = 0 then xk k else yk k := by
    intro k r
    unfold smtAttnOut
    rw [Fin.sum_univ_two, hw_half 0, hw_half 1, hval_eq 0, hval_eq 1]
    fin_cases r <;> simp [smtSeq, θ, fourierSoftmaxTransformer, xk, yk] <;> ring
  -- Step 3: Gated FFN computes `x_k² - y_k²` and `x_k * y_k`
  have hffn : ∀ (k : Fin p) (r : Fin 2),
      smtFFNHidden θ (a, b) (pairIdxEquiv p (k, r)) =
        if r.val = 0 then (xk k) ^ 2 - (yk k) ^ 2 else xk k * yk k := by
    intro k r
    unfold smtFFNHidden
    have hgate : (∑ s : Fin (2 * p), θ.W_gate (pairIdxEquiv p (k, r)) s * smtAttnOut θ (a, b) s) =
        if r.val = 0 then xk k + yk k else xk k := by
      rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
      have hpt : ∀ k' : Fin p,
          (∑ r' : Fin 2, θ.W_gate (pairIdxEquiv p (k, r)) (pairIdxEquiv p (k', r')) *
            smtAttnOut θ (a, b) (pairIdxEquiv p (k', r'))) =
          if k' = k then (if r.val = 0 then xk k + yk k else xk k) else 0 := by
        intro k'
        rw [Fin.sum_univ_two, hattn_pair k' 0, hattn_pair k' 1]
        by_cases hk : k' = k
        · subst hk; fin_cases r <;> simp [θ, fourierSoftmaxTransformer]
        · simp [θ, fourierSoftmaxTransformer, hk]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hup : (∑ s : Fin (2 * p), θ.W_up (pairIdxEquiv p (k, r)) s * smtAttnOut θ (a, b) s) =
        if r.val = 0 then xk k - yk k else yk k := by
      rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
      have hpt : ∀ k' : Fin p,
          (∑ r' : Fin 2, θ.W_up (pairIdxEquiv p (k, r)) (pairIdxEquiv p (k', r')) *
            smtAttnOut θ (a, b) (pairIdxEquiv p (k', r'))) =
          if k' = k then (if r.val = 0 then xk k - yk k else yk k) else 0 := by
        intro k'
        rw [Fin.sum_univ_two, hattn_pair k' 0, hattn_pair k' 1]
        by_cases hk : k' = k
        · subst hk
          fin_cases r
          · simp [θ, fourierSoftmaxTransformer]; ring
          · simp [θ, fourierSoftmaxTransformer]
        · simp [θ, fourierSoftmaxTransformer, hk]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hgate, hup]
    fin_cases r
    · simp; ring
    · simp
  -- Step 4: Combine `W_down * FFN + W_res * AttnOut` via harmonic doubling
  obtain ⟨⟨k, r⟩, rfl⟩ : ∃ qr, t = pairIdxEquiv p qr :=
    ⟨(pairIdxEquiv p).symm t, ((pairIdxEquiv p).apply_symm_apply t).symm⟩
  unfold smtHidden
  have hdown :
      (∑ j : Fin (2 * p), θ.W_down (pairIdxEquiv p (k, r)) j * smtFFNHidden θ (a, b) j) =
      if r.val = 0 then 2 * ((xk k) ^ 2 - (yk k) ^ 2) else 4 * (xk k * yk k) := by
    have hpt : ∀ j : Fin (2 * p), θ.W_down (pairIdxEquiv p (k, r)) j * smtFFNHidden θ (a, b) j =
        if j = pairIdxEquiv p (k, r) then
          (if r.val = 0 then 2 else 4) * smtFFNHidden θ (a, b) (pairIdxEquiv p (k, r))
        else 0 := by
      intro j
      by_cases hj : j = pairIdxEquiv p (k, r)
      · subst hj; simp [θ, fourierSoftmaxTransformer]
      · have hne : pairIdxEquiv p (k, r) ≠ j := Ne.symm hj
        simp [θ, fourierSoftmaxTransformer, hj, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hffn k r]
    fin_cases r <;> simp
  let k2 : Fin p := ⟨(2 * k.val) % p, Nat.mod_lt _ hp_pos⟩
  have hres :
      (∑ s : Fin (2 * p), θ.W_res (pairIdxEquiv p (k, r)) s * smtAttnOut θ (a, b) s) =
      if r.val = 0 then -xk k2 else -yk k2 := by
    have hpt : ∀ s : Fin (2 * p), θ.W_res (pairIdxEquiv p (k, r)) s * smtAttnOut θ (a, b) s =
        if s = pairIdxEquiv p (k2, r) then -smtAttnOut θ (a, b) (pairIdxEquiv p (k2, r)) else 0 := by
      intro s
      by_cases hs : s = pairIdxEquiv p (k2, r)
      · subst hs; simp [θ, fourierSoftmaxTransformer, k2]
      · have hne : ¬ (((pairIdxEquiv p).symm s).1.val = (2 * k.val) % p ∧
            ((pairIdxEquiv p).symm s).2 = r) := by
          rintro ⟨h1, h2⟩
          apply hs
          apply (pairIdxEquiv p).symm.injective
          rw [Equiv.symm_apply_apply]
          exact Prod.ext (Fin.ext h1) h2
        simp [θ, fourierSoftmaxTransformer, hs, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hattn_pair k2 r]
    fin_cases r <;> simp
  rw [hdown, hres]
  unfold fourierFeatureMap
  simp only [Equiv.symm_apply_apply]
  fin_cases r
  · simp only [↓reduceIte]
    dsimp only [xk, yk, k2]
    rw [← cos_two_mul_fourierAngle π k a, ← cos_two_mul_fourierAngle π k b,
      Real.cos_two_mul', Real.cos_two_mul', Real.cos_add]
    ring
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    dsimp only [xk, yk, k2]
    rw [← sin_two_mul_fourierAngle π k a, ← sin_two_mul_fourierAngle π k b,
      Real.sin_two_mul, Real.sin_two_mul, Real.sin_add]
    ring

/-- **Exact Task-1 Expressivity of `SoftmaxTransformer` (`β = 1`, RoPE + Softmax Attention + FFN):**
computes exact scaled one-hot logits `if c = relabelTarget π (a, b) then p else 0` on ALL `p²`
inputs. -/
theorem softmaxTransformer_exact_task1 (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    smtLogits (fourierSoftmaxTransformer π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  unfold smtLogits
  have hrep := congrFun (softmaxTransformer_internal_fourier_rep π) (a, b)
  rw [hrep, ← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  have hpair : ∀ k : Fin p,
      (∑ r : Fin 2, (fourierSoftmaxTransformer π).U c (pairIdxEquiv p (k, r)) *
        fourierFeatureMap π (a, b) (pairIdxEquiv p (k, r))) =
      Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
    intro k
    rw [Fin.sum_univ_two]
    simp only [fourierSoftmaxTransformer, fourierFeatureMap, Equiv.symm_apply_apply,
      Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    rw [Real.cos_sub]
    ring
  simp_rw [hpair]
  exact sum_cos_fourierAngle_sub π a b c

/-- **Exact Task-2 Expressivity of `SoftmaxTransformer` (`foldModHead` composition):**
computes exact scaled one-hot logits `if y = relabelFoldedTarget π_in π_out (a, b) then p else 0`
on ALL `p²` inputs for EVERY `q < p` (and indeed all `p, q ≥ 1`). -/
theorem softmaxTransformer_exact_task2 (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (smtLogits (fourierSoftmaxTransformer π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0 := by
  rw [← relabelFoldTarget_eq_relabelFoldedTarget]
  exact compose_exact_logits_with_foldMod π_in π_out
    (smtLogits (fourierSoftmaxTransformer π_in)) (p : ℝ)
    (softmaxTransformer_exact_task1 π_in) a b y

/-- Multi-resource `CostVector` for `SoftmaxTransformer p d d_ff`:
`E` (`p * d`), `WQ, WK, WV, W_res` (`4 * d * d`), `W_gate, W_up, W_down` (`3 * d * d_ff`),
`U` (`p * d`), `ropeAngles` (`p`), `β` (`1`). -/
def softmaxTransformerCost (p d d_ff : ℕ) : CostVector :=
  CostVector.dense
    (2 * p * d + 4 * d * d + 3 * d * d_ff + p + 1 : ℕ)
    (6 * d * d + 4 * d + 6 * d * d_ff + d_ff + 2 * d * d + 2 * p * d : ℕ)
    (2 * p * d + 4 * d * d + 3 * d * d_ff + p + 1 + 3 * d + d_ff : ℕ)
    (3 : ℕ) 0

/-- Exact `O(p²)` parameter scaling (`32 * p² + p + 1`) and exact forward evaluation of
`fourierSoftmaxTransformer π`. -/
theorem softmaxTransformer_cost (π : Equiv.Perm (ZMod p)) :
    (softmaxTransformerCost p (2 * p) (2 * p)).params = ((32 * p * p + p + 1 : ℕ) : ℝ≥0∞) ∧
    (softmaxTransformerCost p (2 * p) (2 * p)).latency = (3 : ℝ≥0∞) ∧
    smtLogits (fourierSoftmaxTransformer π) (π 0, π 0) (π 0) = (p : ℝ) := by
  refine ⟨?_, rfl, ?_⟩
  · unfold softmaxTransformerCost CostVector.dense; dsimp only; congr 1; ring
  · rw [softmaxTransformer_exact_task1, relabelTarget_zero_left]; simp

/-- **Capacity Lower Bound for `SoftmaxTransformer` (`p ≤ d`):** any `SoftmaxTransformer p d d_ff`
realizing exact scaled one-hot logits on `relabelTarget π` must have model dimension `p ≤ d`. -/
theorem softmaxTransformer_dim_lower_bound {d d_ff : ℕ} (π : Equiv.Perm (ZMod p))
    (θ : SoftmaxTransformer p d d_ff) (α : ℝ) (hα : α ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      smtLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else 0) :
    p ≤ d :=
  linear_readout_width_lower_bound_oneHot π θ.U (smtHidden θ) α hα hexact

/-- **Task-1 Multi-Step Spectral GD Convergence for `SoftmaxTransformer`:**
trains the linear unembedding head on the frozen `π`-aligned `smtHidden` Fourier backbone to
`ε`-accuracy and exact zero 0-1 classification error on ALL `p²` inputs. -/
theorem softmaxTransformer_gd_convergence_task1 (π : Equiv.Perm (ZMod p))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ c : ZMod p, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (smtHidden (fourierSoftmaxTransformer π))
        (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
        (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) ≤ ε ∧
    spectralLoss (smtHidden (fourierSoftmaxTransformer π))
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (spectralGDTrajectory (smtHidden (fourierSoftmaxTransformer π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss (smtHidden (fourierSoftmaxTransformer π))
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (fun c j => (1 / (1 + wd)) * fourierTask1Readout π c j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred (smtHidden (fourierSoftmaxTransformer π))
        (spectralGDTrajectory (smtHidden (fourierSoftmaxTransformer π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (smtHidden (fourierSoftmaxTransformer π))
        (spectralGDTrajectory (smtHidden (fourierSoftmaxTransformer π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x)) :=
  fourier_backbone_gd_convergence_task1 π (smtHidden (fourierSoftmaxTransformer π))
    (softmaxTransformer_internal_fourier_rep π) hwd hr0 hr1 hε t ht_eps ht_cls

/-- **Task-2 Multi-Step Spectral GD Convergence for `SoftmaxTransformer`:**
trains the Task-2 readout head on the frozen `smtHidden` Fourier backbone to `ε`-accuracy and
exact zero 0-1 classification error on ALL `p²` inputs for `relabelFoldedTarget π_in π_out`. -/
theorem softmaxTransformer_gd_convergence_task2
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (smtHidden (fourierSoftmaxTransformer π_in))
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t y j -
        (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
    spectralLoss (smtHidden (fourierSoftmaxTransformer π_in))
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) wd
        (spectralGDTrajectory (smtHidden (fourierSoftmaxTransformer π_in))
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss (smtHidden (fourierSoftmaxTransformer π_in))
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) wd
        (fun y j => (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
      spectralPred (smtHidden (fourierSoftmaxTransformer π_in))
        (spectralGDTrajectory (smtHidden (fourierSoftmaxTransformer π_in))
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (smtHidden (fourierSoftmaxTransformer π_in))
        (spectralGDTrajectory (smtHidden (fourierSoftmaxTransformer π_in))
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget π_in π_out x)) :=
  fourier_backbone_gd_convergence_task2 π_in π_out (smtHidden (fourierSoftmaxTransformer π_in))
    (softmaxTransformer_internal_fourier_rep π_in) hwd hr0 hr1 hε t ht_eps ht_cls

end SoftmaxTransformerSection

/-! ## Section 2: Architecture 8 — Gated-MLP / GLU & SwiGLU (`GLUNet` & `SwiGLUNet`) -/

section GLUSection

variable {p q m : ℕ} [NeZero p] [NeZero q]

/-- Bilinear Gated Linear Unit network (`GLUNet p m`, LLaMA / PaLM / Gemma bilinear FFN):
`h_j(a, b) = (W_gate j a) * (W_up j b)`, `logits_c(a, b) = ∑ j, U c j * h_j(a, b)`. -/
structure GLUNet (p m : ℕ) [NeZero p] where
  W_gate : Fin m → ZMod p → ℝ
  W_up : Fin m → ZMod p → ℝ
  U : ZMod p → Fin m → ℝ

/-- Hidden post-activation of unit `j` in a `GLUNet p m`. -/
def gluHidden (θ : GLUNet p m) (x : ZMod p × ZMod p) (j : Fin m) : ℝ :=
  θ.W_gate j x.1 * θ.W_up j x.2

/-- Output logits of a `GLUNet p m`. -/
def gluLogits (θ : GLUNet p m) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ j : Fin m, θ.U c j * gluHidden θ x j

/-- Canonical `Objects.Architecture.RepFactorization` exposing `gluHidden`. -/
def gluRepFactorization (p m : ℕ) [NeZero p] :
    RepFactorization (GLUNet p m) (ZMod p × ZMod p) (Fin m → ℝ) (ZMod p → ℝ) gluLogits where
  featureMap θ x := gluHidden θ x
  head θ h c := ∑ j : Fin m, θ.U c j * h j
  factor_eq _ _ := rfl

/-- Exact width-`2 * p` Fourier `GLUNet` exploiting conjugate-frequency pairing `{k, -k mod p}`:
* Frequencies with `2 * k ≤ p` store `(cos α_k cos β_k, sin α_k sin β_k)`, whose difference is
  `cos(α_k + β_k)`.
* Conjugate frequencies `2 * k > p` store `(sin α_k cos β_k, cos α_k sin β_k)`, whose sum is
  `sin(α_k + β_k)`.
Achieves exact indicator logits at width `2 * p` — **strictly half** `QuadMLP`'s `4 * p` width! -/
def fourierGLUNet (π : Equiv.Perm (ZMod p)) : GLUNet p (2 * p) where
  W_gate j a :=
    let qr := (pairIdxEquiv p).symm j
    if 2 * qr.1.val ≤ p then
      if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a)
      else Real.sin (fourierAngle π qr.1 a)
    else
      if qr.2.val = 0 then Real.sin (fourierAngle π qr.1 a)
      else Real.cos (fourierAngle π qr.1 a)
  W_up j b :=
    let qr := (pairIdxEquiv p).symm j
    if 2 * qr.1.val ≤ p then
      if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 b)
      else Real.sin (fourierAngle π qr.1 b)
    else
      if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 b)
      else Real.sin (fourierAngle π qr.1 b)
  U c j :=
    let qr := (pairIdxEquiv p).symm j
    if qr.1.val = 0 ∨ 2 * qr.1.val = p then
      if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
      else -Real.cos (fourierAngle π qr.1 c)
    else if 2 * qr.1.val < p then
      if qr.2.val = 0 then 2 * Real.cos (fourierAngle π qr.1 c)
      else -2 * Real.cos (fourierAngle π qr.1 c)
    else
      2 * Real.sin (fourierAngle π qr.1 c)

/-- Helper: at a self-conjugate frequency (`k = 0` or `2 * k = p`), `sin (fourierAngle π k s) = 0`. -/
private theorem sin_fourierAngle_self_conj (π : Equiv.Perm (ZMod p)) (k : Fin p)
    (hk : k.val = 0 ∨ 2 * k.val = p) (s : ZMod p) :
    Real.sin (fourierAngle π k s) = 0 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rcases hk with h0 | hhalf
  · have hkeq : k = ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩ := Fin.ext h0
    rw [hkeq, fourierAngle_freq_zero, Real.sin_zero]
  · have harg : fourierAngle π k s = (((π.symm s).val : ℤ) : ℝ) * Real.pi := by
      unfold fourierAngle
      have h2k : (2 : ℝ) * (k.val : ℝ) = (p : ℝ) := by exact_mod_cast hhalf
      push_cast
      calc 2 * Real.pi * (k.val : ℝ) * ((π.symm s).val : ℝ) / (p : ℝ)
          = ((2 : ℝ) * (k.val : ℝ)) * (((π.symm s).val : ℝ) * Real.pi) / (p : ℝ) := by ring
        _ = (p : ℝ) * (((π.symm s).val : ℝ) * Real.pi) / (p : ℝ) := by rw [h2k]
        _ = ((π.symm s).val : ℝ) * Real.pi := mul_div_cancel_left₀ _ hp_ne
    rw [harg]
    exact Real.sin_int_mul_pi _

/-- Extracted `2 * p`-dimensional Fourier feature vector linearly recovered from `gluHidden`. -/
def gluFourierFeatures (π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) (i : Fin (2 * p)) : ℝ :=
  let qr := (pairIdxEquiv p).symm i
  let k := qr.1
  if qr.2.val = 0 then
    if 2 * k.val ≤ p then
      gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k, 0)) -
        gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k, 1))
    else
      gluHidden (fourierGLUNet π) x (pairIdxEquiv p (negFin k, 0)) -
        gluHidden (fourierGLUNet π) x (pairIdxEquiv p (negFin k, 1))
  else
    if k.val = 0 ∨ 2 * k.val = p then 0
    else if 2 * k.val < p then
      -(gluHidden (fourierGLUNet π) x (pairIdxEquiv p (negFin k, 0)) +
          gluHidden (fourierGLUNet π) x (pairIdxEquiv p (negFin k, 1)))
    else
      gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k, 0)) +
        gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k, 1))

/-- **Exact Internal Fourier Representation Theorem for `GLUNet` (`m = 2 * p`):**
every coordinate of `fourierFeatureMap π` is an exact linear combination of the `2 * p` GLU hidden
activations! -/
theorem gluNet_internal_fourier_rep (π : Equiv.Perm (ZMod p)) :
    gluFourierFeatures π = fourierFeatureMap π := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  funext x i
  rcases x with ⟨a, b⟩
  obtain ⟨⟨k, r⟩, rfl⟩ : ∃ qr, i = pairIdxEquiv p qr :=
    ⟨(pairIdxEquiv p).symm i, ((pairIdxEquiv p).apply_symm_apply i).symm⟩
  have hcos_le : ∀ k' : Fin p, 2 * k'.val ≤ p →
      gluHidden (fourierGLUNet π) (a, b) (pairIdxEquiv p (k', 0)) -
        gluHidden (fourierGLUNet π) (a, b) (pairIdxEquiv p (k', 1)) =
      Real.cos (fourierAngle π k' a + fourierAngle π k' b) := by
    intro k' hk'
    unfold gluHidden fourierGLUNet
    simp only [Equiv.symm_apply_apply, hk', ↓reduceIte, Fin.val_zero, Fin.val_one,
      show (1 : ℕ) ≠ 0 by decide]
    rw [Real.cos_add]
  have hsin_gt : ∀ k' : Fin p, p < 2 * k'.val →
      gluHidden (fourierGLUNet π) (a, b) (pairIdxEquiv p (k', 0)) +
        gluHidden (fourierGLUNet π) (a, b) (pairIdxEquiv p (k', 1)) =
      Real.sin (fourierAngle π k' a + fourierAngle π k' b) := by
    intro k' hk'
    have hnot : ¬ (2 * k'.val ≤ p) := by omega
    unfold gluHidden fourierGLUNet
    simp only [Equiv.symm_apply_apply, hnot, ↓reduceIte, Fin.val_zero, Fin.val_one,
      show (1 : ℕ) ≠ 0 by decide]
    rw [Real.sin_add]
  unfold gluFourierFeatures fourierFeatureMap
  simp only [Equiv.symm_apply_apply]
  fin_cases r
  · simp only [↓reduceIte]
    by_cases hk : 2 * k.val ≤ p
    · simp only [hk, ↓reduceIte]; exact hcos_le k hk
    · simp only [hk, ↓reduceIte]
      have hneg_val : (negFin k).val = p - k.val := by
        dsimp only [negFin]
        have hlt : k.val < p := k.isLt
        exact Nat.mod_eq_of_lt (by omega)
      have hneg_le : 2 * (negFin k).val ≤ p := by omega
      rw [hcos_le (negFin k) hneg_le, ← cos_fourierAngle_relabelTarget,
        cos_fourierAngle_negFin, cos_fourierAngle_relabelTarget]
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    by_cases hsc : k.val = 0 ∨ 2 * k.val = p
    · simp only [hsc, ↓reduceIte]
      rw [← sin_fourierAngle_relabelTarget, sin_fourierAngle_self_conj π k hsc]
    · simp only [hsc, ↓reduceIte]
      by_cases hlt : 2 * k.val < p
      · simp only [hlt, ↓reduceIte]
        have hk0 : k.val ≠ 0 := fun h => hsc (Or.inl h)
        have hneg_val : (negFin k).val = p - k.val := by
          dsimp only [negFin]
          have hltp : k.val < p := k.isLt
          exact Nat.mod_eq_of_lt (by omega)
        have hneg_gt : p < 2 * (negFin k).val := by omega
        rw [hsin_gt (negFin k) hneg_gt, ← sin_fourierAngle_relabelTarget,
          sin_fourierAngle_negFin, sin_fourierAngle_relabelTarget, neg_neg]
      · simp only [hlt, ↓reduceIte]
        have hgt : p < 2 * k.val := by
          have hne : 2 * k.val ≠ p := fun h => hsc (Or.inr h)
          omega
        exact hsin_gt k hgt

/-- **Exact Task-1 Expressivity of `GLUNet` at width ONLY `2 * p`:**
computes exact indicator logits `if c = relabelTarget π (a, b) then p else 0` across all `p²`
inputs with strictly half the hidden width of `QuadMLP`! -/
theorem gluNet_exact_task1 (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    gluLogits (fourierGLUNet π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  unfold gluLogits
  rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  let term : Fin p → ℝ := fun k =>
    ∑ r : Fin 2, (fourierGLUNet π).U c (pairIdxEquiv p (k, r)) *
      gluHidden (fourierGLUNet π) (a, b) (pairIdxEquiv p (k, r))
  change ∑ k : Fin p, term k = _
  have hterm_val : ∀ k : Fin p,
      term k =
        if k.val = 0 ∨ 2 * k.val = p then
          Real.cos (fourierAngle π k c) * Real.cos (fourierAngle π k a + fourierAngle π k b)
        else if 2 * k.val < p then
          2 * Real.cos (fourierAngle π k c) * Real.cos (fourierAngle π k a + fourierAngle π k b)
        else
          2 * Real.sin (fourierAngle π k c) * Real.sin (fourierAngle π k a + fourierAngle π k b) := by
    intro k
    dsimp only [term]
    rw [Fin.sum_univ_two]
    unfold gluHidden fourierGLUNet
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    by_cases hsc : k.val = 0 ∨ 2 * k.val = p
    · have hle : 2 * k.val ≤ p := by rcases hsc with h | h <;> omega
      simp only [hsc, hle, ↓reduceIte, Real.cos_add]
      ring
    · simp only [hsc, ↓reduceIte]
      by_cases hlt : 2 * k.val < p
      · have hle : 2 * k.val ≤ p := le_of_lt hlt
        simp only [hlt, hle, ↓reduceIte, Real.cos_add]
        ring
      · have hnot : ¬ (2 * k.val ≤ p) := by
          have hne : 2 * k.val ≠ p := fun h => hsc (Or.inr h)
          omega
        simp only [hlt, hnot, ↓reduceIte, Real.sin_add]
        ring
  have hpair_sym : ∀ k : Fin p,
      term k + term (negFin k) =
        2 * Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
    intro k
    rw [hterm_val k, hterm_val (negFin k)]
    by_cases hsc : k.val = 0 ∨ 2 * k.val = p
    · have hneg_eq : negFin k = k := by
        ext; dsimp only [negFin]
        rcases hsc with h0 | hh
        · simp [h0]
        · have hsub : p - k.val = k.val := by omega
          rw [hsub, Nat.mod_eq_of_lt k.isLt]
      rw [hneg_eq]
      simp only [hsc, ↓reduceIte]
      have hsin0 : Real.sin (fourierAngle π k c) = 0 := sin_fourierAngle_self_conj π k hsc c
      rw [Real.cos_sub, hsin0]
      ring
    · have hk0 : k.val ≠ 0 := fun h => hsc (Or.inl h)
      have hneg_val : (negFin k).val = p - k.val := by
        dsimp only [negFin]
        have hltp : k.val < p := k.isLt
        exact Nat.mod_eq_of_lt (by omega)
      have hneg_not_sc : ¬ ((negFin k).val = 0 ∨ 2 * (negFin k).val = p) := by
        have hltp : k.val < p := k.isLt
        have hne : 2 * k.val ≠ p := fun h => hsc (Or.inr h)
        omega
      have hcos_neg : Real.cos (fourierAngle π (negFin k) a + fourierAngle π (negFin k) b) =
          Real.cos (fourierAngle π k a + fourierAngle π k b) := by
        rw [← cos_fourierAngle_relabelTarget, cos_fourierAngle_negFin, cos_fourierAngle_relabelTarget]
      have hsin_neg : Real.sin (fourierAngle π (negFin k) a + fourierAngle π (negFin k) b) =
          -Real.sin (fourierAngle π k a + fourierAngle π k b) := by
        rw [← sin_fourierAngle_relabelTarget, sin_fourierAngle_negFin, sin_fourierAngle_relabelTarget]
      by_cases hlt : 2 * k.val < p
      · have hneg_not_lt : ¬ (2 * (negFin k).val < p) := by omega
        simp only [hsc, hneg_not_sc, hlt, hneg_not_lt, ↓reduceIte, sin_fourierAngle_negFin, hsin_neg,
          Real.cos_sub]
        ring
      · have hneg_lt : 2 * (negFin k).val < p := by
          have hne : 2 * k.val ≠ p := fun h => hsc (Or.inr h)
          omega
        simp only [hsc, hneg_not_sc, hlt, hneg_lt, ↓reduceIte, cos_fourierAngle_negFin, hcos_neg,
          Real.cos_sub]
        ring
  let eNeg : Fin p ≃ Fin p :=
    { toFun := negFin, invFun := negFin, left_inv := negFin_negFin, right_inv := negFin_negFin }
  have hsum_neg : (∑ k : Fin p, term (negFin k)) = ∑ k : Fin p, term k :=
    Equiv.sum_comp eNeg term
  have h2sum : 2 * (∑ k : Fin p, term k) =
      2 * ∑ k : Fin p, Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
    calc 2 * (∑ k : Fin p, term k)
        = (∑ k : Fin p, term k) + (∑ k : Fin p, term (negFin k)) := by rw [hsum_neg]; ring
      _ = ∑ k : Fin p, (term k + term (negFin k)) := (Finset.sum_add_distrib).symm
      _ = ∑ k : Fin p, 2 * Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) :=
            Finset.sum_congr rfl fun k _ => hpair_sym k
      _ = 2 * ∑ k : Fin p, Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) :=
            (Finset.mul_sum _ _ _).symm
  rw [← sum_cos_fourierAngle_sub π a b c]
  linarith

/-- **Exact Task-2 Expressivity of `GLUNet` (`m = 2 * p`, composed with `foldModHead`).** -/
theorem gluNet_exact_task2 (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (gluLogits (fourierGLUNet π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0 := by
  rw [← relabelFoldTarget_eq_relabelFoldedTarget]
  exact compose_exact_logits_with_foldMod π_in π_out
    (gluLogits (fourierGLUNet π_in)) (p : ℝ)
    (gluNet_exact_task1 π_in) a b y

/-- Multi-resource `CostVector` for `GLUNet p m`: `W_gate` (`p * m`), `W_up` (`p * m`), `U` (`p * m`)
= `3 * p * m` params (`6 * p²` at `m = 2 * p`), `2 * m * (p + 1)` FLOPs, latency `2`. -/
def gluNetCost (p m : ℕ) : CostVector :=
  CostVector.dense (3 * p * m : ℕ) (2 * m * (p + 1) : ℕ) (3 * p * m + m : ℕ) (2 : ℕ) 0

/-- Exact `6 * p²` parameter count and `4 * p * (p + 1)` active FLOP count of `fourierGLUNet π`. -/
theorem gluNet_cost (π : Equiv.Perm (ZMod p)) :
    (gluNetCost p (2 * p)).params = ((6 * p * p : ℕ) : ℝ≥0∞) ∧
    (gluNetCost p (2 * p)).activeFlops = ((4 * p * (p + 1) : ℕ) : ℝ≥0∞) ∧
    (gluNetCost p (2 * p)).latency = (2 : ℝ≥0∞) ∧
    gluLogits (fourierGLUNet π) (π 0, π 0) (π 0) = (p : ℝ) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · unfold gluNetCost CostVector.dense; dsimp only; congr 1; ring
  · unfold gluNetCost CostVector.dense; dsimp only; congr 1; ring
  · rw [gluNet_exact_task1, relabelTarget_zero_left]; simp

/-- **Exact Factor-2 Architectural Efficiency Separation (`GLUNet` vs. `QuadMLP`):**
`fourierGLUNet` achieves exact modular addition at strictly HALF the hidden width (`2 * p` vs.
`4 * p`), strictly HALF the parameters (`6 * p²` vs. `12 * p²`), and strictly HALF the active FLOPs
of `fourierQuadMLP`! -/
theorem gluNet_half_width_of_quadMLP (π : Equiv.Perm (ZMod p)) :
    2 * (2 * p) = 4 * p ∧
    (gluNetCost p (2 * p)).params * 2 = (quadMLPCost p (4 * p)).params ∧
    (gluNetCost p (2 * p)).activeFlops * 2 = (quadMLPCost p (4 * p)).activeFlops ∧
    (gluNetCost p (2 * p)).params < (quadMLPCost p (4 * p)).params ∧
    (∀ a b c : ZMod p, gluLogits (fourierGLUNet π) (a, b) c =
      quadLogits (fourierQuadMLP π) (a, b) c) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · unfold gluNetCost quadMLPCost CostVector.dense; dsimp only
    rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) from rfl, ← Nat.cast_mul]; congr 1; ring
  · unfold gluNetCost quadMLPCost CostVector.dense; dsimp only
    rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) from rfl, ← Nat.cast_mul]; congr 1; ring
  · unfold gluNetCost quadMLPCost CostVector.dense; dsimp only
    exact_mod_cast (show 3 * p * (2 * p) < 3 * p * (4 * p) by nlinarith)
  · intro a b c; rw [gluNet_exact_task1, quadMLP_exact_logits]

/-- **Width Capacity Lower Bound for `GLUNet` (`p ≤ m`).** -/
theorem gluNet_width_lower_bound (π : Equiv.Perm (ZMod p)) (θ : GLUNet p m) (α : ℝ) (hα : α ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      gluLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else 0) :
    p ≤ m :=
  linear_readout_width_lower_bound_oneHot π θ.U (gluHidden θ) α hα hexact

/-- **Task-1 Multi-Step Spectral GD Convergence for `GLUNet` (`m = 2 * p`).** -/
theorem gluNet_gd_convergence_task1 (π : Equiv.Perm (ZMod p))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ c : ZMod p, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (gluFourierFeatures π)
        (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
        (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) ≤ ε ∧
    spectralLoss (gluFourierFeatures π)
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (spectralGDTrajectory (gluFourierFeatures π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss (gluFourierFeatures π)
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (fun c j => (1 / (1 + wd)) * fourierTask1Readout π c j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred (gluFourierFeatures π)
        (spectralGDTrajectory (gluFourierFeatures π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (gluFourierFeatures π)
        (spectralGDTrajectory (gluFourierFeatures π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x)) :=
  fourier_backbone_gd_convergence_task1 π (gluFourierFeatures π)
    (gluNet_internal_fourier_rep π) hwd hr0 hr1 hε t ht_eps ht_cls

/-- **Task-2 Multi-Step Spectral GD Convergence for `GLUNet` (`m = 2 * p`).** -/
theorem gluNet_gd_convergence_task2
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (gluFourierFeatures π_in)
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t y j -
        (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
    spectralLoss (gluFourierFeatures π_in)
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) wd
        (spectralGDTrajectory (gluFourierFeatures π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss (gluFourierFeatures π_in)
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) wd
        (fun y j => (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
      spectralPred (gluFourierFeatures π_in)
        (spectralGDTrajectory (gluFourierFeatures π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (gluFourierFeatures π_in)
        (spectralGDTrajectory (gluFourierFeatures π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget π_in π_out x)) :=
  fourier_backbone_gd_convergence_task2 π_in π_out (gluFourierFeatures π_in)
    (gluNet_internal_fourier_rep π_in) hwd hr0 hr1 hε t ht_eps ht_cls

/-! ### SwiGLU Network with Genuine `smoothSiLU(z) = z / (1 + exp(-z))` -/

/-- Genuine smooth SiLU / Swish activation `z ↦ z / (1 + Real.exp (-z))`. -/
def smoothSiLU : ℝ → ℝ :=
  fun z => z / (1 + Real.exp (-z))

/-- **Exact Antisymmetric Pairing Identity for `smoothSiLU`:**
`smoothSiLU z - smoothSiLU (-z) = z` identically for every `z : ℝ`! -/
theorem smoothSiLU_sub_neg : ∀ z : ℝ, smoothSiLU z - smoothSiLU (-z) = z := by
  intro z
  unfold smoothSiLU
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  have h2 : 0 < 1 + Real.exp (- -z) := by positivity
  have hexp : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [neg_neg] at h2 ⊢
  field_simp [ne_of_gt h1, ne_of_gt h2]
  linear_combination -z * hexp

/-- **Quantitative `smoothSiLU → ReLU` Uniform Approximation Bound:**
for every `β > 0` and every `z : ℝ`,
`|smoothSiLU (β * z) / β - max z 0| ≤ 1 / (β * Real.exp 1)`. -/
theorem smoothSiLU_approx_relu :
    ∀ (β : ℝ), 0 < β → ∀ z : ℝ, |smoothSiLU (β * z) / β - max z 0| ≤ 1 / (β * Real.exp 1) := by
  intro β hβ z
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hbound_pos : ∀ t : ℝ, 0 ≤ t → t / (1 + Real.exp (β * t)) ≤ 1 / (β * Real.exp 1) := by
    intro t ht
    have h1 : β * t ≤ Real.exp (β * t - 1) := by
      have h := Real.add_one_le_exp (β * t - 1)
      linarith
    have h2 : β * Real.exp 1 * t ≤ Real.exp (β * t) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp1_pos)
      rw [← Real.exp_add, sub_add_cancel] at hmul
      linarith
    have hden_pos : 0 < 1 + Real.exp (β * t) := by positivity
    rw [div_le_div_iff₀ hden_pos (mul_pos hβ hexp1_pos)]
    linarith
  by_cases hz : 0 ≤ z
  · rw [max_eq_left hz]
    unfold smoothSiLU
    have hden_pos : 0 < 1 + Real.exp (-(β * z)) := by positivity
    have hden2_pos : 0 < 1 + Real.exp (β * z) := by positivity
    have hexp_mul : Real.exp (-(β * z)) * Real.exp (β * z) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hdiff : β * z / (1 + Real.exp (-(β * z))) / β - z = -(z / (1 + Real.exp (β * z))) := by
      field_simp [ne_of_gt hβ, ne_of_gt hden_pos, ne_of_gt hden2_pos]
      linear_combination -z * hexp_mul
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hz (le_of_lt hden2_pos))]
    exact hbound_pos z hz
  · push Not at hz
    rw [max_eq_right (le_of_lt hz), sub_zero]
    unfold smoothSiLU
    have hden_pos : 0 < 1 + Real.exp (-(β * z)) := by positivity
    have heq : β * z / (1 + Real.exp (-(β * z))) / β = -((-z) / (1 + Real.exp (β * (-z)))) := by
      have hneg : -(β * z) = β * (-z) := by ring
      rw [hneg]
      field_simp [ne_of_gt hβ, ne_of_gt hden_pos]
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    exact hbound_pos (-z) (by linarith)

/-- SwiGLU neural network using genuine `smoothSiLU(β * z)`:
`h_j(a, b) = (W_gate j a) * smoothSiLU (β * W_up j b)`. -/
structure SwiGLUNet (p m : ℕ) [NeZero p] where
  β : ℝ
  W_gate : Fin m → ZMod p → ℝ
  W_up : Fin m → ZMod p → ℝ
  U : ZMod p → Fin m → ℝ

/-- Hidden post-activation of unit `j` in a `SwiGLUNet p m`. -/
def swiGLUHidden (θ : SwiGLUNet p m) (x : ZMod p × ZMod p) (j : Fin m) : ℝ :=
  θ.W_gate j x.1 * smoothSiLU (θ.β * θ.W_up j x.2)

/-- Output logits of a `SwiGLUNet p m`. -/
def swiGLULogits (θ : SwiGLUNet p m) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ j : Fin m, θ.U c j * swiGLUHidden θ x j

/-- Canonical `Objects.Architecture.RepFactorization` exposing `swiGLUHidden`. -/
def swiGLURepFactorization (p m : ℕ) [NeZero p] :
    RepFactorization (SwiGLUNet p m) (ZMod p × ZMod p) (Fin m → ℝ) (ZMod p → ℝ)
      swiGLULogits where
  featureMap θ x := swiGLUHidden θ x
  head θ h c := ∑ j : Fin m, θ.U c j * h j
  factor_eq _ _ := rfl

/-- Indexing equivalence `Fin (2 * p) × Fin 2 ≃ Fin (4 * p)` pairing positive and negative
SwiGLU branches for each GLU neuron. -/
def swiIdxEquiv (p : ℕ) : Fin (2 * p) × Fin 2 ≃ Fin (4 * p) where
  toFun q := ⟨2 * q.1.val + q.2.val, by omega⟩
  invFun j := (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
  left_inv q := by rcases q with ⟨⟨k, hk⟩, ⟨r, hr⟩⟩; ext <;> dsimp only <;> omega
  right_inv j := by rcases j with ⟨j, hj⟩; ext; dsimp only; omega

/-- Explicit width-`4 * p` genuine `SwiGLUNet` at any finite `β > 0` (e.g. `β = 1`) pairing
`smoothSiLU (β * z)` and `smoothSiLU (-β * z)` to realize `fourierGLUNet π` identically! -/
def fourierSwiGLUNet (π : Equiv.Perm (ZMod p)) (β : ℝ) : SwiGLUNet p (4 * p) where
  β := β
  W_gate j a := (fourierGLUNet π).W_gate ((swiIdxEquiv p).symm j).1 a
  W_up j b :=
    let qr := (swiIdxEquiv p).symm j
    if qr.2.val = 0 then (fourierGLUNet π).W_up qr.1 b else -(fourierGLUNet π).W_up qr.1 b
  U c j :=
    let qr := (swiIdxEquiv p).symm j
    if qr.2.val = 0 then (1 / β) * (fourierGLUNet π).U c qr.1
    else -(1 / β) * (fourierGLUNet π).U c qr.1

/-- **Exact Task-1 Logits & Zero 0-1 Classification Error for Genuine `SwiGLUNet` (`β > 0`):**
at every finite inverse temperature `β > 0` (in particular `β = 1`), `fourierSwiGLUNet π β`
produces exact scaled one-hot logits `if c = relabelTarget π (a, b) then p else 0` with strict
argmax margin `p` on ALL `p²` inputs! -/
theorem swiGLUNet_exact_argmax_task1 (π : Equiv.Perm (ZMod p)) {β : ℝ} (hβ : 0 < β)
    (a b : ZMod p) :
    (∀ c : ZMod p, swiGLULogits (fourierSwiGLUNet π β) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      swiGLULogits (fourierSwiGLUNet π β) (a, b) c + (p : ℝ) ≤
        swiGLULogits (fourierSwiGLUNet π β) (a, b) (relabelTarget π (a, b))) := by
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hex : ∀ c : ZMod p, swiGLULogits (fourierSwiGLUNet π β) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
    intro c
    rw [← gluNet_exact_task1 π a b c]
    unfold swiGLULogits gluLogits
    rw [← Equiv.sum_comp (swiIdxEquiv p), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    unfold swiGLUHidden fourierSwiGLUNet gluHidden
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, mul_neg]
    have hid := smoothSiLU_sub_neg (β * (fourierGLUNet π).W_up j b)
    calc (1 / β) * (fourierGLUNet π).U c j *
            ((fourierGLUNet π).W_gate j a * smoothSiLU (β * (fourierGLUNet π).W_up j b)) +
          -(1 / β) * (fourierGLUNet π).U c j *
            ((fourierGLUNet π).W_gate j a * smoothSiLU (-(β * (fourierGLUNet π).W_up j b)))
        = (1 / β) * (fourierGLUNet π).U c j * (fourierGLUNet π).W_gate j a *
            (smoothSiLU (β * (fourierGLUNet π).W_up j b) -
              smoothSiLU (-(β * (fourierGLUNet π).W_up j b))) := by ring
      _ = (1 / β) * (fourierGLUNet π).U c j * (fourierGLUNet π).W_gate j a *
            (β * (fourierGLUNet π).W_up j b) := by rw [hid]
      _ = (fourierGLUNet π).U c j *
            ((fourierGLUNet π).W_gate j a * (fourierGLUNet π).W_up j b) := by
          field_simp [hβ_ne]
  refine ⟨hex, ?_⟩
  intro c hc
  rw [hex c, hex (relabelTarget π (a, b))]
  simp [hc]

/-- **Exact Task-2 Logits & Zero 0-1 Classification Error for Genuine `SwiGLUNet` (`β > 0`).** -/
theorem swiGLUNet_exact_argmax_task2 (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {β : ℝ} (hβ : 0 < β) (a b : ZMod p) :
    (∀ y : ZMod q,
      foldModHead p q π_in π_out (swiGLULogits (fourierSwiGLUNet π_in β) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
    (∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out (a, b) →
      foldModHead p q π_in π_out (swiGLULogits (fourierSwiGLUNet π_in β) (a, b)) y + (p : ℝ) ≤
        foldModHead p q π_in π_out (swiGLULogits (fourierSwiGLUNet π_in β) (a, b))
          (relabelFoldedTarget π_in π_out (a, b))) := by
  have hex : ∀ y : ZMod q,
      foldModHead p q π_in π_out (swiGLULogits (fourierSwiGLUNet π_in β) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0 := by
    intro y
    rw [← relabelFoldTarget_eq_relabelFoldedTarget]
    exact compose_exact_logits_with_foldMod π_in π_out
      (swiGLULogits (fourierSwiGLUNet π_in β)) (p : ℝ)
      (fun a' b' c' => (swiGLUNet_exact_argmax_task1 π_in hβ a' b').1 c') a b y
  refine ⟨hex, ?_⟩
  intro y hy
  rw [hex y, hex (relabelFoldedTarget π_in π_out (a, b))]
  simp [hy]

/-- Multi-resource `CostVector` for `SwiGLUNet p m`: `W_gate` (`p * m`), `W_up` (`p * m`),
`U` (`p * m`), and temperature `β` (`1`) = `3 * p * m + 1` params (`12 * p² + 1` at `m = 4 * p`). -/
def swiGLUNetCost (p m : ℕ) : CostVector :=
  CostVector.dense (3 * p * m + 1 : ℕ) (2 * m * (p + 2) : ℕ) (3 * p * m + 1 + m : ℕ) (2 : ℕ) 0

/-- Exact `12 * p² + 1` parameter count of `fourierSwiGLUNet π 1` (`m = 4 * p`). -/
theorem swiGLUNet_cost (π : Equiv.Perm (ZMod p)) :
    (swiGLUNetCost p (4 * p)).params = ((12 * p * p + 1 : ℕ) : ℝ≥0∞) ∧
    (swiGLUNetCost p (4 * p)).latency = (2 : ℝ≥0∞) ∧
    swiGLULogits (fourierSwiGLUNet π 1) (π 0, π 0) (π 0) = (p : ℝ) := by
  refine ⟨?_, rfl, ?_⟩
  · unfold swiGLUNetCost CostVector.dense; dsimp only; congr 1; ring
  · rw [(swiGLUNet_exact_argmax_task1 π zero_lt_one (π 0) (π 0)).1, relabelTarget_zero_left]; simp

end GLUSection

/-! ## Section 3: Architecture 9 — Sparse Mixture-of-Experts (`SparseMoE`) -/

section SparseMoESection

variable {p q E m_exp : ℕ} [NeZero p] [NeZero q]

/-- Sparse Mixture-of-Experts network (`SparseMoE p E m_exp`, Mixtral / DeepSeek / Switch-Transformer):
`E` experts each of width `m_exp`, with explicit router weights `routerW`, sparse active-expert
subset `route : ZMod p × ZMod p → Finset (Fin E)`, and routing gates `gate`. -/
structure SparseMoE (p E m_exp : ℕ) [NeZero p] where
  routerW : Fin E → ZMod p → ℝ
  route : ZMod p × ZMod p → Finset (Fin E)
  gate : ZMod p × ZMod p → Fin E → ℝ
  W_exp : Fin E → Fin m_exp → ZMod p → ℝ
  U_exp : Fin E → ZMod p → Fin m_exp → ℝ

/-- Linear router score `s_e(x) = ∑ t : ZMod p, routerW e t * oneHot x.1 t` (`= routerW e x.1`)
computed directly from `SparseMoE`'s router weights `routerW`. -/
def routerScore (θ : SparseMoE p E m_exp) (x : ZMod p × ZMod p) (e : Fin E) : ℝ :=
  ∑ t : ZMod p, θ.routerW e t * oneHot x.1 t

theorem routerScore_eq (θ : SparseMoE p E m_exp) (x : ZMod p × ZMod p) (e : Fin E) :
    routerScore θ x e = θ.routerW e x.1 := by
  unfold routerScore oneHot
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Valid top-`k` sparse routing predicate genuinely driven by `θ.routerW`:
1. `k_active ≤ E` and every input activates at most `k_active` experts (`(θ.route x).card ≤ k_active`),
2. inactive experts receive zero gate (`e ∉ θ.route x → θ.gate x e = 0`),
3. active experts are genuine top-`k` maximizers of `routerScore θ x`
   (`e ∈ θ.route x → e' ∉ θ.route x → routerScore θ x e' ≤ routerScore θ x e`),
4. gates are nonnegative and normalized over all experts (`∑ e : Fin E, θ.gate x e = 1`). -/
def IsValidTopKRouter (θ : SparseMoE p E m_exp) (k_active : ℕ) : Prop :=
  k_active ≤ E ∧
    (∀ x : ZMod p × ZMod p, (θ.route x).card ≤ k_active) ∧
    (∀ x : ZMod p × ZMod p, ∀ e : Fin E, e ∉ θ.route x → θ.gate x e = 0) ∧
    (∀ x : ZMod p × ZMod p, ∀ e e' : Fin E,
      e ∈ θ.route x → e' ∉ θ.route x → routerScore θ x e' ≤ routerScore θ x e) ∧
    (∀ x : ZMod p × ZMod p, ∑ e : Fin E, θ.gate x e = 1) ∧
    (∀ x : ZMod p × ZMod p, ∀ e : Fin E, 0 ≤ θ.gate x e)

/-- Output logits of a single expert `e : Fin E` evaluated on input pair `x`. -/
def sparseMoEExpertOut (θ : SparseMoE p E m_exp) (e : Fin E) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ j : Fin m_exp, θ.U_exp e c j * θ.W_exp e j x.2

/-- Sparse top-`k` Mixture-of-Experts output logits aggregating ONLY the routed experts `e ∈ route x`. -/
def sparseMoELogits (θ : SparseMoE p E m_exp) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ e ∈ θ.route x, θ.gate x e * sparseMoEExpertOut θ e x c

/-- Explicit top-`1` token-routed `SparseMoE` (`E = p`, `m_exp = p`, `k_active = 1`):
`routerW e t := if (e : ℕ) = (π.symm t).val then 1 else 0` drives genuine argmax routing to
expert `e = zmodEquivFin p (π.symm a)` (strict maximum score `1` vs. `0` on all other `p - 1`
experts), whose 1-sparse hidden indicator on `π.symm b` produces exact one-hot logits for
`relabelTarget π (a, b)`. -/
def tokenRoutedMoE (π : Equiv.Perm (ZMod p)) : SparseMoE p p p where
  routerW e t := if (e : ℕ) = (π.symm t).val then 1 else 0
  route x := {zmodEquivFin p (π.symm x.1)}
  gate x e := if e = zmodEquivFin p (π.symm x.1) then 1 else 0
  W_exp _ j b := if j = zmodEquivFin p (π.symm b) then 1 else 0
  U_exp e c j :=
    if c = π ((zmodEquivFin p).symm e + (zmodEquivFin p).symm j) then 1 else 0

/-- `routerScore (tokenRoutedMoE π) x` achieves strict unique maximum `1` at the routed expert
`zmodEquivFin p (π.symm x.1)` and `0` on every other expert. -/
theorem tokenRoutedMoE_router_strict_max (π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) :
    routerScore (tokenRoutedMoE π) x (zmodEquivFin p (π.symm x.1)) = 1 ∧
    (∀ e' : Fin p, e' ≠ zmodEquivFin p (π.symm x.1) →
      routerScore (tokenRoutedMoE π) x e' = 0 ∧
      routerScore (tokenRoutedMoE π) x e' <
        routerScore (tokenRoutedMoE π) x (zmodEquivFin p (π.symm x.1))) := by
  have hmax : routerScore (tokenRoutedMoE π) x (zmodEquivFin p (π.symm x.1)) = 1 := by
    rw [routerScore_eq]; simp [tokenRoutedMoE]
  refine ⟨hmax, fun e' he' => ?_⟩
  have hval_ne : (e' : ℕ) ≠ (π.symm x.1).val := by
    intro h
    exact he' (Fin.ext (by simpa using h))
  have hzero : routerScore (tokenRoutedMoE π) x e' = 0 := by
    rw [routerScore_eq]; simp [tokenRoutedMoE, hval_ne]
  exact ⟨hzero, by linarith⟩

/-- `tokenRoutedMoE π` satisfies genuine `routerW`-driven valid top-`1` sparse routing (`k_active = 1 ≤ p`). -/
theorem tokenRoutedMoE_valid_top1 (π : Equiv.Perm (ZMod p)) :
    IsValidTopKRouter (tokenRoutedMoE π) 1 := by
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [tokenRoutedMoE]
  · intro x e he
    have hne : e ≠ zmodEquivFin p (π.symm x.1) := by simpa [tokenRoutedMoE] using he
    simp [tokenRoutedMoE, hne]
  · intro x e e' he he'
    have heq : e = zmodEquivFin p (π.symm x.1) := by simpa [tokenRoutedMoE] using he
    have hne : e' ≠ zmodEquivFin p (π.symm x.1) := by simpa [tokenRoutedMoE] using he'
    subst heq
    exact le_of_lt ((tokenRoutedMoE_router_strict_max π x).2 e' hne).2
  · intro x
    unfold tokenRoutedMoE
    dsimp only
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro x e; unfold tokenRoutedMoE; dsimp only; split_ifs <;> norm_num

/-- **Exact 1-Sparsity of Active Expert Hidden Representation:** for every expert `e` and token `b`,
exactly `1` hidden coordinate of `(tokenRoutedMoE π).W_exp e · b` is nonzero. -/
theorem sparseMoE_expert_nnz (π : Equiv.Perm (ZMod p)) (e : Fin p) (b : ZMod p) :
    (Finset.univ.filter fun j : Fin p => (tokenRoutedMoE π).W_exp e j b ≠ 0).card = 1 := by
  have hset : (Finset.univ.filter fun j : Fin p => (tokenRoutedMoE π).W_exp e j b ≠ 0) =
      {zmodEquivFin p (π.symm b)} := by
    ext j
    by_cases h : j = zmodEquivFin p (π.symm b)
    · simp [tokenRoutedMoE, h]
    · simp [tokenRoutedMoE, h]
  rw [hset, Finset.card_singleton]

/-- **Exact Task-1 Expressivity of Top-1 `SparseMoE` (`E = p`, `k_active = 1`).** -/
theorem sparseMoE_exact_task1 (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    sparseMoELogits (tokenRoutedMoE π) (a, b) c =
      if c = relabelTarget π (a, b) then (1 : ℝ) else 0 := by
  unfold sparseMoELogits sparseMoEExpertOut tokenRoutedMoE relabelTarget
  simp only [Finset.sum_singleton, ↓reduceIte, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, Equiv.symm_apply_apply]

/-- **Exact Task-2 Expressivity of Top-1 `SparseMoE` (`foldModHead` composition).** -/
theorem sparseMoE_exact_task2 (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (sparseMoELogits (tokenRoutedMoE π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (1 : ℝ) else 0 := by
  rw [← relabelFoldTarget_eq_relabelFoldedTarget]
  exact compose_exact_logits_with_foldMod π_in π_out
    (sparseMoELogits (tokenRoutedMoE π_in)) 1
    (sparseMoE_exact_task1 π_in) a b y

/-- Multi-resource `Objects.Architecture.CostVector.sparseMoE` for `SparseMoE p E m_exp` with
top-`k_active` sparse execution, explicitly separating total vs. active parameters and total vs.
active FLOPs:
* total parameters `E * p + E * (2 * p * m_exp)` (`2 * p³ + p²` at `E = p, m_exp = p`);
* active parameters `E * p + k_active * (2 * p * m_exp)` (`3 * p²` at `E = p, m_exp = p, k_active = 1`);
* total (dense-all-experts) FLOPs `E + 2 * E * p * m_exp` (`2 * p³ + p`);
* active forward FLOPs `E + 2 * k_active * p * m_exp` (`2 * p² + p` at `E = p, m_exp = p, k_active = 1`);
* memory `E * p + E * (2 * p * m_exp) + m_exp`, latency `2`, queries `0`. -/
def sparseMoECost (p E m_exp k_active : ℕ) : CostVector :=
  CostVector.sparseMoE
    (E * p + E * (2 * p * m_exp) : ℕ)
    (E * p + k_active * (2 * p * m_exp) : ℕ)
    (E + 2 * E * p * m_exp : ℕ)
    (E + 2 * k_active * p * m_exp : ℕ)
    (E * p + E * (2 * p * m_exp) + m_exp : ℕ)
    (2 : ℕ) 0

omit [NeZero p] in
/-- Soundness check: whenever `k_active ≤ E`, active parameters and active FLOPs never exceed total
parameters and total FLOPs (`CostVector.ActiveLeTotal`). -/
theorem sparseMoECost_activeLeTotal {k_active : ℕ} (hk : k_active ≤ E) :
    (sparseMoECost p E m_exp k_active).ActiveLeTotal := by
  unfold sparseMoECost CostVector.sparseMoE CostVector.ActiveLeTotal
  dsimp only
  refine ⟨?_, ?_⟩
  · exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_right (2 * p * m_exp) hk) (E * p))
  · exact_mod_cast (Nat.add_le_add_left
      (by
        have h1 : 2 * k_active ≤ 2 * E := Nat.mul_le_mul_left 2 hk
        have h2 := Nat.mul_le_mul_right p h1
        exact Nat.mul_le_mul_right m_exp h2) E)

/-- **Exact >4× Dense-Expert Active-FLOP Speedup (`SparseMoE` vs. Dense `QuadMLP`):**
with `E = p` experts, expert width `m_exp = p`, and top-`1` routing (`k_active = 1`), active
per-token FLOPs are honestly `2 * p² + p` (and active parameters are `3 * p²`, strictly below total
parameters `2 * p³ + p²`), strictly smaller than dense `QuadMLP`'s `8 * p * (p + 1)` active FLOPs
by strictly more than a factor of `4×` for EVERY `p ≥ 1`, while honestly trading off `2 * p³ + p²`
total parameters! -/
theorem sparseMoE_active_flops_strictly_less_than_dense (π : Equiv.Perm (ZMod p)) :
    (sparseMoECost p p p 1).activeFlops = ((2 * p * p + p : ℕ) : ℝ≥0∞) ∧
    (sparseMoECost p p p 1).activeParams = ((3 * p * p : ℕ) : ℝ≥0∞) ∧
    (sparseMoECost p p p 1).params = ((2 * p * p * p + p * p : ℕ) : ℝ≥0∞) ∧
    (sparseMoECost p p p 1).activeFlops < (quadMLPCost p (4 * p)).activeFlops ∧
    ((3 : ℕ) : ℝ≥0∞) * (sparseMoECost p p p 1).activeFlops < (quadMLPCost p (4 * p)).activeFlops ∧
    ((4 : ℕ) : ℝ≥0∞) * (sparseMoECost p p p 1).activeFlops < (quadMLPCost p (4 * p)).activeFlops ∧
    sparseMoELogits (tokenRoutedMoE π) (π 0, π 0) (π 0) = 1 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sparseMoECost CostVector.sparseMoE; dsimp only; congr 1; ring
  · unfold sparseMoECost CostVector.sparseMoE; dsimp only; congr 1; ring
  · unfold sparseMoECost CostVector.sparseMoE; dsimp only; congr 1; ring
  · unfold sparseMoECost quadMLPCost CostVector.sparseMoE CostVector.dense; dsimp only
    exact_mod_cast (show p + 2 * 1 * p * p < 2 * (4 * p) * (p + 1) by nlinarith)
  · unfold sparseMoECost quadMLPCost CostVector.sparseMoE CostVector.dense; dsimp only
    rw [← Nat.cast_mul]
    exact_mod_cast (show 3 * (p + 2 * 1 * p * p) < 2 * (4 * p) * (p + 1) by nlinarith)
  · unfold sparseMoECost quadMLPCost CostVector.sparseMoE CostVector.dense; dsimp only
    rw [← Nat.cast_mul]
    exact_mod_cast (show 4 * (p + 2 * 1 * p * p) < 2 * (4 * p) * (p + 1) by nlinarith)
  · rw [sparseMoE_exact_task1, relabelTarget_zero_left]; simp

/-- **Per-Expert Width Capacity Lower Bound (`p ≤ m_exp`):**
if a top-1 routed `SparseMoE p E m_exp` routes a fixed row `(a₀, b)` to a single active expert `e₀`
and computes exact scaled one-hot logits `α ≠ 0`, then `p ≤ m_exp`. -/
theorem sparseMoE_expert_width_lower_bound (π : Equiv.Perm (ZMod p))
    (θ : SparseMoE p E m_exp) (a₀ : ZMod p) (e₀ : Fin E) (α : ℝ) (hα : α ≠ 0)
    (hroute : ∀ b : ZMod p, θ.route (a₀, b) = {e₀})
    (hexact : ∀ a b c : ZMod p,
      sparseMoELogits θ (a, b) c = if c = relabelTarget π (a, b) then α else 0) :
    p ≤ m_exp := by
  let rows : ZMod p → (ZMod p → ℝ) := fun s c => if c = s then α else 0
  let cols : Fin m_exp → (ZMod p → ℝ) := fun j c => θ.U_exp e₀ c j
  have hli : LinearIndependent ℝ rows :=
    linearIndep_indicator_rows α 0 hα (by simpa using hα)
  have hsub : Submodule.span ℝ (Set.range rows) ≤ Submodule.span ℝ (Set.range cols) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := (relabelTarget_row_bijective π a₀).2 s
    dsimp only at hb
    have hmem : rows s = ∑ j : Fin m_exp, (θ.gate (a₀, b) e₀ * θ.W_exp e₀ j b) • cols j := by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rows, cols]
      have h1 := hexact a₀ b c
      rw [hb] at h1
      unfold sparseMoELogits sparseMoEExpertOut at h1
      rw [hroute b, Finset.sum_singleton] at h1
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmem]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcard_rows : p = Module.finrank ℝ (Submodule.span ℝ (Set.range rows)) := by
    rw [finrank_span_eq_card hli, ZMod.card]
  have hle_span : Module.finrank ℝ (Submodule.span ℝ (Set.range rows)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range cols)) :=
    Submodule.finrank_mono hsub
  have hle_cols : Module.finrank ℝ (Submodule.span ℝ (Set.range cols)) ≤ m_exp := by
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range cols))
        ≤ (Set.range cols).toFinset.card := finrank_span_le_card (Set.range cols)
      _ = Fintype.card (Set.range cols) := Set.toFinset_card _
      _ ≤ Fintype.card (Fin m_exp) := Fintype.card_range_le cols
      _ = m_exp := Fintype.card_fin m_exp
  omega

/-- Induced permutation on expert indices `Fin p` conjugated through `zmodEquivFin p`. -/
def moeExpertPerm (π : Equiv.Perm (ZMod p)) : Equiv.Perm (Fin p) :=
  (zmodEquivFin p).symm.trans (π.trans (zmodEquivFin p))

/-- Token-permutation `π`-gauge action on `SparseMoE p p m_exp`: relabels router inputs, routed
expert indices, expert inputs, and output classes simultaneously by `π`. -/
def moeGaugeAct (π : Equiv.Perm (ZMod p)) (θ : SparseMoE p p m_exp) : SparseMoE p p m_exp where
  routerW e a := θ.routerW ((moeExpertPerm π).symm e) (π.symm a)
  route x := (θ.route (π.symm x.1, π.symm x.2)).image (moeExpertPerm π)
  gate x e := θ.gate (π.symm x.1, π.symm x.2) ((moeExpertPerm π).symm e)
  W_exp e j b := θ.W_exp ((moeExpertPerm π).symm e) j (π.symm b)
  U_exp e c j := θ.U_exp ((moeExpertPerm π).symm e) (π.symm c) j

/-- **Router-Score `π`-Gauge Equivariance of `SparseMoE`:** `routerScore` commutes identically with
the token-permutation gauge action `moeGaugeAct π`. -/
theorem sparseMoE_routerScore_gauge_equivariant (π : Equiv.Perm (ZMod p))
    (θ : SparseMoE p p m_exp) (a b : ZMod p) (e : Fin p) :
    routerScore (moeGaugeAct π θ) (π a, π b) (moeExpertPerm π e) = routerScore θ (a, b) e := by
  rw [routerScore_eq, routerScore_eq]
  simp [moeGaugeAct]

/-- **Router & Forward-Pass `π`-Gauge Equivariance of `SparseMoE`:**
routing, router gates, and full MoE logits commute identically with EVERY token permutation `π`! -/
theorem sparseMoE_router_gauge_equivariant (π : Equiv.Perm (ZMod p))
    (θ : SparseMoE p p m_exp) (a b c : ZMod p) (e : Fin p) :
    ((moeGaugeAct π θ).route (π a, π b) = (θ.route (a, b)).image (moeExpertPerm π)) ∧
    ((moeGaugeAct π θ).gate (π a, π b) (moeExpertPerm π e) = θ.gate (a, b) e) ∧
    (sparseMoELogits (moeGaugeAct π θ) (π a, π b) (π c) = sparseMoELogits θ (a, b) c) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [moeGaugeAct]
  · simp [moeGaugeAct]
  · unfold sparseMoELogits sparseMoEExpertOut moeGaugeAct
    dsimp only
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_image (fun e₁ _ e₂ _ h => (moeExpertPerm π).injective h)]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [Equiv.symm_apply_apply]

/-- Native `p × p`-dimensional sparse active-expert feature map of `tokenRoutedMoE π`:
coordinate `(e, j)` is `gate x e * W_exp e j b` if `e ∈ route x`, else `0`. -/
def sparseMoEFeatureMap (π : Equiv.Perm (ZMod p))
    (x : ZMod p × ZMod p) (idx : Fin p × Fin p) : ℝ :=
  if idx.1 ∈ (tokenRoutedMoE π).route x then
    (tokenRoutedMoE π).gate x idx.1 * (tokenRoutedMoE π).W_exp idx.1 idx.2 x.2
  else 0

theorem sparseMoEFeatureMap_eq_indicator (π : Equiv.Perm (ZMod p))
    (x : ZMod p × ZMod p) (idx : Fin p × Fin p) :
    sparseMoEFeatureMap π x idx =
      if idx = (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2)) then (1 : ℝ) else 0 := by
  unfold sparseMoEFeatureMap tokenRoutedMoE
  dsimp only
  simp only [Finset.mem_singleton]
  by_cases h1 : idx.1 = zmodEquivFin p (π.symm x.1)
  · by_cases h2 : idx.2 = zmodEquivFin p (π.symm x.2)
    · have heq : idx = (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2)) :=
        Prod.ext h1 h2
      simp [heq]
    · have hne : idx ≠ (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2)) :=
        fun h => h2 (congrArg Prod.snd h)
      simp [h1, h2, hne]
  · have hne : idx ≠ (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2)) :=
      fun h => h1 (congrArg Prod.fst h)
    simp [h1, hne]

/-- **Exact Orthonormal `SpectralProjGram` for `sparseMoEFeatureMap` (`P = id`, `α = 1 / p²`):**
proves that the native top-1 sparse MoE expert features form an exact orthogonal projection Gram
system with eigenvalue `1 / p²`. -/
theorem sparseMoEFeatureMap_isSpectralProjGram (π : Equiv.Perm (ZMod p)) :
    SpectralProjGram (sparseMoEFeatureMap π) id (1 / (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  refine ⟨by positivity, fun _ => rfl, fun _ _ _ _ => rfl, ?_, fun _ _ => rfl⟩
  intro v idx
  have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  rw [hcard]
  dsimp only [id]
  simp_rw [sparseMoEFeatureMap_eq_indicator]
  have hinner : ∀ x : ZMod p × ZMod p,
      (∑ idx' : Fin p × Fin p,
        v idx' * (if idx' = (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2))
          then (1 : ℝ) else 0)) =
      v (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2)) := by
    intro x
    have hpt : ∀ idx' : Fin p × Fin p,
        v idx' * (if idx' = (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2))
          then (1 : ℝ) else 0) =
          if idx' = (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2)) then v idx' else 0 := by
      intro idx'; split_ifs <;> ring
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  let x0 : ZMod p × ZMod p := (π ((zmodEquivFin p).symm idx.1), π ((zmodEquivFin p).symm idx.2))
  have hpt : ∀ x : ZMod p × ZMod p,
      v (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2)) *
        (if idx = (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2)) then (1 : ℝ) else 0) =
      if x = x0 then v idx else 0 := by
    intro x
    by_cases hx : x = x0
    · subst hx
      have hpair : (zmodEquivFin p (π.symm x0.1), zmodEquivFin p (π.symm x0.2)) = idx := by
        ext
        · simp [x0, Nat.mod_eq_of_lt idx.1.isLt]
        · simp [x0, Nat.mod_eq_of_lt idx.2.isLt]
      rw [hpair]; simp
    · have hne : idx ≠ (zmodEquivFin p (π.symm x.1), zmodEquivFin p (π.symm x.2)) := by
        intro h
        apply hx
        have h1 : x.1 = π ((zmodEquivFin p).symm idx.1) := by
          have := congrArg Prod.fst h; dsimp at this
          have := congrArg (zmodEquivFin p).symm this
          simp only [Equiv.symm_apply_apply] at this
          have := congrArg π this
          simpa using this.symm
        have h2 : x.2 = π ((zmodEquivFin p).symm idx.2) := by
          have := congrArg Prod.snd h; dsimp at this
          have := congrArg (zmodEquivFin p).symm this
          simp only [Equiv.symm_apply_apply] at this
          have := congrArg π this
          simpa using this.symm
        exact Prod.ext h1 h2
      simp [hx, hne]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact Task-1 expert readout matrix for `sparseMoEFeatureMap`. -/
def sparseMoETask1Readout (π : Equiv.Perm (ZMod p)) (c : ZMod p) (idx : Fin p × Fin p) : ℝ :=
  (tokenRoutedMoE π).U_exp idx.1 c idx.2

/-- Exact Task-2 expert readout matrix for `sparseMoEFeatureMap`. -/
def sparseMoETask2Readout (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (y : ZMod q) (idx : Fin p × Fin p) : ℝ :=
  if y = relabelFoldedTarget π_in π_out
      (π_in ((zmodEquivFin p).symm idx.1), π_in ((zmodEquivFin p).symm idx.2)) then 1 else 0

/-- **Task-1 Native Spectral GD Convergence for `SparseMoE`:**
trains all expert readout weights simultaneously on `sparseMoEFeatureMap π` (`α = 1 / p²`) to
`ε`-accuracy and exact zero 0-1 classification error on ALL `p²` inputs! -/
theorem sparseMoE_gd_convergence_task1 (π : Equiv.Perm (ZMod p))
    {η wd ε : ℝ} (hwd : 0 ≤ wd)
    (hr0 : 0 < η * (1 / (p : ℝ) ^ 2 + wd)) (hr1 : η * (1 / (p : ℝ) ^ 2 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ c : ZMod p, ∑ j : Fin p × Fin p,
        ((0 : ℝ) - ((1 / (p : ℝ) ^ 2) / (1 / (p : ℝ) ^ 2 + wd)) *
          sparseMoETask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 / (p : ℝ) ^ 2 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 / (p : ℝ) ^ 2 + wd)) < (t : ℝ)) :
    (∑ c : ZMod p, ∑ j : Fin p × Fin p,
      (spectralGDTrajectory (sparseMoEFeatureMap π)
        (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
        ((1 / (p : ℝ) ^ 2) / (1 / (p : ℝ) ^ 2 + wd)) * sparseMoETask1Readout π c j) ^ 2) ≤ ε ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred (sparseMoEFeatureMap π)
        (spectralGDTrajectory (sparseMoEFeatureMap π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (sparseMoEFeatureMap π)
        (spectralGDTrajectory (sparseMoEFeatureMap π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x)) := by
  have hG := sparseMoEFeatureMap_isSpectralProjGram π
  have hreal : ∀ x c, (if c = relabelTarget π x then (1 : ℝ) else 0) =
      spectralPred (sparseMoEFeatureMap π) (sparseMoETask1Readout π) x c := by
    intro x c
    unfold spectralPred sparseMoETask1Readout tokenRoutedMoE relabelTarget
    dsimp only
    simp_rw [sparseMoEFeatureMap_eq_indicator, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
  have hconv := spectral_gd_convergence_time hG (W_star := sparseMoETask1Readout π)
    (fun _ => rfl) hreal hwd hr0 hr1 hε (fun _ _ => 0) (fun _ => rfl) t ht_eps
  have hα_pos : 0 < (1 / (p : ℝ) ^ 2) := hG.alpha_pos
  have hden_pos : 0 < 1 / (p : ℝ) ^ 2 + wd := by linarith
  have hcls := spectral_gd_zero_class_error_after_T hG (relabelTarget π)
    (W_star := sparseMoETask1Readout π) (fun _ => rfl) hreal
    hwd hr0 hr1 (B₀ := (1 / (p : ℝ) ^ 2) / (1 / (p : ℝ) ^ 2 + wd)) (by positivity)
    (fun _ _ => 0) ?_ t ?_
  · exact ⟨hconv.1, hcls⟩
  · intro x c
    unfold spectralPred
    simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
    by_cases h : c = relabelTarget π x
    · simp only [h, ↓reduceIte, mul_one]
      rw [abs_of_nonneg (by positivity)]
    · simp only [h, ↓reduceIte, mul_zero, abs_zero]
      positivity
  · have harg : 2 * ((1 / (p : ℝ) ^ 2) / (1 / (p : ℝ) ^ 2 + wd)) *
        (1 / (p : ℝ) ^ 2 + wd) / (1 / (p : ℝ) ^ 2) = 2 := by
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      field_simp [hp_ne, ne_of_gt hα_pos, ne_of_gt hden_pos]
    rwa [harg]

/-- **Task-2 Native Spectral GD Convergence for `SparseMoE`:**
trains all expert Task-2 readout weights simultaneously on `sparseMoEFeatureMap π_in` (`α = 1 / p²`)
to `ε`-accuracy and exact zero 0-1 classification error on ALL `p²` inputs! -/
theorem sparseMoE_gd_convergence_task2
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η wd ε : ℝ} (hwd : 0 ≤ wd)
    (hr0 : 0 < η * (1 / (p : ℝ) ^ 2 + wd)) (hr1 : η * (1 / (p : ℝ) ^ 2 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ j : Fin p × Fin p,
        ((0 : ℝ) - ((1 / (p : ℝ) ^ 2) / (1 / (p : ℝ) ^ 2 + wd)) *
          sparseMoETask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 / (p : ℝ) ^ 2 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 / (p : ℝ) ^ 2 + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ j : Fin p × Fin p,
      (spectralGDTrajectory (sparseMoEFeatureMap π_in)
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t y j -
        ((1 / (p : ℝ) ^ 2) / (1 / (p : ℝ) ^ 2 + wd)) * sparseMoETask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
      spectralPred (sparseMoEFeatureMap π_in)
        (spectralGDTrajectory (sparseMoEFeatureMap π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (sparseMoEFeatureMap π_in)
        (spectralGDTrajectory (sparseMoEFeatureMap π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget π_in π_out x)) := by
  have hG := sparseMoEFeatureMap_isSpectralProjGram π_in
  have hreal : ∀ x y, (if y = relabelFoldedTarget π_in π_out x then (1 : ℝ) else 0) =
      spectralPred (sparseMoEFeatureMap π_in) (sparseMoETask2Readout π_in π_out) x y := by
    intro x y
    unfold spectralPred sparseMoETask2Readout
    simp_rw [sparseMoEFeatureMap_eq_indicator, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
  have hconv := spectral_gd_convergence_time hG (W_star := sparseMoETask2Readout π_in π_out)
    (fun _ => rfl) hreal hwd hr0 hr1 hε (fun _ _ => 0) (fun _ => rfl) t ht_eps
  have hα_pos : 0 < (1 / (p : ℝ) ^ 2) := hG.alpha_pos
  have hden_pos : 0 < 1 / (p : ℝ) ^ 2 + wd := by linarith
  have hcls := spectral_gd_zero_class_error_after_T hG (relabelFoldedTarget π_in π_out)
    (W_star := sparseMoETask2Readout π_in π_out) (fun _ => rfl) hreal hwd hr0 hr1
    (B₀ := (1 / (p : ℝ) ^ 2) / (1 / (p : ℝ) ^ 2 + wd)) (by positivity)
    (fun _ _ => 0) ?_ t ?_
  · exact ⟨hconv.1, hcls⟩
  · intro x y
    unfold spectralPred
    simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
    by_cases h : y = relabelFoldedTarget π_in π_out x
    · simp only [h, ↓reduceIte, mul_one]
      rw [abs_of_nonneg (by positivity)]
    · simp only [h, ↓reduceIte, mul_zero, abs_zero]
      positivity
  · have harg : 2 * ((1 / (p : ℝ) ^ 2) / (1 / (p : ℝ) ^ 2 + wd)) *
        (1 / (p : ℝ) ^ 2 + wd) / (1 / (p : ℝ) ^ 2) = 2 := by
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      field_simp [hp_ne, ne_of_gt hα_pos, ne_of_gt hden_pos]
    rwa [harg]

end SparseMoESection

/-! ## Section 4: Architecture 10 — Genuine Sequential `1/L`-Scaled Deep Residual Network (`ScaledResNet`) -/

section ScaledResNetSection

/-- Euclidean `L₂` norm `‖v‖₂ = √(∑ t, (v t)²)` on hidden state space `Fin d → ℝ`. -/
def resL2Norm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ t : Fin d, (v t) ^ 2)

theorem resL2Norm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ resL2Norm v :=
  Real.sqrt_nonneg _

theorem resL2Norm_sq {d : ℕ} (v : Fin d → ℝ) :
    (resL2Norm v) ^ 2 = ∑ t : Fin d, (v t) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem resL2Norm_smul_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin d → ℝ) :
    resL2Norm (fun t => c * v t) = c * resL2Norm v := by
  unfold resL2Norm
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem resL2Norm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    resL2Norm (fun t => u t + v t) ≤ resL2Norm u + resL2Norm v := by
  have hcs_sq : (∑ t : Fin d, u t * v t) ^ 2 ≤
      (∑ t : Fin d, (u t) ^ 2) * (∑ t : Fin d, (v t) ^ 2) := by
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (u i * v j - u j * v i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum1 : (∑ i : Fin d, ∑ j : Fin d, (u i) ^ 2 * (v j) ^ 2) =
        (∑ t : Fin d, (u t) ^ 2) * (∑ t : Fin d, (v t) ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsum2 : (∑ i : Fin d, ∑ j : Fin d, (u j) ^ 2 * (v i) ^ 2) =
        (∑ t : Fin d, (u t) ^ 2) * (∑ t : Fin d, (v t) ^ 2) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsum3 : (∑ i : Fin d, ∑ j : Fin d, (u i * v i) * (u j * v j)) =
        (∑ t : Fin d, u t * v t) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hexp : (∑ i : Fin d, ∑ j : Fin d, (u i * v j - u j * v i) ^ 2) =
        2 * ((∑ t : Fin d, (u t) ^ 2) * (∑ t : Fin d, (v t) ^ 2) -
          (∑ t : Fin d, u t * v t) ^ 2) := by
      have hpt : ∀ i j : Fin d, (u i * v j - u j * v i) ^ 2 =
          (u i) ^ 2 * (v j) ^ 2 - 2 * ((u i * v i) * (u j * v j)) + (u j) ^ 2 * (v i) ^ 2 :=
        fun _ _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum1, hsum2]
      have hsum3' : (∑ i : Fin d, ∑ j : Fin d, 2 * ((u i * v i) * (u j * v j))) =
          2 * (∑ t : Fin d, u t * v t) ^ 2 := by
        rw [← hsum3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [hsum3']
      ring
    linarith
  have hcs : ∑ t : Fin d, u t * v t ≤ resL2Norm u * resL2Norm v := by
    have hprod_nn : 0 ≤ resL2Norm u * resL2Norm v :=
      mul_nonneg (resL2Norm_nonneg u) (resL2Norm_nonneg v)
    have hsq_le : (∑ t : Fin d, u t * v t) ^ 2 ≤ (resL2Norm u * resL2Norm v) ^ 2 := by
      rw [mul_pow, resL2Norm_sq, resL2Norm_sq]
      exact hcs_sq
    by_cases hsign : 0 ≤ ∑ t : Fin d, u t * v t
    · nlinarith
    · linarith
  have hsq : ∑ t : Fin d, (u t + v t) ^ 2 ≤ (resL2Norm u + resL2Norm v) ^ 2 := by
    have hexp : (∑ t : Fin d, (u t + v t) ^ 2) =
        (∑ t : Fin d, (u t) ^ 2) + 2 * (∑ t : Fin d, u t * v t) + (∑ t : Fin d, (v t) ^ 2) := by
      have hpt : ∀ t : Fin d, (u t + v t) ^ 2 = (u t) ^ 2 + 2 * (u t * v t) + (v t) ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, resL2Norm_sq, resL2Norm_sq]
    linarith
  calc resL2Norm (fun t => u t + v t)
      ≤ Real.sqrt ((resL2Norm u + resL2Norm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = resL2Norm u + resL2Norm v :=
        Real.sqrt_sq (add_nonneg (resL2Norm_nonneg u) (resL2Norm_nonneg v))

/-- One parameterized state-consuming bilinear residual block acting on hidden state `h : Fin d → ℝ`:
`f(h)_t = ∑ j, W_out t j * ((∑ s, W_gate j s * h s) * (∑ s, W_up j s * h s))`. -/
structure ScaledResBlock (d m_blk : ℕ) where
  W_gate : Fin m_blk → Fin d → ℝ
  W_up : Fin m_blk → Fin d → ℝ
  W_out : Fin d → Fin m_blk → ℝ

/-- Output of a single `ScaledResBlock` genuinely consuming the previous hidden state `h : Fin d → ℝ`. -/
def resBlockOut {d m_blk : ℕ} (blk : ScaledResBlock d m_blk) (h : Fin d → ℝ) : Fin d → ℝ :=
  fun t => ∑ j : Fin m_blk, blk.W_out t j *
    ((∑ s : Fin d, blk.W_gate j s * h s) * (∑ s : Fin d, blk.W_up j s * h s))

/-- One sequential `1/L`-scaled residual update step `h_{ℓ+1} = h_ℓ + (1 / L) • f_ℓ(h_ℓ)`. -/
def scaledResStep {d m_blk : ℕ} (L : ℕ) (h : Fin d → ℝ) (blk : ScaledResBlock d m_blk) :
    Fin d → ℝ :=
  fun t => h t + (1 / (L : ℝ)) * resBlockOut blk h t

variable {p q L d m_blk : ℕ} [NeZero p] [NeZero q]

/-- Depth-`L` genuine sequential `1/L`-scaled Residual Network (`ScaledResNet p L d m_blk`,
DeepNet / μP scaling): starts from initial hidden state `h_0 = E_in x` and sequentially updates
`h_{ℓ+1} = h_ℓ + (1 / L) • f_ℓ(h_ℓ)` for `ℓ = 0, ..., L - 1`. -/
structure ScaledResNet (p L d m_blk : ℕ) [NeZero p] where
  E_in : ZMod p × ZMod p → Fin d → ℝ
  blocks : Fin L → ScaledResBlock d m_blk
  U : ZMod p → Fin d → ℝ

/-- Intermediate sequential hidden state `h_k(x)` after applying the first `k` residual blocks
(`k ≤ L`), starting from `h_0(x) = θ.E_in x`. -/
def scaledResNetStateAt (θ : ScaledResNet p L d m_blk) (x : ZMod p × ZMod p) :
    (k : ℕ) → k ≤ L → (Fin d → ℝ)
  | 0, _ => θ.E_in x
  | k + 1, hk =>
      let h_prev := scaledResNetStateAt θ x k (Nat.le_of_succ_le hk)
      scaledResStep L h_prev (θ.blocks ⟨k, hk⟩)

/-- Final hidden state `h_L(x)` of `ScaledResNet p L d m_blk` after all `L` sequential residual blocks. -/
def scaledResNetState (θ : ScaledResNet p L d m_blk) (x : ZMod p × ZMod p) : Fin d → ℝ :=
  scaledResNetStateAt θ x L (le_refl L)

/-- Output logits of `ScaledResNet p L d m_blk`. -/
def scaledResNetLogits (θ : ScaledResNet p L d m_blk) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ t : Fin d, θ.U c t * scaledResNetState θ x t

/-- Canonical `Objects.Architecture.RepFactorization` exposing the final residual state `h_L`. -/
def scaledResNetRepFactorization (p L d m_blk : ℕ) [NeZero p] :
    RepFactorization (ScaledResNet p L d m_blk) (ZMod p × ZMod p) (Fin d → ℝ) (ZMod p → ℝ)
      scaledResNetLogits where
  featureMap θ x := scaledResNetState θ x
  head θ h c := ∑ t : Fin d, θ.U c t * h t
  factor_eq _ _ := rfl

/-- Parameter-free one-hot pair input encoder embedding `(a, b) : ZMod p × ZMod p` into
`Fin (4 * p) → ℝ`: slots `0 .. p - 1` hold `oneHot a`, slots `p .. 2 * p - 1` hold `oneHot b`,
and feature slots `2 * p .. 4 * p - 1` start at `0`. -/
def oneHotPairEmbed (x : ZMod p × ZMod p) (t : Fin (4 * p)) : ℝ :=
  if ht1 : t.val < p then
    oneHot x.1 ((zmodEquivFin p).symm ⟨t.val, ht1⟩)
  else if ht2 : t.val < 2 * p then
    oneHot x.2 ((zmodEquivFin p).symm ⟨t.val - p, by omega⟩)
  else 0

/-- Projection extracting the `2 * p`-dimensional accumulated Fourier feature register
(`2 * p .. 4 * p - 1`) from a `4 * p`-dimensional `ScaledResNet` hidden state. -/
def resFeatureSlice {p : ℕ} (h : Fin (4 * p) → ℝ) (i : Fin (2 * p)) : ℝ :=
  h ⟨2 * p + i.val, by omega⟩

private theorem sum_fin_four_mul_of_zero_lo {p : ℕ} (f : Fin (4 * p) → ℝ)
    (hlo : ∀ t : Fin (4 * p), t.val < 2 * p → f t = 0) :
    (∑ t : Fin (4 * p), f t) = ∑ i : Fin (2 * p), f ⟨2 * p + i.val, by omega⟩ := by
  let e : Fin (2 * p) ⊕ Fin (2 * p) ≃ Fin (4 * p) :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨2 * p + i.val, by omega⟩)
      invFun := fun t =>
        if ht : t.val < 2 * p then Sum.inl ⟨t.val, ht⟩
        else Sum.inr ⟨t.val - 2 * p, by omega⟩
      left_inv := by
        rintro (i | i)
        · simp [i.isLt]
        · have hnot : ¬ (2 * p + i.val < 2 * p) := by omega
          simp [hnot]
      right_inv := by
        intro t
        by_cases ht : t.val < 2 * p
        · simp [ht]
        · simp only [ht, ↓reduceDIte, Sum.elim_inr]
          ext; dsimp only; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hzero : (∑ i : Fin (2 * p), f (e (Sum.inl i))) = 0 :=
    Finset.sum_eq_zero fun i _ => hlo (e (Sum.inl i)) i.isLt
  rw [hzero, zero_add]
  rfl

/-- Explicit state-consuming bilinear Fourier residual block (`d = 4 * p`, `m_blk = 2 * p`):
reads the live hidden state `h` on the preserved input register (`0 .. 2 * p - 1`) via `W_gate`
and `W_up`, and writes `fourierFeatureMap π x` into the feature register (`2 * p .. 4 * p - 1`)
via `W_out` while leaving the input register untouched. -/
def fourierResBlock (π : Equiv.Perm (ZMod p)) : ScaledResBlock (4 * p) (2 * p) where
  W_gate j s :=
    if hs : s.val < p then (fourierGLUNet π).W_gate j ((zmodEquivFin p).symm ⟨s.val, hs⟩)
    else 0
  W_up j s :=
    if hs : p ≤ s.val ∧ s.val < 2 * p then
      (fourierGLUNet π).W_up j ((zmodEquivFin p).symm ⟨s.val - p, by omega⟩)
    else 0
  W_out t j :=
    if ht : 2 * p ≤ t.val then
      let i : Fin (2 * p) := ⟨t.val - 2 * p, by omega⟩
      let qt := (pairIdxEquiv p).symm i
      let k := qt.1
      if qt.2.val = 0 then
        if 2 * k.val ≤ p then
          if j = pairIdxEquiv p (k, 0) then 1
          else if j = pairIdxEquiv p (k, 1) then -1 else 0
        else
          if j = pairIdxEquiv p (negFin k, 0) then 1
          else if j = pairIdxEquiv p (negFin k, 1) then -1 else 0
      else
        if k.val = 0 ∨ 2 * k.val = p then 0
        else if 2 * k.val < p then
          if j = pairIdxEquiv p (negFin k, 0) ∨ j = pairIdxEquiv p (negFin k, 1) then -1 else 0
        else
          if j = pairIdxEquiv p (k, 0) ∨ j = pairIdxEquiv p (k, 1) then 1 else 0
    else 0

/-- For ANY hidden state `h : Fin (4 * p) → ℝ` matching `oneHotPairEmbed x` on the input register
`0 .. 2 * p - 1`, `resBlockOut (fourierResBlock π) h` writes `0` on `0 .. 2 * p - 1` and
`fourierFeatureMap π x` on `2 * p .. 4 * p - 1`. -/
theorem fourierResBlock_out (π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) (h : Fin (4 * p) → ℝ)
    (hin : ∀ s : Fin (4 * p), s.val < 2 * p → h s = oneHotPairEmbed x s) (t : Fin (4 * p)) :
    resBlockOut (fourierResBlock π) h t =
      if ht : 2 * p ≤ t.val then fourierFeatureMap π x ⟨t.val - 2 * p, by omega⟩ else 0 := by
  have hgate : ∀ j : Fin (2 * p),
      (∑ s : Fin (4 * p), (fourierResBlock π).W_gate j s * h s) =
        (fourierGLUNet π).W_gate j x.1 := by
    intro j
    let s₀ : Fin (4 * p) := ⟨(zmodEquivFin p x.1).val, by have := (zmodEquivFin p x.1).isLt; omega⟩
    have hpt : ∀ s : Fin (4 * p), (fourierResBlock π).W_gate j s * h s =
        if s = s₀ then (fourierGLUNet π).W_gate j x.1 else 0 := by
      intro s
      by_cases hs : s = s₀
      · subst hs
        have hlt : s₀.val < p := (zmodEquivFin p x.1).isLt
        have hlt2 : s₀.val < 2 * p := by omega
        have heq_a : (zmodEquivFin p).symm ⟨s₀.val, hlt⟩ = x.1 := by
          have : (⟨s₀.val, hlt⟩ : Fin p) = zmodEquivFin p x.1 := Fin.ext rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hin s₀ hlt2]
        unfold fourierResBlock oneHotPairEmbed
        simp only [hlt, ↓reduceDIte, heq_a, ↓reduceIte, oneHot, mul_one]
      · by_cases hlt : s.val < p
        · have hlt2 : s.val < 2 * p := by omega
          have hne_a : (zmodEquivFin p).symm ⟨s.val, hlt⟩ ≠ x.1 := by
            intro h'
            apply hs
            ext
            have := congrArg (zmodEquivFin p) h'
            rw [Equiv.apply_symm_apply] at this
            simpa [s₀] using congrArg Fin.val this
          rw [hin s hlt2]
          unfold fourierResBlock oneHotPairEmbed oneHot
          simp only [hlt, ↓reduceDIte, hne_a, hs, ↓reduceIte, mul_zero]
        · unfold fourierResBlock
          simp only [hlt, ↓reduceDIte, hs, ↓reduceIte, zero_mul]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hup : ∀ j : Fin (2 * p),
      (∑ s : Fin (4 * p), (fourierResBlock π).W_up j s * h s) =
        (fourierGLUNet π).W_up j x.2 := by
    intro j
    let s₁ : Fin (4 * p) :=
      ⟨p + (zmodEquivFin p x.2).val, by have := (zmodEquivFin p x.2).isLt; omega⟩
    have hpt : ∀ s : Fin (4 * p), (fourierResBlock π).W_up j s * h s =
        if s = s₁ then (fourierGLUNet π).W_up j x.2 else 0 := by
      intro s
      by_cases hs : s = s₁
      · subst hs
        have hlt_b : (zmodEquivFin p x.2).val < p := (zmodEquivFin p x.2).isLt
        have hge : p ≤ s₁.val := by dsimp only [s₁]; omega
        have hlt2 : s₁.val < 2 * p := by dsimp only [s₁]; omega
        have hnot1 : ¬ (s₁.val < p) := by omega
        have hsub_lt : s₁.val - p < p := by omega
        have heq_b : (zmodEquivFin p).symm ⟨s₁.val - p, hsub_lt⟩ = x.2 := by
          have : (⟨s₁.val - p, hsub_lt⟩ : Fin p) = zmodEquivFin p x.2 := by
            ext; dsimp only [s₁]; omega
          rw [this, Equiv.symm_apply_apply]
        rw [hin s₁ hlt2]
        unfold fourierResBlock oneHotPairEmbed oneHot
        simp only [hge, hlt2, and_self, hnot1, ↓reduceDIte, heq_b, ↓reduceIte, mul_one]
      · by_cases hmid : p ≤ s.val ∧ s.val < 2 * p
        · have hnot1 : ¬ (s.val < p) := by omega
          have hsub_lt : s.val - p < p := by omega
          have hne_b : (zmodEquivFin p).symm ⟨s.val - p, hsub_lt⟩ ≠ x.2 := by
            intro h'
            apply hs
            ext
            have := congrArg (zmodEquivFin p) h'
            rw [Equiv.apply_symm_apply] at this
            have hv := congrArg Fin.val this
            dsimp only [s₁] at hv ⊢
            omega
          rw [hin s hmid.2]
          unfold fourierResBlock oneHotPairEmbed oneHot
          simp only [hmid, hnot1, ↓reduceDIte, hne_b, hs, ↓reduceIte, mul_zero]
        · unfold fourierResBlock
          simp only [hmid, ↓reduceDIte, hs, ↓reduceIte, zero_mul]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold resBlockOut
  simp_rw [hgate, hup]
  by_cases ht : 2 * p ≤ t.val
  · simp only [ht, ↓reduceDIte]
    rw [← gluNet_internal_fourier_rep π]
    change ∑ j : Fin (2 * p), (fourierResBlock π).W_out t j * gluHidden (fourierGLUNet π) x j =
      gluFourierFeatures π x ⟨t.val - 2 * p, by omega⟩
    unfold fourierResBlock gluFourierFeatures
    simp only [ht, ↓reduceDIte]
    have h01 : ∀ k' : Fin p, pairIdxEquiv p (k', 0) ≠ pairIdxEquiv p (k', 1) := by
      intro k' heq
      have := congrArg Prod.snd ((pairIdxEquiv p).injective heq)
      exact (by decide : (0 : Fin 2) ≠ 1) this
    have hsub_sum : ∀ k' : Fin p,
        (∑ j : Fin (2 * p),
          (if j = pairIdxEquiv p (k', 0) then (1 : ℝ)
           else if j = pairIdxEquiv p (k', 1) then -1 else 0) * gluHidden (fourierGLUNet π) x j) =
        gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k', 0)) -
          gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k', 1)) := by
      intro k'
      have hpt : ∀ j : Fin (2 * p),
          (if j = pairIdxEquiv p (k', 0) then (1 : ℝ)
           else if j = pairIdxEquiv p (k', 1) then -1 else 0) * gluHidden (fourierGLUNet π) x j =
          (if j = pairIdxEquiv p (k', 0) then gluHidden (fourierGLUNet π) x j else 0) -
          (if j = pairIdxEquiv p (k', 1) then gluHidden (fourierGLUNet π) x j else 0) := by
        intro j
        by_cases h0 : j = pairIdxEquiv p (k', 0)
        · subst h0; simp [h01 k']
        · by_cases h1 : j = pairIdxEquiv p (k', 1)
          · subst h1; simp [h0]
          · simp [h0, h1]
      simp_rw [hpt]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hadd_sum : ∀ k' : Fin p,
        (∑ j : Fin (2 * p),
          (if j = pairIdxEquiv p (k', 0) ∨ j = pairIdxEquiv p (k', 1) then (1 : ℝ) else 0) *
            gluHidden (fourierGLUNet π) x j) =
        gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k', 0)) +
          gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k', 1)) := by
      intro k'
      have hpt : ∀ j : Fin (2 * p),
          (if j = pairIdxEquiv p (k', 0) ∨ j = pairIdxEquiv p (k', 1) then (1 : ℝ) else 0) *
            gluHidden (fourierGLUNet π) x j =
          (if j = pairIdxEquiv p (k', 0) then gluHidden (fourierGLUNet π) x j else 0) +
          (if j = pairIdxEquiv p (k', 1) then gluHidden (fourierGLUNet π) x j else 0) := by
        intro j
        by_cases h0 : j = pairIdxEquiv p (k', 0)
        · subst h0; simp [h01 k']
        · by_cases h1 : j = pairIdxEquiv p (k', 1)
          · subst h1; simp [h0]
          · simp [h0, h1]
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hneg_add_sum : ∀ k' : Fin p,
        (∑ j : Fin (2 * p),
          (if j = pairIdxEquiv p (k', 0) ∨ j = pairIdxEquiv p (k', 1) then (-1 : ℝ) else 0) *
            gluHidden (fourierGLUNet π) x j) =
        -(gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k', 0)) +
          gluHidden (fourierGLUNet π) x (pairIdxEquiv p (k', 1))) := by
      intro k'
      have hpt : ∀ j : Fin (2 * p),
          (if j = pairIdxEquiv p (k', 0) ∨ j = pairIdxEquiv p (k', 1) then (-1 : ℝ) else 0) *
            gluHidden (fourierGLUNet π) x j =
          -((if j = pairIdxEquiv p (k', 0) ∨ j = pairIdxEquiv p (k', 1) then (1 : ℝ) else 0) *
            gluHidden (fourierGLUNet π) x j) := by
        intro j; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_neg_distrib, hadd_sum k']
    by_cases hr : ((pairIdxEquiv p).symm ⟨t.val - 2 * p, by omega⟩).2.val = 0
    · simp only [hr, ↓reduceIte]
      by_cases hk : 2 * ((pairIdxEquiv p).symm ⟨t.val - 2 * p, by omega⟩).1.val ≤ p
      · simp only [hk, ↓reduceIte]; exact hsub_sum _
      · simp only [hk, ↓reduceIte]; exact hsub_sum _
    · simp only [hr, ↓reduceIte]
      by_cases hsc : ((pairIdxEquiv p).symm ⟨t.val - 2 * p, by omega⟩).1.val = 0 ∨
          2 * ((pairIdxEquiv p).symm ⟨t.val - 2 * p, by omega⟩).1.val = p
      · simp only [hsc, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      · simp only [hsc, ↓reduceIte]
        by_cases hlt : 2 * ((pairIdxEquiv p).symm ⟨t.val - 2 * p, by omega⟩).1.val < p
        · simp only [hlt, ↓reduceIte]; exact hneg_add_sum _
        · simp only [hlt, ↓reduceIte]; exact hadd_sum _
  · simp only [ht, ↓reduceDIte, fourierResBlock, zero_mul, Finset.sum_const_zero]

/-- Explicit depth-`L` (`1 ≤ L`) genuine sequential `1/L`-scaled Fourier ResNet (`d = 4 * p`,
`m_blk = 2 * p`) using a two-register residual stream:
* `E_in = oneHotPairEmbed` initializes the preserved input register (`0 .. 2 * p - 1`) to
  `(oneHot a, oneHot b)` and the feature register (`2 * p .. 4 * p - 1`) to `0`.
* Every sequential block `ℓ : Fin L` reads the live hidden state `h_ℓ` on the input register and
  writes `(1 / L) • fourierFeatureMap π x` into the feature register (zero identity padding!).
* The linear readout `U` reads the accumulated Fourier feature register `2 * p .. 4 * p - 1`. -/
def fourierScaledResNet (L : ℕ) (π : Equiv.Perm (ZMod p)) :
    ScaledResNet p L (4 * p) (2 * p) where
  E_in := oneHotPairEmbed
  blocks _ := fourierResBlock π
  U c t :=
    if ht : 2 * p ≤ t.val then
      let qr := (pairIdxEquiv p).symm ⟨t.val - 2 * p, by omega⟩
      if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
      else Real.sin (fourierAngle π qr.1 c)
    else 0

/-- Exact closed-form trajectory of `fourierScaledResNet L π` at every intermediate depth `k ≤ L`:
the input register (`0 .. 2 * p - 1`) is preserved as `oneHotPairEmbed x`, while the feature
register (`2 * p .. 4 * p - 1`) accumulates `(k / L) • fourierFeatureMap π x`. -/
theorem fourierScaledResNet_stateAt (L : ℕ) (π : Equiv.Perm (ZMod p))
    (x : ZMod p × ZMod p) (k : ℕ) (hk : k ≤ L) (t : Fin (4 * p)) :
    scaledResNetStateAt (fourierScaledResNet L π) x k hk t =
      if ht : t.val < 2 * p then oneHotPairEmbed x t
      else ((k : ℝ) / (L : ℝ)) * fourierFeatureMap π x ⟨t.val - 2 * p, by omega⟩ := by
  induction k generalizing t with
  | zero =>
    unfold scaledResNetStateAt fourierScaledResNet
    dsimp only
    by_cases ht : t.val < 2 * p
    · simp [ht]
    · have hge1 : ¬ (t.val < p) := by omega
      simp [ht, oneHotPairEmbed, hge1]
  | succ k ih =>
    have hk' : k ≤ L := Nat.le_of_succ_le hk
    have hin : ∀ s : Fin (4 * p), s.val < 2 * p →
        scaledResNetStateAt (fourierScaledResNet L π) x k hk' s = oneHotPairEmbed x s := by
      intro s hs; rw [ih hk' s]; simp [hs]
    change scaledResNetStateAt (fourierScaledResNet L π) x k hk' t +
        (1 / (L : ℝ)) * resBlockOut (fourierResBlock π)
          (scaledResNetStateAt (fourierScaledResNet L π) x k hk') t = _
    rw [ih hk' t, fourierResBlock_out π x _ hin t]
    by_cases ht : t.val < 2 * p
    · have hnot : ¬ (2 * p ≤ t.val) := by omega
      simp [ht, hnot]
    · have hge : 2 * p ≤ t.val := by omega
      simp only [ht, hge, ↓reduceDIte]
      push_cast
      ring

/-- Every sequential block `ℓ : Fin L` of `fourierScaledResNet L π`, evaluated on the live state
`h_ℓ(x)`, produces exact feature-register increment `fourierFeatureMap π x`. -/
theorem fourierScaledResNet_layer_feature_eq (π : Equiv.Perm (ZMod p))
    (ℓ : Fin L) (x : ZMod p × ZMod p) :
    resFeatureSlice
      (resBlockOut ((fourierScaledResNet L π).blocks ℓ)
        (scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt))) =
      fourierFeatureMap π x := by
  funext i
  unfold resFeatureSlice
  have hin : ∀ s : Fin (4 * p), s.val < 2 * p →
      scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt) s =
        oneHotPairEmbed x s := by
    intro s hs
    rw [fourierScaledResNet_stateAt L π x ℓ.val (Nat.le_of_lt ℓ.isLt) s]
    simp [hs]
  change resBlockOut (fourierResBlock π) _ ⟨2 * p + i.val, _⟩ = _
  rw [fourierResBlock_out π x _ hin ⟨2 * p + i.val, by omega⟩]
  have hge : 2 * p ≤ (⟨2 * p + i.val, by omega⟩ : Fin (4 * p)).val := by dsimp only; omega
  simp only [hge, ↓reduceDIte]
  congr 1
  ext; dsimp only; omega

/-- **All-Layers-Active Theorem for Sequential `ScaledResNet` (`1 ≤ L`):**
every single sequential layer `ℓ : Fin L`, applied to the live hidden state `h_ℓ(x)`, produces an
exact residual step `h_{ℓ+1}(x) - h_ℓ(x) = (1 / L) • f_ℓ(h_ℓ(x))` with squared Euclidean norm
`p / L²` and strictly positive Euclidean norm `√p / L > 0` on EVERY input `x`. -/
theorem scaledResNet_all_layers_active (hL : 1 ≤ L) (π : Equiv.Perm (ZMod p))
    (ℓ : Fin L) (x : ZMod p × ZMod p) :
    (∑ t : Fin (4 * p),
      (scaledResNetStateAt (fourierScaledResNet L π) x (ℓ.val + 1) ℓ.isLt t -
        scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt) t) ^ 2) =
      (p : ℝ) / (L : ℝ) ^ 2 ∧
    0 < resL2Norm (fun t =>
      scaledResNetStateAt (fourierScaledResNet L π) x (ℓ.val + 1) ℓ.isLt t -
        scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt) t) ∧
    resL2Norm (fun t =>
      scaledResNetStateAt (fourierScaledResNet L π) x (ℓ.val + 1) ℓ.isLt t -
        scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt) t) =
      Real.sqrt (p : ℝ) / (L : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ t : Fin (4 * p),
      scaledResNetStateAt (fourierScaledResNet L π) x (ℓ.val + 1) ℓ.isLt t -
        scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt) t =
      if ht : 2 * p ≤ t.val then
        (1 / (L : ℝ)) * fourierFeatureMap π x ⟨t.val - 2 * p, by omega⟩
      else 0 := by
    intro t
    have hin : ∀ s : Fin (4 * p), s.val < 2 * p →
        scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt) s =
          oneHotPairEmbed x s := by
      intro s hs
      rw [fourierScaledResNet_stateAt L π x ℓ.val (Nat.le_of_lt ℓ.isLt) s]
      simp [hs]
    change (scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt) t +
        (1 / (L : ℝ)) * resBlockOut (fourierResBlock π)
          (scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt)) t) -
        scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt) t = _
    rw [add_sub_cancel_left, fourierResBlock_out π x _ hin t]
    by_cases ht : 2 * p ≤ t.val
    · simp [ht]
    · simp [ht]
  have hphi_norm : (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2) = (p : ℝ) := by
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpair : ∀ k : Fin p,
        (∑ r : Fin 2, (fourierFeatureMap π x (pairIdxEquiv p (k, r))) ^ 2) = 1 := by
      intro k
      rw [Fin.sum_univ_two]
      unfold fourierFeatureMap
      simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide]
      exact Real.cos_sq_add_sin_sq _
    simp_rw [hpair]
    simp
  have hsq : (∑ t : Fin (4 * p),
      (scaledResNetStateAt (fourierScaledResNet L π) x (ℓ.val + 1) ℓ.isLt t -
        scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt) t) ^ 2) =
      (p : ℝ) / (L : ℝ) ^ 2 := by
    rw [sum_fin_four_mul_of_zero_lo]
    · have hpt : ∀ i : Fin (2 * p),
          (scaledResNetStateAt (fourierScaledResNet L π) x (ℓ.val + 1) ℓ.isLt ⟨2 * p + i.val, by omega⟩ -
            scaledResNetStateAt (fourierScaledResNet L π) x ℓ.val (Nat.le_of_lt ℓ.isLt)
              ⟨2 * p + i.val, by omega⟩) ^ 2 =
          ((1 / (L : ℝ)) * fourierFeatureMap π x i) ^ 2 := by
        intro i
        rw [hstep ⟨2 * p + i.val, by omega⟩]
        have hge : 2 * p ≤ (⟨2 * p + i.val, by omega⟩ : Fin (4 * p)).val := by dsimp only; omega
        simp only [hge, ↓reduceDIte]
        have hidx : (⟨2 * p + i.val - 2 * p, by omega⟩ : Fin (2 * p)) = i := by
          ext; dsimp only; omega
        rw [hidx]
      simp_rw [hpt, mul_pow, ← Finset.mul_sum, hphi_norm]
      ring
    · intro t ht
      rw [hstep t]
      have hnot : ¬ (2 * p ≤ t.val) := by omega
      simp [hnot]
  refine ⟨hsq, ?_, ?_⟩
  · unfold resL2Norm; rw [hsq]; exact Real.sqrt_pos.mpr (div_pos hp_pos (sq_pos_of_pos hL_pos))
  · unfold resL2Norm; rw [hsq, Real.sqrt_div (le_of_lt hp_pos), Real.sqrt_sq (le_of_lt hL_pos)]

/-- **Sequential Discrete Gronwall Exponential Lipschitz & Uniform-Norm Theorem for `ScaledResNet`
(`1 ≤ L`):**
1. **General sequential Discrete Gronwall Lipschitz bound:** for ANY genuine state-consuming
   `ScaledResNet p L d m_blk` whose blocks `f_ℓ(h) = resBlockOut (θ.blocks ℓ) h` are `K`-Lipschitz
   on state space (`‖f_ℓ(h) - f_ℓ(h')‖₂ ≤ K · ‖h - h'‖₂`, `0 ≤ K`),
   `‖h_L(x) - h_L(y)‖₂ ≤ (1 + K / L)^L · ‖h_0(x) - h_0(y)‖₂ ≤ exp(K) · ‖h_0(x) - h_0(y)‖₂`
   — completely independent of depth `L`!
2. **Depth-independent uniform hidden-state norm bound:** if additionally `‖f_ℓ(0)‖₂ ≤ B₀`
   (`0 ≤ B₀`), then
   `‖h_L(x)‖₂ ≤ (1 + K / L)^L · (‖h_0(x)‖₂ + B₀) ≤ exp(K) · (‖h_0(x)‖₂ + B₀)`.
3. **Constructive Fourier witness (`fourierScaledResNet L π`):** uses a two-register residual
   stream (preserved input register `0 .. 2 * p - 1` + accumulated Fourier register
   `2 * p .. 4 * p - 1`) so all `L` sequential blocks read the live state `h_ℓ` and constructively
   accumulate `resFeatureSlice (scaledResNetState (fourierScaledResNet L π) x) = fourierFeatureMap π x`. -/
theorem scaledResNet_depth_independent_lipschitz (hL : 1 ≤ L) (π : Equiv.Perm (ZMod p)) :
    (∀ (θ : ScaledResNet p L d m_blk) (x y : ZMod p × ZMod p) (K : ℝ), 0 ≤ K →
      (∀ (ℓ : Fin L) (h h' : Fin d → ℝ),
        resL2Norm (fun t => resBlockOut (θ.blocks ℓ) h t - resBlockOut (θ.blocks ℓ) h' t) ≤
          K * resL2Norm (fun t => h t - h' t)) →
      resL2Norm (fun t => scaledResNetState θ x t - scaledResNetState θ y t) ≤
        (1 + K / (L : ℝ)) ^ L * resL2Norm (fun t => θ.E_in x t - θ.E_in y t) ∧
      resL2Norm (fun t => scaledResNetState θ x t - scaledResNetState θ y t) ≤
        Real.exp K * resL2Norm (fun t => θ.E_in x t - θ.E_in y t)) ∧
    (∀ (θ : ScaledResNet p L d m_blk) (x : ZMod p × ZMod p) (K B₀ : ℝ), 0 ≤ K → 0 ≤ B₀ →
      (∀ (ℓ : Fin L) (h h' : Fin d → ℝ),
        resL2Norm (fun t => resBlockOut (θ.blocks ℓ) h t - resBlockOut (θ.blocks ℓ) h' t) ≤
          K * resL2Norm (fun t => h t - h' t)) →
      (∀ ℓ : Fin L, resL2Norm (resBlockOut (θ.blocks ℓ) (fun _ => 0)) ≤ B₀) →
      resL2Norm (scaledResNetState θ x) ≤
        (1 + K / (L : ℝ)) ^ L * (resL2Norm (θ.E_in x) + B₀) ∧
      resL2Norm (scaledResNetState θ x) ≤
        Real.exp K * (resL2Norm (θ.E_in x) + B₀)) ∧
    ((fun x => resFeatureSlice (scaledResNetState (fourierScaledResNet L π) x)) =
      fourierFeatureMap π) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hgronwall_exp : ∀ K : ℝ, 0 ≤ K → (1 + K / (L : ℝ)) ^ L ≤ Real.exp K := by
    intro K hK_nn
    have h1p_nn : 0 ≤ 1 + K / (L : ℝ) := by positivity
    have h1p_exp : 1 + K / (L : ℝ) ≤ Real.exp (K / (L : ℝ)) := by
      linarith [Real.add_one_le_exp (K / (L : ℝ))]
    calc (1 + K / (L : ℝ)) ^ L
        ≤ (Real.exp (K / (L : ℝ))) ^ L := pow_le_pow_left₀ h1p_nn h1p_exp L
      _ = Real.exp ((L : ℝ) * (K / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp K := by congr 1; field_simp [hL_ne]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Sequential Discrete Gronwall Exponential Lipschitz Bound
    intro θ x y K hK_nn hK
    have h1p_nn : 0 ≤ 1 + K / (L : ℝ) := by positivity
    have hind : ∀ (k : ℕ) (hk : k ≤ L),
        resL2Norm (fun t => scaledResNetStateAt θ x k hk t - scaledResNetStateAt θ y k hk t) ≤
          (1 + K / (L : ℝ)) ^ k * resL2Norm (fun t => θ.E_in x t - θ.E_in y t) := by
      intro k
      induction k with
      | zero =>
        intro hk; simp [scaledResNetStateAt]
      | succ k ih =>
        intro hk
        have hk' : k ≤ L := Nat.le_of_succ_le hk
        let hx := scaledResNetStateAt θ x k hk'
        let hy := scaledResNetStateAt θ y k hk'
        let blk := θ.blocks ⟨k, hk⟩
        have hdiff_eq :
            (fun t => scaledResNetStateAt θ x (k + 1) hk t - scaledResNetStateAt θ y (k + 1) hk t) =
            fun t => (hx t - hy t) + (1 / (L : ℝ)) * (resBlockOut blk hx t - resBlockOut blk hy t) := by
          funext t
          simp only [scaledResNetStateAt, scaledResStep, hx, hy, blk]
          ring
        rw [hdiff_eq]
        have htri := resL2Norm_add_le (fun t => hx t - hy t)
          (fun t => (1 / (L : ℝ)) * (resBlockOut blk hx t - resBlockOut blk hy t))
        rw [resL2Norm_smul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))] at htri
        have hlip := hK ⟨k, hk⟩ hx hy
        have hstep : resL2Norm (fun t => hx t - hy t) +
            (1 / (L : ℝ)) * resL2Norm (fun t => resBlockOut blk hx t - resBlockOut blk hy t) ≤
            (1 + K / (L : ℝ)) * resL2Norm (fun t => hx t - hy t) := by
          have hm := mul_le_mul_of_nonneg_left hlip (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
          have heq : (1 / (L : ℝ)) * (K * resL2Norm (fun t => hx t - hy t)) =
              (K / (L : ℝ)) * resL2Norm (fun t => hx t - hy t) := by ring
          linarith
        have hih := ih hk'
        calc resL2Norm (fun t => (hx t - hy t) +
                (1 / (L : ℝ)) * (resBlockOut blk hx t - resBlockOut blk hy t))
            ≤ (1 + K / (L : ℝ)) * resL2Norm (fun t => hx t - hy t) := le_trans htri hstep
          _ ≤ (1 + K / (L : ℝ)) *
                ((1 + K / (L : ℝ)) ^ k * resL2Norm (fun t => θ.E_in x t - θ.E_in y t)) :=
                mul_le_mul_of_nonneg_left hih h1p_nn
          _ = (1 + K / (L : ℝ)) ^ (k + 1) * resL2Norm (fun t => θ.E_in x t - θ.E_in y t) := by
                rw [pow_succ']; ring
    have hL_bound := hind L (le_refl L)
    refine ⟨hL_bound, le_trans hL_bound ?_⟩
    exact mul_le_mul_of_nonneg_right (hgronwall_exp K hK_nn) (resL2Norm_nonneg _)
  · -- Part 2: Depth-Independent Uniform State Norm Bound
    intro θ x K B₀ hK_nn hB₀_nn hK hB₀
    have h1p_nn : 0 ≤ 1 + K / (L : ℝ) := by positivity
    have hblk_bound : ∀ (ℓ : Fin L) (h : Fin d → ℝ),
        resL2Norm (resBlockOut (θ.blocks ℓ) h) ≤ K * resL2Norm h + B₀ := by
      intro ℓ h
      have hsplit : resBlockOut (θ.blocks ℓ) h =
          fun t => (resBlockOut (θ.blocks ℓ) h t - resBlockOut (θ.blocks ℓ) (fun _ => 0) t) +
            resBlockOut (θ.blocks ℓ) (fun _ => 0) t := by
        funext t; ring
      rw [hsplit]
      have htri := resL2Norm_add_le
        (fun t => resBlockOut (θ.blocks ℓ) h t - resBlockOut (θ.blocks ℓ) (fun _ => 0) t)
        (resBlockOut (θ.blocks ℓ) (fun _ => 0))
      have hlip := hK ℓ h (fun _ => 0)
      have hsub0 : (fun t => h t - (0 : ℝ)) = h := by funext t; ring
      rw [hsub0] at hlip
      have h0 := hB₀ ℓ
      linarith
    have hind : ∀ (k : ℕ) (hk : k ≤ L),
        resL2Norm (scaledResNetStateAt θ x k hk) ≤
          (1 + K / (L : ℝ)) ^ k * (resL2Norm (θ.E_in x) + ((k : ℝ) / (L : ℝ)) * B₀) := by
      intro k
      induction k with
      | zero =>
        intro hk; simp [scaledResNetStateAt]
      | succ k ih =>
        intro hk
        have hk' : k ≤ L := Nat.le_of_succ_le hk
        let hx := scaledResNetStateAt θ x k hk'
        let blk := θ.blocks ⟨k, hk⟩
        have hstep_eq : scaledResNetStateAt θ x (k + 1) hk =
            fun t => hx t + (1 / (L : ℝ)) * resBlockOut blk hx t := rfl
        rw [hstep_eq]
        have htri := resL2Norm_add_le hx (fun t => (1 / (L : ℝ)) * resBlockOut blk hx t)
        rw [resL2Norm_smul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))] at htri
        have hbb := hblk_bound ⟨k, hk⟩ hx
        have h1 : resL2Norm (fun t => hx t + (1 / (L : ℝ)) * resBlockOut blk hx t) ≤
            (1 + K / (L : ℝ)) * resL2Norm hx + B₀ / (L : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hbb (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
          have heq : (1 / (L : ℝ)) * (K * resL2Norm hx + B₀) =
              (K / (L : ℝ)) * resL2Norm hx + B₀ / (L : ℝ) := by ring
          linarith
        have hih := ih hk'
        have hpow_ge1 : (1 : ℝ) ≤ (1 + K / (L : ℝ)) ^ (k + 1) :=
          one_le_pow₀ (by linarith [div_nonneg hK_nn (le_of_lt hL_pos)])
        have hb_boost : B₀ / (L : ℝ) ≤ (1 + K / (L : ℝ)) ^ (k + 1) * (B₀ / (L : ℝ)) := by
          nlinarith [div_nonneg hB₀_nn (le_of_lt hL_pos)]
        have hmul_ih : (1 + K / (L : ℝ)) * resL2Norm hx ≤
            (1 + K / (L : ℝ)) ^ (k + 1) * (resL2Norm (θ.E_in x) + ((k : ℝ) / (L : ℝ)) * B₀) := by
          calc (1 + K / (L : ℝ)) * resL2Norm hx
              ≤ (1 + K / (L : ℝ)) *
                  ((1 + K / (L : ℝ)) ^ k * (resL2Norm (θ.E_in x) + ((k : ℝ) / (L : ℝ)) * B₀)) :=
                mul_le_mul_of_nonneg_left hih h1p_nn
            _ = (1 + K / (L : ℝ)) ^ (k + 1) *
                  (resL2Norm (θ.E_in x) + ((k : ℝ) / (L : ℝ)) * B₀) := by
                rw [pow_succ']; ring
        have hcomb : (1 + K / (L : ℝ)) ^ (k + 1) * (resL2Norm (θ.E_in x) + ((k : ℝ) / (L : ℝ)) * B₀) +
            (1 + K / (L : ℝ)) ^ (k + 1) * (B₀ / (L : ℝ)) =
            (1 + K / (L : ℝ)) ^ (k + 1) *
              (resL2Norm (θ.E_in x) + (((k + 1 : ℕ) : ℝ) / (L : ℝ)) * B₀) := by
          push_cast; ring
        linarith
    have hL_raw := hind L (le_refl L)
    rw [div_self hL_ne, one_mul] at hL_raw
    refine ⟨hL_raw, le_trans hL_raw ?_⟩
    exact mul_le_mul_of_nonneg_right (hgronwall_exp K hK_nn)
      (add_nonneg (resL2Norm_nonneg _) hB₀_nn)
  · -- Part 3: Constructive two-register Fourier feature-slice identity
    funext x i
    unfold resFeatureSlice scaledResNetState
    rw [fourierScaledResNet_stateAt L π x L (le_refl L) ⟨2 * p + i.val, by omega⟩]
    have hnot : ¬ ((⟨2 * p + i.val, by omega⟩ : Fin (4 * p)).val < 2 * p) := by dsimp only; omega
    simp only [hnot, ↓reduceDIte, div_self hL_ne, one_mul]
    congr 1
    ext; dsimp only; omega

/-- **Exact Task-1 Expressivity of Genuine Sequential `1/L`-Scaled `ScaledResNet` for EVERY depth `L ≥ 1`.** -/
theorem scaledResNet_exact_task1 (hL : 1 ≤ L) (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    scaledResNetLogits (fourierScaledResNet L π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  unfold scaledResNetLogits
  rw [sum_fin_four_mul_of_zero_lo]
  · have hfeat := congrFun (scaledResNet_depth_independent_lipschitz (d := 4 * p) (m_blk := 2 * p) hL π).2.2 (a, b)
    have hterm : ∀ i : Fin (2 * p),
        (fourierScaledResNet L π).U c ⟨2 * p + i.val, by omega⟩ *
          scaledResNetState (fourierScaledResNet L π) (a, b) ⟨2 * p + i.val, by omega⟩ =
        (let qr := (pairIdxEquiv p).symm i
         if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
         else Real.sin (fourierAngle π qr.1 c)) * fourierFeatureMap π (a, b) i := by
      intro i
      have hhi : 2 * p ≤ (⟨2 * p + i.val, by omega⟩ : Fin (4 * p)).val := by dsimp only; omega
      have hfi : scaledResNetState (fourierScaledResNet L π) (a, b) ⟨2 * p + i.val, by omega⟩ =
          fourierFeatureMap π (a, b) i := congrFun hfeat i
      rw [hfi]
      unfold fourierScaledResNet
      simp only [hhi, ↓reduceDIte]
      have hidx : (⟨2 * p + i.val - 2 * p, by omega⟩ : Fin (2 * p)) = i := by
        ext; dsimp only; omega
      rw [hidx]
    simp_rw [hterm]
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpair : ∀ k : Fin p,
        (∑ r : Fin 2,
          (let qr := (pairIdxEquiv p).symm (pairIdxEquiv p (k, r))
           if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
           else Real.sin (fourierAngle π qr.1 c)) *
          fourierFeatureMap π (a, b) (pairIdxEquiv p (k, r))) =
        Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
      intro k
      rw [Fin.sum_univ_two]
      simp only [fourierFeatureMap, Equiv.symm_apply_apply,
        Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      rw [Real.cos_sub]
      ring
    simp_rw [hpair]
    exact sum_cos_fourierAngle_sub π a b c
  · intro t ht
    have hnot : ¬ (2 * p ≤ t.val) := by omega
    simp [fourierScaledResNet, hnot]

/-- **Exact Task-2 Expressivity of Genuine Sequential `1/L`-Scaled `ScaledResNet` for EVERY depth `L ≥ 1`.** -/
theorem scaledResNet_exact_task2 (hL : 1 ≤ L)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (scaledResNetLogits (fourierScaledResNet L π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0 := by
  rw [← relabelFoldTarget_eq_relabelFoldedTarget]
  exact compose_exact_logits_with_foldMod π_in π_out
    (scaledResNetLogits (fourierScaledResNet L π_in)) (p : ℝ)
    (scaledResNet_exact_task1 hL π_in) a b y

/-- Multi-resource `CostVector` for genuine sequential `ScaledResNet p L d m_blk` with fixed
(parameter-free) one-hot input encoder `E_in = oneHotPairEmbed`:
* `L` state-consuming bilinear residual blocks (`W_gate, W_up, W_out`): `3 * d * m_blk` params each;
* linear readout `U`: `p * d` params (total `24 * L * p² + 4 * p²`, i.e., `28 * p²` at `L = 1`,
  for `d = 4 * p, m_blk = 2 * p`);
* active forward FLOPs: `L * (6 * d * m_blk + m_blk + 2 * d) + 2 * p * d`;
* sequential latency: `L + 1`. -/
def scaledResNetCost (p L d m_blk : ℕ) : CostVector :=
  CostVector.dense
    (L * (3 * d * m_blk) + p * d : ℕ)
    (L * (6 * d * m_blk + m_blk + 2 * d) + 2 * p * d : ℕ)
    (L * (3 * d * m_blk) + p * d + d + m_blk : ℕ)
    (L + 1 : ℕ) 0

theorem scaledResNet_cost (hL : 1 ≤ L) (π : Equiv.Perm (ZMod p)) :
    (scaledResNetCost p L (4 * p) (2 * p)).params = ((24 * L * p * p + 4 * p * p : ℕ) : ℝ≥0∞) ∧
    (scaledResNetCost p L (4 * p) (2 * p)).activeFlops =
      ((L * (48 * p * p + 10 * p) + 8 * p * p : ℕ) : ℝ≥0∞) ∧
    (scaledResNetCost p L (4 * p) (2 * p)).latency = ((L + 1 : ℕ) : ℝ≥0∞) ∧
    scaledResNetLogits (fourierScaledResNet L π) (π 0, π 0) (π 0) = (p : ℝ) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · unfold scaledResNetCost CostVector.dense; dsimp only; congr 1; ring
  · unfold scaledResNetCost CostVector.dense; dsimp only; congr 1; ring
  · rw [scaledResNet_exact_task1 hL, relabelTarget_zero_left]; simp

/-- **Width Capacity Lower Bound for `ScaledResNet` (`p ≤ d`).** -/
theorem scaledResNet_dim_lower_bound (π : Equiv.Perm (ZMod p))
    (θ : ScaledResNet p L d m_blk) (α : ℝ) (hα : α ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      scaledResNetLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else 0) :
    p ≤ d :=
  linear_readout_width_lower_bound_oneHot π θ.U (scaledResNetState θ) α hα hexact

/-- Simultaneous all-`L`-layer scaled residual feature map `(ℓ, j) ↦ (1 / √L) * fourierFeatureMap π x j`,
so each layer `ℓ`'s readout `W_ℓ` scales as `(1 / √L)` and contributes `(1 / L)` to the output! -/
def scaledResNetLayerFeatures (L : ℕ) (π : Equiv.Perm (ZMod p))
    (x : ZMod p × ZMod p) (lj : Fin L × Fin (2 * p)) : ℝ :=
  (1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x lj.2

/-- Layer-averaging conjugate-symmetric orthogonal projection on `ℝ^{L × 2p}`. -/
def scaledResNetSymProj (L : ℕ) (v : Fin L × Fin (2 * p) → ℝ)
    (lj : Fin L × Fin (2 * p)) : ℝ :=
  (1 / (L : ℝ)) * ∑ ℓ' : Fin L, fourierSymProj (fun j => v (ℓ', j)) lj.2

/-- **Depth-Independent `SpectralProjGram` (`α = 1`, independent of `L`!)** for simultaneous
all-`L`-layer training of `ScaledResNet`. -/
theorem scaledResNetLayerFeatures_isSpectralProjGram (hL : 1 ≤ L) (π : Equiv.Perm (ZMod p)) :
    SpectralProjGram (scaledResNetLayerFeatures L π) (scaledResNetSymProj (p := p) L) 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hsqrt_sq : (Real.sqrt (L : ℝ)) ^ 2 = (L : ℝ) := Real.sq_sqrt (le_of_lt hL_pos)
  have hG := fourierFeatureMap_isSpectralProjGram π
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · -- proj_idem
    intro v
    funext lj
    unfold scaledResNetSymProj
    have hinner : ∀ ℓ' : Fin L,
        fourierSymProj (fun j => (1 / (L : ℝ)) *
          ∑ ℓ'' : Fin L, fourierSymProj (fun j' => v (ℓ'', j')) j) lj.2 =
        (1 / (L : ℝ)) * ∑ ℓ'' : Fin L, fourierSymProj (fun j' => v (ℓ'', j')) lj.2 := by
      intro _
      have hconst : (fun j => (1 / (L : ℝ)) *
          ∑ ℓ'' : Fin L, fourierSymProj (fun j' => v (ℓ'', j')) j) =
          fourierSymProj (fun j => (1 / (L : ℝ)) * ∑ ℓ'' : Fin L, v (ℓ'', j)) := by
        funext j
        unfold fourierSymProj
        dsimp only
        by_cases hr : ((pairIdxEquiv p).symm j).2.val = 0
        · simp only [hr, ↓reduceIte, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ'' _ => by ring
        · simp only [hr, ↓reduceIte, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ'' _ => by ring
      rw [hconst, hG.proj_idem, ← hconst]
    have hsum_eq : (∑ ℓ' : Fin L,
        fourierSymProj (fun j => (1 / (L : ℝ)) *
          ∑ ℓ'' : Fin L, fourierSymProj (fun j' => v (ℓ'', j')) j) lj.2) =
        ∑ _ℓ' : Fin L, (1 / (L : ℝ)) * ∑ ℓ'' : Fin L, fourierSymProj (fun j' => v (ℓ'', j')) lj.2 :=
      Finset.sum_congr rfl fun ℓ' _ => hinner ℓ'
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL_ne]
  · -- proj_linear
    intro a b u v
    funext lj
    unfold scaledResNetSymProj
    have hlin : ∀ ℓ' : Fin L,
        fourierSymProj (fun j => a * u (ℓ', j) + b * v (ℓ', j)) lj.2 =
          a * fourierSymProj (fun j => u (ℓ', j)) lj.2 +
          b * fourierSymProj (fun j => v (ℓ', j)) lj.2 :=
      fun ℓ' => congrFun (hG.proj_linear a b (fun j => u (ℓ', j)) (fun j => v (ℓ', j))) lj.2
    simp_rw [hlin]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · -- gram_eq (eigenvalue α = 1 INDEPENDENT of L!)
    intro v lj
    rw [one_mul]
    unfold scaledResNetLayerFeatures scaledResNetSymProj
    have hinner : ∀ x : ZMod p × ZMod p,
        (∑ lj' : Fin L × Fin (2 * p),
          v lj' * ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x lj'.2)) *
          ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x lj.2) =
        (1 / (L : ℝ)) * ∑ ℓ' : Fin L,
          (∑ j' : Fin (2 * p), v (ℓ', j') * fourierFeatureMap π x j') *
            fourierFeatureMap π x lj.2 := by
      intro x
      rw [Fintype.sum_prod_type]
      have hfactor :
          (∑ ℓ' : Fin L, ∑ j' : Fin (2 * p),
            v (ℓ', j') * ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x j')) =
          (1 / Real.sqrt (L : ℝ)) * ∑ ℓ' : Fin L,
            ∑ j' : Fin (2 * p), v (ℓ', j') * fourierFeatureMap π x j' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => by ring
      rw [hfactor]
      have hinv : (1 / Real.sqrt (L : ℝ)) * (1 / Real.sqrt (L : ℝ)) = 1 / (L : ℝ) := by
        rw [one_div_mul_one_div, ← sq, hsqrt_sq]
      calc ((1 / Real.sqrt (L : ℝ)) *
              ∑ ℓ' : Fin L, ∑ j' : Fin (2 * p), v (ℓ', j') * fourierFeatureMap π x j') *
            ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x lj.2)
          = ((1 / Real.sqrt (L : ℝ)) * (1 / Real.sqrt (L : ℝ))) *
              ((∑ ℓ' : Fin L, ∑ j' : Fin (2 * p), v (ℓ', j') * fourierFeatureMap π x j') *
                fourierFeatureMap π x lj.2) := by ring
        _ = (1 / (L : ℝ)) *
              ∑ ℓ' : Fin L, (∑ j' : Fin (2 * p), v (ℓ', j') * fourierFeatureMap π x j') *
                fourierFeatureMap π x lj.2 := by rw [hinv, Finset.sum_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    have hg := hG.gram_eq (fun j => v (ℓ', j)) lj.2
    rw [one_mul] at hg
    calc (1 / (Fintype.card (ZMod p × ZMod p) : ℝ)) *
          ((1 / (L : ℝ)) * ∑ x : ZMod p × ZMod p,
            (∑ j' : Fin (2 * p), v (ℓ', j') * fourierFeatureMap π x j') *
              fourierFeatureMap π x lj.2)
        = (1 / (L : ℝ)) * ((1 / (Fintype.card (ZMod p × ZMod p) : ℝ)) *
            ∑ x : ZMod p × ZMod p,
              (∑ j' : Fin (2 * p), v (ℓ', j') * fourierFeatureMap π x j') *
                fourierFeatureMap π x lj.2) := by ring
      _ = (1 / (L : ℝ)) * fourierSymProj (fun j => v (ℓ', j)) lj.2 := by rw [hg]
  · -- pred_proj
    intro v x
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    unfold scaledResNetSymProj scaledResNetLayerFeatures
    have hconst : ∀ ℓ : Fin L,
        (∑ j : Fin (2 * p),
          ((1 / (L : ℝ)) * ∑ ℓ' : Fin L, fourierSymProj (fun j' => v (ℓ', j')) j) *
            ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x j)) =
        (1 / (L : ℝ)) * ∑ ℓ' : Fin L, ∑ j : Fin (2 * p),
          v (ℓ', j) * ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x j) := by
      intro _
      have h1 : ∀ j : Fin (2 * p),
          ((1 / (L : ℝ)) * ∑ ℓ' : Fin L, fourierSymProj (fun j' => v (ℓ', j')) j) *
            ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x j) =
          (1 / (L : ℝ)) * ∑ ℓ' : Fin L,
            (1 / Real.sqrt (L : ℝ)) *
              (fourierSymProj (fun j' => v (ℓ', j')) j * fourierFeatureMap π x j) := by
        intro j
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ' _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ' _ => ?_
      rw [hG.pred_proj (fun j' => v (ℓ', j')) x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_const : (∑ ℓ : Fin L, ∑ j : Fin (2 * p),
        ((1 / (L : ℝ)) * ∑ ℓ' : Fin L, fourierSymProj (fun j' => v (ℓ', j')) j) *
          ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x j)) =
        ∑ _ℓ : Fin L, (1 / (L : ℝ)) * ∑ ℓ' : Fin L, ∑ j : Fin (2 * p),
          v (ℓ', j) * ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π x j) :=
      Finset.sum_congr rfl fun ℓ _ => hconst ℓ
    rw [hsum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL_ne]

/-- Exact simultaneous all-`L`-layer Task-1 readout for `ScaledResNet`. -/
def scaledResNetTask1Readout (L : ℕ) (π : Equiv.Perm (ZMod p))
    (c : ZMod p) (lj : Fin L × Fin (2 * p)) : ℝ :=
  (1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π c lj.2

/-- Exact simultaneous all-`L`-layer Task-2 readout for `ScaledResNet`. -/
def scaledResNetTask2Readout (L : ℕ) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (y : ZMod q) (lj : Fin L × Fin (2 * p)) : ℝ :=
  (1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y lj.2

/-- **Simultaneous All-`L`-Layer Depth-Independent GD Convergence for `ScaledResNet` (Task 1 & Task 2):**
training ALL `L` residual layer readouts simultaneously under weight-decayed GD converges at a
**DEPTH-INDEPENDENT step size `0 < η * (1 + wd) < 1`** and exact rate `(1 - η * (1 + wd))^t` to
exact zero 0-1 classification error on ALL `p²` inputs for BOTH Task 1 and Task 2! -/
theorem scaledResNet_all_layers_simultaneous_gd_convergence (hL : 1 ≤ L)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η wd : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1)
    (t : ℕ) (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p,
      spectralPred (scaledResNetLayerFeatures L π_in)
          (spectralGDTrajectory (scaledResNetLayerFeatures L π_in)
            (fun z c' => if c' = relabelTarget π_in z then 1 else 0) η wd (fun _ _ => 0) t) x c -
        (1 / (1 + wd)) * (if c = relabelTarget π_in x then 1 else 0) =
      (1 - η * (1 + wd)) ^ t *
        (-(1 / (1 + wd)) * (if c = relabelTarget π_in x then 1 else 0))) ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π_in x →
      spectralPred (scaledResNetLayerFeatures L π_in)
        (spectralGDTrajectory (scaledResNetLayerFeatures L π_in)
          (fun z c' => if c' = relabelTarget π_in z then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (scaledResNetLayerFeatures L π_in)
        (spectralGDTrajectory (scaledResNetLayerFeatures L π_in)
          (fun z c' => if c' = relabelTarget π_in z then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π_in x)) ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
      spectralPred (scaledResNetLayerFeatures L π_in)
        (spectralGDTrajectory (scaledResNetLayerFeatures L π_in)
          (fun z y' => if y' = relabelFoldedTarget π_in π_out z then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (scaledResNetLayerFeatures L π_in)
        (spectralGDTrajectory (scaledResNetLayerFeatures L π_in)
          (fun z y' => if y' = relabelFoldedTarget π_in π_out z then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget π_in π_out x)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hsqrt_sq : (Real.sqrt (L : ℝ)) ^ 2 = (L : ℝ) := Real.sq_sqrt (le_of_lt hL_pos)
  have hG := scaledResNetLayerFeatures_isSpectralProjGram hL π_in
  have hG1 := fourierFeatureMap_isSpectralProjGram π_in
  have hproj1 : ∀ c : ZMod p,
      scaledResNetSymProj L (scaledResNetTask1Readout L π_in c) =
        scaledResNetTask1Readout L π_in c := by
    intro c
    funext lj
    unfold scaledResNetSymProj scaledResNetTask1Readout
    have hpt : ∀ ℓ' : Fin L,
        fourierSymProj (fun j => (1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π_in c j) lj.2 =
          (1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π_in c lj.2 := by
      intro _
      have h1 := hG1.proj_linear (1 / Real.sqrt (L : ℝ)) 0 (fourierTask1Readout π_in c) (fun _ => 0)
      have harg : (fun j => (1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π_in c j + 0 * (0 : ℝ)) =
          fun j => (1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π_in c j := by funext j; ring
      rw [harg, fourierTask1Readout_proj] at h1
      have hj := congrFun h1 lj.2
      linarith
    have hsum_pt : (∑ ℓ' : Fin L,
        fourierSymProj (fun j => (1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π_in c j) lj.2) =
        ∑ _ℓ' : Fin L, (1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π_in c lj.2 :=
      Finset.sum_congr rfl fun ℓ' _ => hpt ℓ'
    rw [hsum_pt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL_ne]
  have hreal1 : ∀ x c, (if c = relabelTarget π_in x then (1 : ℝ) else 0) =
      spectralPred (scaledResNetLayerFeatures L π_in) (scaledResNetTask1Readout L π_in) x c := by
    intro x c
    rw [fourierTask1Readout_realizes π_in x c]
    unfold spectralPred scaledResNetLayerFeatures scaledResNetTask1Readout
    rw [Fintype.sum_prod_type]
    have hlayer : ∀ ℓ : Fin L,
        (∑ j : Fin (2 * p),
          ((1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π_in c j) *
            ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π_in x j)) =
        (1 / (L : ℝ)) * ∑ j : Fin (2 * p), fourierTask1Readout π_in c j * fourierFeatureMap π_in x j := by
      intro _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hinv : (1 / Real.sqrt (L : ℝ)) * (1 / Real.sqrt (L : ℝ)) = 1 / (L : ℝ) := by
        rw [one_div_mul_one_div, ← sq, hsqrt_sq]
      calc ((1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π_in c j) *
            ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π_in x j)
          = ((1 / Real.sqrt (L : ℝ)) * (1 / Real.sqrt (L : ℝ))) *
              (fourierTask1Readout π_in c j * fourierFeatureMap π_in x j) := by ring
        _ = (1 / (L : ℝ)) * (fourierTask1Readout π_in c j * fourierFeatureMap π_in x j) := by rw [hinv]
    have hsum_l : (∑ ℓ : Fin L, ∑ j : Fin (2 * p),
        ((1 / Real.sqrt (L : ℝ)) * fourierTask1Readout π_in c j) *
          ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π_in x j)) =
        ∑ _ℓ : Fin L, (1 / (L : ℝ)) *
          ∑ j : Fin (2 * p), fourierTask1Readout π_in c j * fourierFeatureMap π_in x j :=
      Finset.sum_congr rfl fun ℓ _ => hlayer ℓ
    rw [hsum_l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL_ne]
  have hproj2 : ∀ y : ZMod q,
      scaledResNetSymProj L (scaledResNetTask2Readout L π_in π_out y) =
        scaledResNetTask2Readout L π_in π_out y := by
    intro y
    funext lj
    unfold scaledResNetSymProj scaledResNetTask2Readout
    have hpt : ∀ ℓ' : Fin L,
        fourierSymProj (fun j => (1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y j) lj.2 =
          (1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y lj.2 := by
      intro _
      have h1 := hG1.proj_linear (1 / Real.sqrt (L : ℝ)) 0
        (fourierTask2Readout π_in π_out y) (fun _ => 0)
      have harg : (fun j => (1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y j + 0 * (0 : ℝ)) =
          fun j => (1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y j := by funext j; ring
      rw [harg, fourierTask2Readout_proj] at h1
      have hj := congrFun h1 lj.2
      linarith
    have hsum_pt : (∑ ℓ' : Fin L,
        fourierSymProj (fun j => (1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y j) lj.2) =
        ∑ _ℓ' : Fin L, (1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y lj.2 :=
      Finset.sum_congr rfl fun ℓ' _ => hpt ℓ'
    rw [hsum_pt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL_ne]
  have hreal2 : ∀ x y, (if y = relabelFoldedTarget π_in π_out x then (1 : ℝ) else 0) =
      spectralPred (scaledResNetLayerFeatures L π_in)
        (scaledResNetTask2Readout L π_in π_out) x y := by
    intro x y
    rw [fourierTask2Readout_realizes π_in π_out x y]
    unfold spectralPred scaledResNetLayerFeatures scaledResNetTask2Readout
    rw [Fintype.sum_prod_type]
    have hlayer : ∀ ℓ : Fin L,
        (∑ j : Fin (2 * p),
          ((1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y j) *
            ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π_in x j)) =
        (1 / (L : ℝ)) * ∑ j : Fin (2 * p),
          fourierTask2Readout π_in π_out y j * fourierFeatureMap π_in x j := by
      intro _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hinv : (1 / Real.sqrt (L : ℝ)) * (1 / Real.sqrt (L : ℝ)) = 1 / (L : ℝ) := by
        rw [one_div_mul_one_div, ← sq, hsqrt_sq]
      calc ((1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y j) *
            ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π_in x j)
          = ((1 / Real.sqrt (L : ℝ)) * (1 / Real.sqrt (L : ℝ))) *
              (fourierTask2Readout π_in π_out y j * fourierFeatureMap π_in x j) := by ring
        _ = (1 / (L : ℝ)) * (fourierTask2Readout π_in π_out y j * fourierFeatureMap π_in x j) := by
              rw [hinv]
    have hsum_l : (∑ ℓ : Fin L, ∑ j : Fin (2 * p),
        ((1 / Real.sqrt (L : ℝ)) * fourierTask2Readout π_in π_out y j) *
          ((1 / Real.sqrt (L : ℝ)) * fourierFeatureMap π_in x j)) =
        ∑ _ℓ : Fin L, (1 / (L : ℝ)) *
          ∑ j : Fin (2 * p), fourierTask2Readout π_in π_out y j * fourierFeatureMap π_in x j :=
      Finset.sum_congr rfl fun ℓ _ => hlayer ℓ
    rw [hsum_l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL_ne]
  have htraj := (spectral_gd_exact_trajectory hG hproj1 hreal1 (η := η) hwd (fun _ _ => 0) t).2.2.2
  have harg2 : 2 * (1 / (1 + wd)) * (1 + wd) / 1 = 2 := by
    have hne : (1 : ℝ) + wd ≠ 0 := by linarith
    field_simp [hne]
  refine ⟨?_, ?_, ?_⟩
  · intro x c
    have h := htraj x c
    have h0 : spectralPred (scaledResNetLayerFeatures L π_in) (fun _ _ => 0) x c = 0 := by
      unfold spectralPred; simp
    rw [h0, zero_sub] at h
    rw [h]
    ring
  · refine spectral_gd_zero_class_error_after_T hG (relabelTarget π_in) hproj1 hreal1
      hwd hr0 hr1 (B₀ := 1 / (1 + wd)) (by positivity) (fun _ _ => 0) ?_ t (by rwa [harg2])
    intro x c
    unfold spectralPred
    simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
    by_cases h : c = relabelTarget π_in x
    · simp only [h, ↓reduceIte, mul_one]; rw [abs_of_nonneg (by positivity)]
    · simp only [h, ↓reduceIte, mul_zero, abs_zero]; positivity
  · refine spectral_gd_zero_class_error_after_T hG (relabelFoldedTarget π_in π_out) hproj2 hreal2
      hwd hr0 hr1 (B₀ := 1 / (1 + wd)) (by positivity) (fun _ _ => 0) ?_ t (by rwa [harg2])
    intro x y
    unfold spectralPred
    simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
    by_cases h : y = relabelFoldedTarget π_in π_out x
    · simp only [h, ↓reduceIte, mul_one]; rw [abs_of_nonneg (by positivity)]
    · simp only [h, ↓reduceIte, mul_zero, abs_zero]; positivity

end ScaledResNetSection

/-! ## Section 5: Architecture 11 — Circular / Group-Equivariant 1D ConvNet (`CircularConvNet`) -/

section CircularConvSection

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Explicit circular convolution over `ZMod p`: `(circConv w x) c = ∑ a, w (c - a) * x a`. -/
def circConv (w x : ZMod p → ℝ) (c : ZMod p) : ℝ :=
  ∑ a : ZMod p, w (c - a) * x a

/-- Complex Discrete Fourier Transform on `ZMod p`:
`dftC f k = ∑ x : ZMod p, (f x : ℂ) * exp (-i * 2π k x / p)`. -/
def dftC (f : ZMod p → ℝ) (k : Fin p) : ℂ :=
  ∑ x : ZMod p, (f x : ℂ) * Complex.exp (-Complex.I * (fourierAngle 1 k x : ℂ))

/-- **Convolution Theorem on `ZMod p` (`circularConv_fourier_diagonalization`):**
the discrete Fourier transform of a circular convolution equals the exact pointwise product of
discrete Fourier transforms! -/
theorem circularConv_fourier_diagonalization (w x : ZMod p → ℝ) (k : Fin p) :
    dftC (circConv w x) k = dftC w k * dftC x k := by
  have hexp_add : ∀ u a : ZMod p,
      Complex.exp (-Complex.I * (fourierAngle 1 k (u + a) : ℂ)) =
        Complex.exp (-Complex.I * (fourierAngle 1 k u : ℂ)) *
          Complex.exp (-Complex.I * (fourierAngle 1 k a : ℂ)) := by
    intro u a
    obtain ⟨m, hm⟩ := fourierAngle_add_mod_two_pi (1 : Equiv.Perm (ZMod p)) k u a
    simp only [Equiv.Perm.one_apply] at hm
    rw [← Complex.exp_add]
    have hdiff : -Complex.I * (fourierAngle 1 k u : ℂ) + -Complex.I * (fourierAngle 1 k a : ℂ) =
        -Complex.I * (fourierAngle 1 k (u + a) : ℂ) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hmC : (fourierAngle 1 k u : ℂ) + (fourierAngle 1 k a : ℂ) =
          (fourierAngle 1 k (u + a) : ℂ) + (m : ℂ) * (2 * Real.pi) := by exact_mod_cast hm
      push_cast
      linear_combination -Complex.I * hmC
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-m), mul_one]
  unfold dftC circConv
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ZMod p,
      (∑ c : ZMod p, (w (c - a) : ℂ) * (x a : ℂ) *
        Complex.exp (-Complex.I * (fourierAngle 1 k c : ℂ))) =
      ((x a : ℂ) * Complex.exp (-Complex.I * (fourierAngle 1 k a : ℂ))) *
        ∑ u : ZMod p, (w u : ℂ) * Complex.exp (-Complex.I * (fourierAngle 1 k u : ℂ)) := by
    intro a
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [hexp_add u a]
    ring
  simp_rw [hinner, ← Finset.sum_mul]
  ring

/-- Circular / group-equivariant 1D ConvNet over `ZMod p` with ONLY `p` learnable filter weights! -/
structure CircularConvNet (p : ℕ) [NeZero p] where
  filter : ZMod p → ℝ

/-- Forward pass of `CircularConvNet p`: cross-convolve the two one-hot token impulses and filter
with the `p`-parameter circular kernel `θ.filter`. -/
def circConvNetLogits (θ : CircularConvNet p) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  circConv θ.filter (circConv (oneHot x.1) (oneHot x.2)) c

theorem circConv_oneHot_pair (a b s : ZMod p) :
    circConv (oneHot a) (oneHot b) s = oneHot (a + b) s := by
  unfold circConv oneHot
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : s = a + b
  · subst h; simp
  · have hne : s - b ≠ a := fun hs => h (eq_add_of_sub_eq hs)
    simp [h, hne]

theorem circConvNetLogits_eq (θ : CircularConvNet p) (a b c : ZMod p) :
    circConvNetLogits θ (a, b) c = θ.filter (c - (a + b)) := by
  unfold circConvNetLogits
  change ∑ s : ZMod p, θ.filter (c - s) * circConv (oneHot a) (oneHot b) s = _
  simp_rw [circConv_oneHot_pair]
  unfold oneHot
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Structural Shift Equivariance of `CircularConvNet`:** for EVERY parameter `θ` and shift `s`,
shifting the input and output by `s` leaves logits identically invariant. -/
theorem circularConvNet_shift_equivariant (θ : CircularConvNet p) (a b c s : ZMod p) :
    circConvNetLogits θ (a + s, b) (c + s) = circConvNetLogits θ (a, b) c := by
  rw [circConvNetLogits_eq, circConvNetLogits_eq]
  congr 1
  ring

/-- Canonical `p`-parameter identity-impulse circular conv filter `oneHot 0`. -/
def canonicalConvNet (p : ℕ) [NeZero p] : CircularConvNet p where
  filter := oneHot 0

/-- **Exact Task-1 Expressivity of `CircularConvNet` (known-group `π = 1` canonical `addMod p`,
`p` parameters total):** computes exact one-hot logits for `addMod p` on ALL `p²` inputs. -/
theorem circularConvNet_exact_task1 (a b c : ZMod p) :
    circConvNetLogits (canonicalConvNet p) (a, b) c =
      if c = addTarget p (a, b) then (1 : ℝ) else 0 := by
  rw [circConvNetLogits_eq]
  unfold canonicalConvNet oneHot addTarget
  dsimp only
  by_cases h : c = a + b
  · subst h; simp
  · have hne : c - (a + b) ≠ 0 := sub_ne_zero.mpr h
    simp [h, hne]

/-- **Exact Task-2 Expressivity of `CircularConvNet` (known-group `π = 1` canonical `foldedTarget p q`,
`p + p * q` parameters total):** composing `canonicalConvNet p` with `foldModHead p q 1 1` computes
exact one-hot logits for `foldedTarget p q` on ALL `p²` inputs. -/
theorem circularConvNet_exact_task2 (a b : ZMod p) (y : ZMod q) :
    foldModHead p q 1 1 (circConvNetLogits (canonicalConvNet p) (a, b)) y =
      if y = foldedTarget p q (a, b) then (1 : ℝ) else 0 := by
  have hrel : ∀ a' b' : ZMod p, addTarget p (a', b') = relabelTarget (1 : Equiv.Perm (ZMod p)) (a', b') :=
    fun _ _ => rfl
  have hfold : foldedTarget p q (a, b) = relabelFoldTarget p q 1 1 (a, b) := by
    rw [relabelFoldTarget_eq_relabelFoldedTarget, congrFun (relabelFoldedTarget_one p q) (a, b)]
  rw [hfold]
  exact compose_exact_logits_with_foldMod (1 : Equiv.Perm (ZMod p)) (1 : Equiv.Perm (ZMod q))
    (circConvNetLogits (canonicalConvNet p)) 1
    (fun a' b' s' => by rw [circularConvNet_exact_task1, hrel]) a b y

omit [NeZero q] in
/-- **Equivariance-vs-Universality Separation Theorem (`circularConvNet_cannot_solve_arbitrary_relabel`):**
for EVERY `p ≥ 4` (in particular every prime `p ≥ 5`), there exists an explicit permutation
`π : Equiv.Perm (ZMod p)` (namely `Equiv.swap 0 1`) such that **NO `θ : CircularConvNet p`** can
achieve exact strict argmax accuracy on `relabelTarget π`: every `CircularConvNet` assigns identical
logits to `(0, 2)` and `(1, 1)` (`0 + 2 = 1 + 1`), whereas
`relabelTarget (Equiv.swap 0 1) (0, 2) = π 3 ≠ π 0 = relabelTarget (Equiv.swap 0 1) (1, 1)`.
Combined with `circularConvNet_param_separation_vs_dense_mlp`, this proves a sharp inductive-bias
separation: `CircularConvNet` achieves `Ω(p)` parameter savings on known-group (`π = 1`) modular
addition while being provably impossible on arbitrary unknown token relabellings `π ∈ S_p`. -/
theorem circularConvNet_cannot_solve_arbitrary_relabel (hp : 4 ≤ p) :
    ∃ π : Equiv.Perm (ZMod p),
      ∀ θ : CircularConvNet p,
        ¬ (∀ a b c : ZMod p, c ≠ relabelTarget π (a, b) →
          circConvNetLogits θ (a, b) c <
            circConvNetLogits θ (a, b) (relabelTarget π (a, b))) := by
  refine ⟨Equiv.swap (0 : ZMod p) 1, ?_⟩
  intro θ hacc
  let π : Equiv.Perm (ZMod p) := Equiv.swap (0 : ZMod p) 1
  have h0_val : (0 : ZMod p).val = 0 := ZMod.val_zero
  have h1_val : (1 : ZMod p).val = 1 := by
    rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have h2_val : (2 : ZMod p).val = 2 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have h3_val : (3 : ZMod p).val = 3 := by
    rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have h20 : (2 : ZMod p) ≠ 0 := fun h => by have := congrArg ZMod.val h; omega
  have h21 : (2 : ZMod p) ≠ 1 := fun h => by have := congrArg ZMod.val h; omega
  have h30 : (3 : ZMod p) ≠ 0 := fun h => by have := congrArg ZMod.val h; omega
  have ht02 : relabelTarget π (0, 2) = π 3 := by
    unfold relabelTarget
    have hs0 : π.symm (0 : ZMod p) = 1 := by simp [π]
    have hs2 : π.symm (2 : ZMod p) = 2 := by
      rw [Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne h20 h21
    rw [hs0, hs2]
    congr 1
    norm_num
  have ht11 : relabelTarget π (1, 1) = π 0 := by
    unfold relabelTarget
    have hs1 : π.symm (1 : ZMod p) = 0 := by simp [π]
    rw [hs1, add_zero]
  have hy_ne : relabelTarget π (0, 2) ≠ relabelTarget π (1, 1) := by
    rw [ht02, ht11]
    exact fun h => h30 (π.injective h)
  have hlog_eq : ∀ c : ZMod p, circConvNetLogits θ (0, 2) c = circConvNetLogits θ (1, 1) c := by
    intro c
    rw [circConvNetLogits_eq, circConvNetLogits_eq]
    congr 1
    ring
  have h1 := hacc 0 2 (relabelTarget π (1, 1)) (Ne.symm hy_ne)
  have h2 := hacc 1 1 (relabelTarget π (0, 2)) hy_ne
  rw [← hlog_eq (relabelTarget π (0, 2)), ← hlog_eq (relabelTarget π (1, 1))] at h2
  linarith

omit [NeZero q] in
/-- **Explicit Transposition Witness (`Equiv.swap 0 1`) for `CircularConvNet` Impossibility (`p ≥ 4`):**
direct non-existential form specializing the counterexample relabelling to `Equiv.swap 0 1`. -/
theorem circularConvNet_cannot_solve_swap01 (hp : 4 ≤ p) (θ : CircularConvNet p) :
    ¬ (∀ a b c : ZMod p, c ≠ relabelTarget (Equiv.swap (0 : ZMod p) 1) (a, b) →
      circConvNetLogits θ (a, b) c <
        circConvNetLogits θ (a, b) (relabelTarget (Equiv.swap (0 : ZMod p) 1) (a, b))) := by
  intro hacc
  let π : Equiv.Perm (ZMod p) := Equiv.swap (0 : ZMod p) 1
  have h0_val : (0 : ZMod p).val = 0 := ZMod.val_zero
  have h1_val : (1 : ZMod p).val = 1 := by
    rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have h2_val : (2 : ZMod p).val = 2 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have h3_val : (3 : ZMod p).val = 3 := by
    rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have h20 : (2 : ZMod p) ≠ 0 := fun h => by have := congrArg ZMod.val h; omega
  have h21 : (2 : ZMod p) ≠ 1 := fun h => by have := congrArg ZMod.val h; omega
  have h30 : (3 : ZMod p) ≠ 0 := fun h => by have := congrArg ZMod.val h; omega
  have ht02 : relabelTarget π (0, 2) = π 3 := by
    unfold relabelTarget
    have hs0 : π.symm (0 : ZMod p) = 1 := by simp [π]
    have hs2 : π.symm (2 : ZMod p) = 2 := by
      rw [Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne h20 h21
    rw [hs0, hs2]
    congr 1
    norm_num
  have ht11 : relabelTarget π (1, 1) = π 0 := by
    unfold relabelTarget
    have hs1 : π.symm (1 : ZMod p) = 0 := by simp [π]
    rw [hs1, add_zero]
  have hy_ne : relabelTarget π (0, 2) ≠ relabelTarget π (1, 1) := by
    rw [ht02, ht11]
    exact fun h => h30 (π.injective h)
  have hlog_eq : ∀ c : ZMod p, circConvNetLogits θ (0, 2) c = circConvNetLogits θ (1, 1) c := by
    intro c
    rw [circConvNetLogits_eq, circConvNetLogits_eq]
    congr 1
    ring
  have h1 := hacc 0 2 (relabelTarget π (1, 1)) (Ne.symm hy_ne)
  have h2 := hacc 1 1 (relabelTarget π (0, 2)) hy_ne
  rw [← hlog_eq (relabelTarget π (0, 2)), ← hlog_eq (relabelTarget π (1, 1))] at h2
  linarith

/-- Multi-resource `CostVector` for `CircularConvNet p` (known-group `π = 1` canonical modular
addition only): `p` learnable circular filter weights, `p * p` direct circular-convolution FLOPs
(evaluating length-`p` `circConv` across all `p` outputs directly without FFT), `2 * p` memory,
and latency `2`. -/
def circConvNetCost (p : ℕ) : CostVector :=
  CostVector.dense (p : ℕ) (p * p : ℕ) (2 * p : ℕ) (2 : ℕ) 0

omit [NeZero q] in
/-- **Exact `Ω(p)` Architectural Parameter-Efficiency Separation (known-group `π = 1`:
`CircularConvNet` vs. Dense MLPs and Unstructured Linear Readouts):**
for every `p ≥ 2` on known-group (`π = 1`) canonical modular addition `addMod p`:
1. `CircularConvNet` uses `p` params vs. `QuadMLP`'s `12 * p²` params (exact `12 * p` factor!),
   with honest `p²` direct circular-convolution FLOPs.
2. Task-2 composed `CircularConvNet + foldModHead` uses ONLY `p + p * q` params.
3. ANY unstructured linear readout `f(a, b)_c = ∑ j : Fin m, U c j * h (a, b) j` computing exact
   scaled one-hot logits (`α ≠ 0`) for `addMod p` forces `p ≤ m`, so its unembedding matrix `U`
   alone has `p * m ≥ p² > p` entries — strictly larger than `CircularConvNet`'s entire parameter
   count!
(For arbitrary unknown `π ∈ S_p` with `p ≥ 4`, see `circularConvNet_cannot_solve_arbitrary_relabel`.) -/
theorem circularConvNet_param_separation_vs_dense_mlp (hp : 2 ≤ p) :
    ((circConvNetCost p).params = ((p : ℕ) : ℝ≥0∞)) ∧
    ((circConvNetCost p).params * ((12 * p : ℕ) : ℝ≥0∞) = (quadMLPCost p (4 * p)).params) ∧
    ((circConvNetCost p).params < (quadMLPCost p (4 * p)).params) ∧
    ((circConvNetCost p + foldModHeadCost p q).params = ((p + p * q : ℕ) : ℝ≥0∞)) ∧
    (∀ (m : ℕ) (U : ZMod p → Fin m → ℝ) (h : ZMod p × ZMod p → Fin m → ℝ) (α : ℝ), α ≠ 0 →
      (∀ a b c : ZMod p,
        (∑ j : Fin m, U c j * h (a, b) j) = if c = addTarget p (a, b) then α else 0) →
      p ≤ m ∧ p < p * m) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold circConvNetCost quadMLPCost CostVector.dense; dsimp only
    rw [← Nat.cast_mul]; congr 1; ring
  · unfold circConvNetCost quadMLPCost CostVector.dense; dsimp only
    exact_mod_cast (show p < 3 * p * (4 * p) by nlinarith)
  · show ((p : ℕ) : ℝ≥0∞) + ((p * q : ℕ) : ℝ≥0∞) = ((p + p * q : ℕ) : ℝ≥0∞)
    rw [← Nat.cast_add]
  · intro m U h α hα hex
    have hpm : p ≤ m :=
      linear_readout_width_lower_bound_oneHot (1 : Equiv.Perm (ZMod p)) U h α hα
        (fun a b c => by rw [congrFun relabelTarget_one (a, b)]; exact hex a b c)
    exact ⟨hpm, by nlinarith⟩

/-- Population `L₂`-regularized squared loss of the `p`-parameter circular conv network `θ`. -/
def circConvFilterLoss (wd : ℝ) (θ : CircularConvNet p) : ℝ :=
  (1 / (2 * (p : ℝ) ^ 2)) *
    (∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (circConvNetLogits θ (a, b) c - oneHot (addTarget p (a, b)) c) ^ 2) +
    (wd / 2) * ∑ d : ZMod p, (θ.filter d) ^ 2

/-- Exact closed-form simplification of `circConvFilterLoss` via shift invariance. -/
theorem circConvFilterLoss_eq (wd : ℝ) (θ : CircularConvNet p) :
    circConvFilterLoss wd θ =
      (1 / 2 : ℝ) * (∑ d : ZMod p, (θ.filter d - oneHot 0 d) ^ 2) +
        (wd / 2) * ∑ d : ZMod p, (θ.filter d) ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold circConvFilterLoss
  congr 1
  have hinner : ∀ a b : ZMod p,
      (∑ c : ZMod p, (circConvNetLogits θ (a, b) c - oneHot (addTarget p (a, b)) c) ^ 2) =
      ∑ d : ZMod p, (θ.filter d - oneHot 0 d) ^ 2 := by
    intro a b
    rw [← Equiv.sum_comp (Equiv.addRight (a + b))]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Equiv.coe_addRight, circConvNetLogits_eq, add_sub_cancel_right, addTarget, oneHot]
    by_cases hd : d = 0
    · subst hd; simp
    · have hne : d + (a + b) ≠ a + b := fun h => hd (add_right_cancel (b := a + b) (by simpa using h))
      simp [hd, hne]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hp_ne]

/-- Exact gradient of `circConvFilterLoss wd` with respect to filter tap `w d`. -/
def circConvFilterGrad (wd : ℝ) (w : ZMod p → ℝ) (d : ZMod p) : ℝ :=
  (1 + wd) * w d - oneHot 0 d

/-- **Calculus verification of `circConvFilterGrad`:** genuine `HasDerivAt` wrt filter tap `θ.filter d₀`. -/
theorem circConvFilterLoss_hasDerivAt (wd : ℝ) (θ : CircularConvNet p) (d₀ : ZMod p) :
    HasDerivAt
      (fun t : ℝ => circConvFilterLoss wd ⟨fun d => if d = d₀ then t else θ.filter d⟩)
      (circConvFilterGrad wd θ.filter d₀)
      (θ.filter d₀) := by
  have hfun : (fun t : ℝ => circConvFilterLoss wd ⟨fun d => if d = d₀ then t else θ.filter d⟩) =
      fun t : ℝ => (1 / 2 : ℝ) * (∑ d : ZMod p, ((if d = d₀ then t else θ.filter d) - oneHot 0 d) ^ 2) +
        (wd / 2) * ∑ d : ZMod p, (if d = d₀ then t else θ.filter d) ^ 2 := by
    funext t; exact circConvFilterLoss_eq wd _
  rw [hfun]
  have hdata : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * ∑ d : ZMod p, ((if d = d₀ then t else θ.filter d) - oneHot 0 d) ^ 2)
      (θ.filter d₀ - oneHot 0 d₀) (θ.filter d₀) := by
    have hterm : ∀ d ∈ (Finset.univ : Finset (ZMod p)),
        HasDerivAt (fun t : ℝ => ((if d = d₀ then t else θ.filter d) - oneHot 0 d) ^ 2)
          (if d = d₀ then 2 * (θ.filter d₀ - oneHot 0 d₀) else 0) (θ.filter d₀) := by
      intro d _
      by_cases hd : d = d₀
      · subst hd; simp only [↓reduceIte]
        simpa [Nat.cast_ofNat, pow_one] using
          ((hasDerivAt_id (θ.filter d)).sub_const (oneHot 0 d)).fun_pow 2
      · simp only [hd, ↓reduceIte]
        exact hasDerivAt_const (θ.filter d₀) ((θ.filter d - oneHot 0 d) ^ 2)
    have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    have hsimp : (1 / 2 : ℝ) * (2 * (θ.filter d₀ - oneHot 0 d₀)) = θ.filter d₀ - oneHot 0 d₀ := by ring
    rwa [hsimp] at hsum
  have hreg : HasDerivAt
      (fun t : ℝ => (wd / 2) * ∑ d : ZMod p, (if d = d₀ then t else θ.filter d) ^ 2)
      (wd * θ.filter d₀) (θ.filter d₀) := by
    have hterm : ∀ d ∈ (Finset.univ : Finset (ZMod p)),
        HasDerivAt (fun t : ℝ => (if d = d₀ then t else θ.filter d) ^ 2)
          (if d = d₀ then 2 * θ.filter d₀ else 0) (θ.filter d₀) := by
      intro d _
      by_cases hd : d = d₀
      · subst hd; simp only [↓reduceIte]
        simpa [Nat.cast_ofNat, pow_one] using (hasDerivAt_id (θ.filter d)).fun_pow 2
      · simp only [hd, ↓reduceIte]
        exact hasDerivAt_const (θ.filter d₀) ((θ.filter d) ^ 2)
    have hsum := (HasDerivAt.fun_sum hterm).const_mul (wd / 2)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    have hsimp : (wd / 2) * (2 * θ.filter d₀) = wd * θ.filter d₀ := by ring
    rwa [hsimp] at hsum
  have hadd := hdata.add hreg
  have heq : (θ.filter d₀ - oneHot 0 d₀) + wd * θ.filter d₀ = circConvFilterGrad wd θ.filter d₀ := by
    unfold circConvFilterGrad; ring
  rwa [heq] at hadd

/-- Multi-step GD trajectory training the `p`-parameter circular filter `w : ZMod p → ℝ`. -/
def circConvFilterGDTrajectory (η wd : ℝ) (w₀ : ZMod p → ℝ) : ℕ → (ZMod p → ℝ)
  | 0 => w₀
  | t + 1 => fun d =>
      circConvFilterGDTrajectory η wd w₀ t d -
        η * circConvFilterGrad wd (circConvFilterGDTrajectory η wd w₀ t) d

/-- **Task-1 Multi-Step GD Convergence for `CircularConvNet` (`p`-parameter filter!):**
training ONLY the `p` circular filter taps from `w₀ = 0` contracts at `p`-independent rate
`(1 - η * (1 + wd))^t` and achieves exact zero 0-1 classification error on ALL `p²` inputs once
`t > Real.log 2 / (η * (1 + wd))`! -/
theorem circularConvNet_gd_convergence_task1 {η wd : ℝ}
    (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1)
    (t : ℕ) (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∀ d : ZMod p,
      circConvFilterGDTrajectory (p := p) η wd (fun _ => 0) t d =
        (1 - (1 - η * (1 + wd)) ^ t) * (1 / (1 + wd)) * oneHot 0 d) ∧
    (∀ a b c : ZMod p, c ≠ addTarget p (a, b) →
      circConvNetLogits ⟨circConvFilterGDTrajectory (p := p) η wd (fun _ => 0) t⟩ (a, b) c <
      circConvNetLogits ⟨circConvFilterGDTrajectory (p := p) η wd (fun _ => 0) t⟩ (a, b)
        (addTarget p (a, b))) := by
  have h1wd_pos : 0 < 1 + wd := by linarith
  have h1wd_ne : 1 + wd ≠ 0 := ne_of_gt h1wd_pos
  have hexact : ∀ k : ℕ, ∀ d : ZMod p,
      circConvFilterGDTrajectory (p := p) η wd (fun _ => 0) k d =
        (1 - (1 - η * (1 + wd)) ^ k) * (1 / (1 + wd)) * oneHot 0 d := by
    intro k
    induction k with
    | zero => intro d; simp [circConvFilterGDTrajectory]
    | succ m ih =>
      intro d
      simp only [circConvFilterGDTrajectory, circConvFilterGrad, ih d, pow_succ]
      field_simp [h1wd_ne]
      ring
  refine ⟨hexact t, ?_⟩
  have h1mr_nn : 0 ≤ 1 - η * (1 + wd) := by linarith
  have hpow_lt : (1 - η * (1 + wd)) ^ t < 1 / 2 := by
    have hexp_le : 1 - η * (1 + wd) ≤ Real.exp (-(η * (1 + wd))) := by
      linarith [Real.add_one_le_exp (-(η * (1 + wd)))]
    have hpow_exp : (1 - η * (1 + wd)) ^ t ≤ Real.exp (-(η * (1 + wd) * (t : ℝ))) := by
      calc (1 - η * (1 + wd)) ^ t
          ≤ (Real.exp (-(η * (1 + wd)))) ^ t := pow_le_pow_left₀ h1mr_nn hexp_le t
        _ = Real.exp ((t : ℝ) * (-(η * (1 + wd)))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-(η * (1 + wd) * (t : ℝ))) := by congr 1; ring
    have hrt : Real.log 2 < η * (1 + wd) * (t : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left ht_cls hr0
      rwa [mul_div_cancel₀ _ (ne_of_gt hr0)] at h1
    have hexp_lt : Real.exp (-(η * (1 + wd) * (t : ℝ))) < 1 / 2 := by
      calc Real.exp (-(η * (1 + wd) * (t : ℝ)))
          < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
        _ = Real.exp (Real.log (1 / 2)) := by congr 1; rw [one_div, Real.log_inv]
        _ = 1 / 2 := Real.exp_log (by norm_num)
    exact lt_of_le_of_lt hpow_exp hexp_lt
  intro a b c hc
  rw [circConvNetLogits_eq, circConvNetLogits_eq]
  dsimp only
  rw [hexact t, hexact t]
  have hsub0 : addTarget p (a, b) - (a + b) = 0 := by unfold addTarget; ring
  have hsub_ne : c - (a + b) ≠ 0 := sub_ne_zero.mpr hc
  rw [hsub0]
  unfold oneHot
  simp only [↓reduceIte, hsub_ne, mul_one, mul_zero]
  have hpos : 0 < 1 - (1 - η * (1 + wd)) ^ t := by linarith
  positivity

/-- Circular cross-convolution feature map `Φ_conv (a, b) s = circConv (oneHot a) (oneHot b) s`. -/
def circConvFeatureMap (x : ZMod p × ZMod p) (s : ZMod p) : ℝ :=
  circConv (oneHot x.1) (oneHot x.2) s

/-- **Exact Orthonormal `SpectralProjGram` for `circConvFeatureMap` (`P = id`, `α = 1 / p`).** -/
theorem circConvFeatureMap_isSpectralProjGram :
    SpectralProjGram (circConvFeatureMap (p := p)) id (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  refine ⟨by positivity, fun _ => rfl, fun _ _ _ _ => rfl, ?_, fun _ _ => rfl⟩
  intro v s
  have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  rw [hcard]
  dsimp only [id]
  have hfeat : ∀ x : ZMod p × ZMod p, ∀ s' : ZMod p,
      circConvFeatureMap x s' = if s' = x.1 + x.2 then (1 : ℝ) else 0 := by
    intro x s'; unfold circConvFeatureMap; rw [circConv_oneHot_pair]; rfl
  simp_rw [hfeat]
  have hinner : ∀ x : ZMod p × ZMod p,
      (∑ s' : ZMod p, v s' * (if s' = x.1 + x.2 then (1 : ℝ) else 0)) = v (x.1 + x.2) := by
    intro x
    have hpt : ∀ s' : ZMod p, v s' * (if s' = x.1 + x.2 then (1 : ℝ) else 0) =
        if s' = x.1 + x.2 then v s' else 0 := fun s' => by split_ifs <;> ring
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : ZMod p,
      (∑ b : ZMod p, v (a + b) * (if s = a + b then (1 : ℝ) else 0)) = v s := by
    intro a
    have hpt : ∀ b : ZMod p, v (a + b) * (if s = a + b then (1 : ℝ) else 0) =
        if b = s - a then v s else 0 := by
      intro b
      by_cases hb : b = s - a
      · subst hb; simp
      · have hne : s ≠ a + b := fun hs => hb (eq_sub_of_add_eq' hs.symm)
        simp [hb, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hp_ne]

/-- **Task-2 Multi-Step Spectral GD Convergence for `CircularConvNet`:**
for any output permutation `π_out : Equiv.Perm (ZMod q)` (specializing at `π_out = 1` to canonical
`foldedModAdd p q`), trains the `p * q` folding readout matrix on the circular-convolution feature
map `circConvFeatureMap` (`α = 1 / p`) to `ε`-accuracy and exact zero 0-1 classification error on
ALL `p²` inputs! -/
theorem circularConvNet_gd_convergence_task2 (π_out : Equiv.Perm (ZMod q))
    {η wd ε : ℝ} (hwd : 0 ≤ wd)
    (hr0 : 0 < η * (1 / (p : ℝ) + wd)) (hr1 : η * (1 / (p : ℝ) + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ s : ZMod p,
        ((0 : ℝ) - ((1 / (p : ℝ)) / (1 / (p : ℝ) + wd)) * foldModMatrix p q 1 π_out y s) ^ 2) / ε) /
        (2 * η * (1 / (p : ℝ) + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 / (p : ℝ) + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ s : ZMod p,
      (spectralGDTrajectory (circConvFeatureMap (p := p))
        (fun x y => if y = relabelFoldedTarget 1 π_out x then 1 else 0) η wd (fun _ _ => 0) t y s -
        ((1 / (p : ℝ)) / (1 / (p : ℝ) + wd)) * foldModMatrix p q 1 π_out y s) ^ 2) ≤ ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget 1 π_out x →
      spectralPred (circConvFeatureMap (p := p))
        (spectralGDTrajectory (circConvFeatureMap (p := p))
          (fun x y => if y = relabelFoldedTarget 1 π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (circConvFeatureMap (p := p))
        (spectralGDTrajectory (circConvFeatureMap (p := p))
          (fun x y => if y = relabelFoldedTarget 1 π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget 1 π_out x)) := by
  have hG := circConvFeatureMap_isSpectralProjGram (p := p)
  have hreal : ∀ x y, (if y = relabelFoldedTarget 1 π_out x then (1 : ℝ) else 0) =
      spectralPred (circConvFeatureMap (p := p)) (foldModMatrix p q 1 π_out) x y := by
    intro x y
    unfold spectralPred circConvFeatureMap
    simp_rw [circConv_oneHot_pair]
    unfold oneHot foldModMatrix relabelFoldedTarget foldedTarget addTarget
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hconv := spectral_gd_convergence_time hG (W_star := foldModMatrix p q 1 π_out)
    (fun _ => rfl) hreal hwd hr0 hr1 hε (fun _ _ => 0) (fun _ => rfl) t ht_eps
  have hα_pos : 0 < (1 / (p : ℝ)) := hG.alpha_pos
  have hden_pos : 0 < 1 / (p : ℝ) + wd := by linarith
  have hcls := spectral_gd_zero_class_error_after_T hG (relabelFoldedTarget 1 π_out)
    (W_star := foldModMatrix p q 1 π_out) (fun _ => rfl) hreal
    hwd hr0 hr1 (B₀ := (1 / (p : ℝ)) / (1 / (p : ℝ) + wd)) (by positivity)
    (fun _ _ => 0) ?_ t ?_
  · exact ⟨hconv.1, hcls⟩
  · intro x y
    unfold spectralPred
    simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
    by_cases h : y = relabelFoldedTarget 1 π_out x
    · simp only [h, ↓reduceIte, mul_one]; rw [abs_of_nonneg (by positivity)]
    · simp only [h, ↓reduceIte, mul_zero, abs_zero]; positivity
  · have harg : 2 * ((1 / (p : ℝ)) / (1 / (p : ℝ) + wd)) *
        (1 / (p : ℝ) + wd) / (1 / (p : ℝ)) = 2 := by
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      field_simp [hp_ne, ne_of_gt hα_pos, ne_of_gt hden_pos]
    rwa [harg]

end CircularConvSection

/-! ## Section 6: Architecture 12 — Message-Passing Graph Neural Network (`CayleyGNN`) -/

section CayleyGNNSection

variable {p q d : ℕ} [NeZero p] [NeZero q]

/-- Message-Passing Graph Neural Network (`CayleyGNN p d`, MPNN / Graph Transformer) on the 2-node
undirected token graph `{0, 1}` with node embeddings `E`, bilinear message projections `W_msg1, W_msg2`,
symmetric message aggregation `agg = msg h_0 h_1 + msg h_1 h_0`, and readout `U`. -/
structure CayleyGNN (p d : ℕ) [NeZero p] where
  E : ZMod p → Fin d → ℝ
  W_msg1 : Fin d → Fin d → ℝ
  W_msg2 : Fin d → Fin d → ℝ
  U : ZMod p → Fin d → ℝ

/-- Directed edge message `msg(h_u, h_v)` between adjacent graph nodes `u → v`. -/
def cayleyMsg (θ : CayleyGNN p d) (h_u h_v : Fin d → ℝ) (t : Fin d) : ℝ :=
  (∑ i : Fin d, θ.W_msg1 t i * h_u i) * (∑ j : Fin d, θ.W_msg2 t j * h_v j)

/-- Symmetric graph-level message aggregation `msg(E a, E b) + msg(E b, E a)`. -/
def cayleyGNNAgg (θ : CayleyGNN p d) (x : ZMod p × ZMod p) (t : Fin d) : ℝ :=
  cayleyMsg θ (θ.E x.1) (θ.E x.2) t + cayleyMsg θ (θ.E x.2) (θ.E x.1) t

/-- Output logits of `CayleyGNN p d`. -/
def cayleyGNNLogits (θ : CayleyGNN p d) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ t : Fin d, θ.U c t * cayleyGNNAgg θ x t

/-- Canonical `Objects.Architecture.RepFactorization` exposing the symmetric MPNN aggregated
graph representation. -/
def cayleyGNNRepFactorization (p d : ℕ) [NeZero p] :
    RepFactorization (CayleyGNN p d) (ZMod p × ZMod p) (Fin d → ℝ) (ZMod p → ℝ)
      cayleyGNNLogits where
  featureMap θ x := cayleyGNNAgg θ x
  head θ h c := ∑ t : Fin d, θ.U c t * h t
  factor_eq _ _ := rfl

/-- **Structural Permutation Symmetry of `CayleyGNN`:**
for EVERY parameter `θ : CayleyGNN p d`, `cayleyGNNLogits θ (a, b) = cayleyGNNLogits θ (b, a)`
identically (built-in commutativity inductive bias!). -/
theorem cayleyGNN_permutation_symmetric (θ : CayleyGNN p d) (a b c : ZMod p) :
    cayleyGNNLogits θ (a, b) c = cayleyGNNLogits θ (b, a) c := by
  unfold cayleyGNNLogits cayleyGNNAgg
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [add_comm]

/-- Explicit `d = 2 * p` Fourier `CayleyGNN` whose symmetric message aggregation computes the exact
discrete Fourier character `(cos(α_k + β_k), sin(α_k + β_k))` via
`(1/2) * [(cos α + sin α)(cos β - sin β) + (cos β + sin β)(cos α - sin α)] = cos(α + β)` and
`cos α * sin β + cos β * sin α = sin(α + β)`! -/
def fourierCayleyGNN (π : Equiv.Perm (ZMod p)) : CayleyGNN p (2 * p) where
  E a t :=
    let qr := (pairIdxEquiv p).symm t
    if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a)
    else Real.sin (fourierAngle π qr.1 a)
  W_msg1 t i :=
    let qt := (pairIdxEquiv p).symm t
    let qi := (pairIdxEquiv p).symm i
    if qi.1 = qt.1 then
      if qt.2.val = 0 then (1 / 2 : ℝ)
      else if qi.2.val = 0 then 1 else 0
    else 0
  W_msg2 t j :=
    let qt := (pairIdxEquiv p).symm t
    let qj := (pairIdxEquiv p).symm j
    if qj.1 = qt.1 then
      if qt.2.val = 0 then (if qj.2.val = 0 then 1 else -1)
      else if qj.2.val = 1 then 1 else 0
    else 0
  U c t :=
    let qr := (pairIdxEquiv p).symm t
    if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
    else Real.sin (fourierAngle π qr.1 c)

/-- **Exact Internal Fourier Representation Theorem for `CayleyGNN` (`d = 2 * p`):**
`cayleyGNNAgg (fourierCayleyGNN π) = fourierFeatureMap π` identically on all `p²` inputs! -/
theorem cayleyGNN_internal_fourier_rep (π : Equiv.Perm (ZMod p)) :
    cayleyGNNAgg (fourierCayleyGNN π) = fourierFeatureMap π := by
  let θ := fourierCayleyGNN π
  funext x t
  rcases x with ⟨a, b⟩
  obtain ⟨⟨k, r⟩, rfl⟩ : ∃ qr, t = pairIdxEquiv p qr :=
    ⟨(pairIdxEquiv p).symm t, ((pairIdxEquiv p).apply_symm_apply t).symm⟩
  have h1 : ∀ u : ZMod p,
      (∑ i : Fin (2 * p), θ.W_msg1 (pairIdxEquiv p (k, r)) i * θ.E u i) =
      if r.val = 0 then
        (1 / 2 : ℝ) * (Real.cos (fourierAngle π k u) + Real.sin (fourierAngle π k u))
      else Real.cos (fourierAngle π k u) := by
    intro u
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpt : ∀ k' : Fin p,
        (∑ r' : Fin 2, θ.W_msg1 (pairIdxEquiv p (k, r)) (pairIdxEquiv p (k', r')) *
          θ.E u (pairIdxEquiv p (k', r'))) =
        if k' = k then
          (if r.val = 0 then
            (1 / 2 : ℝ) * (Real.cos (fourierAngle π k u) + Real.sin (fourierAngle π k u))
          else Real.cos (fourierAngle π k u))
        else 0 := by
      intro k'
      rw [Fin.sum_univ_two]
      by_cases hk : k' = k
      · subst hk
        fin_cases r
        · simp [θ, fourierCayleyGNN]; ring
        · simp [θ, fourierCayleyGNN]
      · simp [θ, fourierCayleyGNN, hk]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∀ u : ZMod p,
      (∑ j : Fin (2 * p), θ.W_msg2 (pairIdxEquiv p (k, r)) j * θ.E u j) =
      if r.val = 0 then
        Real.cos (fourierAngle π k u) - Real.sin (fourierAngle π k u)
      else Real.sin (fourierAngle π k u) := by
    intro u
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpt : ∀ k' : Fin p,
        (∑ r' : Fin 2, θ.W_msg2 (pairIdxEquiv p (k, r)) (pairIdxEquiv p (k', r')) *
          θ.E u (pairIdxEquiv p (k', r'))) =
        if k' = k then
          (if r.val = 0 then
            Real.cos (fourierAngle π k u) - Real.sin (fourierAngle π k u)
          else Real.sin (fourierAngle π k u))
        else 0 := by
      intro k'
      rw [Fin.sum_univ_two]
      by_cases hk : k' = k
      · subst hk
        fin_cases r
        · simp [θ, fourierCayleyGNN]; ring
        · simp [θ, fourierCayleyGNN]
      · simp [θ, fourierCayleyGNN, hk]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold cayleyGNNAgg cayleyMsg fourierFeatureMap
  change (∑ i : Fin (2 * p), θ.W_msg1 (pairIdxEquiv p (k, r)) i * θ.E a i) *
      (∑ j : Fin (2 * p), θ.W_msg2 (pairIdxEquiv p (k, r)) j * θ.E b j) +
    (∑ i : Fin (2 * p), θ.W_msg1 (pairIdxEquiv p (k, r)) i * θ.E b i) *
      (∑ j : Fin (2 * p), θ.W_msg2 (pairIdxEquiv p (k, r)) j * θ.E a j) = _
  rw [h1 a, h2 b, h1 b, h2 a]
  simp only [Equiv.symm_apply_apply]
  fin_cases r
  · simp only [↓reduceIte, Real.cos_add]; ring
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Real.sin_add]; ring

/-- **Exact Task-1 Expressivity of `CayleyGNN` (`d = 2 * p`).** -/
theorem cayleyGNN_exact_task1 (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    cayleyGNNLogits (fourierCayleyGNN π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  unfold cayleyGNNLogits
  rw [cayleyGNN_internal_fourier_rep π, ← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  have hpair : ∀ k : Fin p,
      (∑ r : Fin 2, (fourierCayleyGNN π).U c (pairIdxEquiv p (k, r)) *
        fourierFeatureMap π (a, b) (pairIdxEquiv p (k, r))) =
      Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
    intro k
    rw [Fin.sum_univ_two]
    simp only [fourierCayleyGNN, fourierFeatureMap, Equiv.symm_apply_apply,
      Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    rw [Real.cos_sub]
    ring
  simp_rw [hpair]
  exact sum_cos_fourierAngle_sub π a b c

/-- **Exact Task-2 Expressivity of `CayleyGNN` (`d = 2 * p`, composed with `foldModHead`).** -/
theorem cayleyGNN_exact_task2 (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (cayleyGNNLogits (fourierCayleyGNN π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0 := by
  rw [← relabelFoldTarget_eq_relabelFoldedTarget]
  exact compose_exact_logits_with_foldMod π_in π_out
    (cayleyGNNLogits (fourierCayleyGNN π_in)) (p : ℝ)
    (cayleyGNN_exact_task1 π_in) a b y

/-- Multi-resource `CostVector` for `CayleyGNN p d`:
`E` (`p * d`), `W_msg1, W_msg2` (`2 * d * d`), `U` (`p * d`), latency `2`. -/
def cayleyGNNCost (p d : ℕ) : CostVector :=
  CostVector.dense
    (2 * p * d + 2 * d * d : ℕ)
    (8 * d * d + 3 * d + 2 * p * d : ℕ)
    (2 * p * d + 2 * d * d + 3 * d : ℕ)
    (2 : ℕ) 0

theorem cayleyGNN_cost (π : Equiv.Perm (ZMod p)) :
    (cayleyGNNCost p (2 * p)).params = ((12 * p * p : ℕ) : ℝ≥0∞) ∧
    (cayleyGNNCost p (2 * p)).latency = (2 : ℝ≥0∞) ∧
    cayleyGNNLogits (fourierCayleyGNN π) (π 0, π 0) (π 0) = (p : ℝ) := by
  refine ⟨?_, rfl, ?_⟩
  · unfold cayleyGNNCost CostVector.dense; dsimp only; congr 1; ring
  · rw [cayleyGNN_exact_task1, relabelTarget_zero_left]; simp

/-- **Capacity Lower Bound for `CayleyGNN` (`p ≤ d`).** -/
theorem cayleyGNN_dim_lower_bound (π : Equiv.Perm (ZMod p)) (θ : CayleyGNN p d)
    (α : ℝ) (hα : α ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      cayleyGNNLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else 0) :
    p ≤ d :=
  linear_readout_width_lower_bound_oneHot π θ.U (cayleyGNNAgg θ) α hα hexact

/-- **Task-1 Multi-Step Spectral GD Convergence for `CayleyGNN` (`d = 2 * p`).** -/
theorem cayleyGNN_gd_convergence_task1 (π : Equiv.Perm (ZMod p))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ c : ZMod p, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (cayleyGNNAgg (fourierCayleyGNN π))
        (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
        (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) ≤ ε ∧
    spectralLoss (cayleyGNNAgg (fourierCayleyGNN π))
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (spectralGDTrajectory (cayleyGNNAgg (fourierCayleyGNN π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss (cayleyGNNAgg (fourierCayleyGNN π))
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (fun c j => (1 / (1 + wd)) * fourierTask1Readout π c j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred (cayleyGNNAgg (fourierCayleyGNN π))
        (spectralGDTrajectory (cayleyGNNAgg (fourierCayleyGNN π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (cayleyGNNAgg (fourierCayleyGNN π))
        (spectralGDTrajectory (cayleyGNNAgg (fourierCayleyGNN π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x)) :=
  fourier_backbone_gd_convergence_task1 π (cayleyGNNAgg (fourierCayleyGNN π))
    (cayleyGNN_internal_fourier_rep π) hwd hr0 hr1 hε t ht_eps ht_cls

/-- **Task-2 Multi-Step Spectral GD Convergence for `CayleyGNN` (`d = 2 * p`).** -/
theorem cayleyGNN_gd_convergence_task2
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (cayleyGNNAgg (fourierCayleyGNN π_in))
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t y j -
        (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
    spectralLoss (cayleyGNNAgg (fourierCayleyGNN π_in))
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) wd
        (spectralGDTrajectory (cayleyGNNAgg (fourierCayleyGNN π_in))
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss (cayleyGNNAgg (fourierCayleyGNN π_in))
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) wd
        (fun y j => (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
      spectralPred (cayleyGNNAgg (fourierCayleyGNN π_in))
        (spectralGDTrajectory (cayleyGNNAgg (fourierCayleyGNN π_in))
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (cayleyGNNAgg (fourierCayleyGNN π_in))
        (spectralGDTrajectory (cayleyGNNAgg (fourierCayleyGNN π_in))
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget π_in π_out x)) :=
  fourier_backbone_gd_convergence_task2 π_in π_out (cayleyGNNAgg (fourierCayleyGNN π_in))
    (cayleyGNN_internal_fourier_rep π_in) hwd hr0 hr1 hε t ht_eps ht_cls

end CayleyGNNSection

/-! ## Section 7: Unified 12-Architecture Comparative Trade-Off Theorems -/

section TwelveArchComparison

variable {p q L : ℕ} [NeZero p] [NeZero q]

omit [NeZero p] [NeZero q] in
/-- **12-Architecture `O(p²)` Parameter-Count Hierarchy (`sota_twelve_arch_comparison`):**
establishes the exact, verbatim strict parameter ordering across OpenTheory's `O(p)` and `O(p²)`
modular-arithmetic architectures for every `p ≥ 2` (companion theorem
`sota_twelve_arch_flops_and_moe_crossover` covers `SwiGLUNet`, the `p ≥ 16` `SparseMoE` `O(p³)`
crossover, and the complete active-FLOP ordering):
  `CircularConvNet (π = 1 only, p)`
  `< GLUNet (6 p²)`
  `< SelectiveSSM (6 p² + 2 p)`
  `< QuadMLP (12 p²) = CayleyGNN (12 p²)`
  `< LTISSM (13 p² + 4 p)`
  `< ScaledResNet[L = 1] (28 p²)`
  `< OneLayerAttention (28 p² + 4 p)`
  `< SoftmaxTransformer (32 p² + p + 1)`. -/
theorem sota_twelve_arch_comparison (hp : 2 ≤ p) :
    ((circConvNetCost p).params < (gluNetCost p (2 * p)).params) ∧
    ((gluNetCost p (2 * p)).params < (selectiveSSMCost p (2 * p)).params) ∧
    ((selectiveSSMCost p (2 * p)).params < (quadMLPCost p (4 * p)).params) ∧
    ((quadMLPCost p (4 * p)).params = (cayleyGNNCost p (2 * p)).params) ∧
    ((quadMLPCost p (4 * p)).params < (ltiSSMCost p (2 * p) (3 * p)).params) ∧
    ((ltiSSMCost p (2 * p) (3 * p)).params < (scaledResNetCost p 1 (4 * p) (2 * p)).params) ∧
    ((scaledResNetCost p 1 (4 * p) (2 * p)).params <
      (oneLayerAttnCost p (2 * p) (2 * p) 2 1).params) ∧
    ((oneLayerAttnCost p (2 * p) (2 * p) 2 1).params <
      (softmaxTransformerCost p (2 * p) (2 * p)).params) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold circConvNetCost gluNetCost CostVector.dense; dsimp only
    exact_mod_cast (show p < 3 * p * (2 * p) by nlinarith)
  · unfold gluNetCost selectiveSSMCost CostVector.dense; dsimp only
    exact_mod_cast (show 3 * p * (2 * p) < 3 * p * (2 * p) + 2 * p by omega)
  · unfold selectiveSSMCost quadMLPCost CostVector.dense; dsimp only
    exact_mod_cast (show 3 * p * (2 * p) + 2 * p < 3 * p * (4 * p) by nlinarith)
  · unfold quadMLPCost cayleyGNNCost CostVector.dense; dsimp only; congr 1; ring
  · unfold quadMLPCost ltiSSMCost CostVector.dense; dsimp only
    exact_mod_cast
      (show 3 * p * (4 * p) < 2 * (2 * p) + 2 * p * (2 * p) + 3 * p * (2 * p) + p * (3 * p) by
        nlinarith)
  · unfold ltiSSMCost scaledResNetCost CostVector.dense; dsimp only
    exact_mod_cast
      (show 2 * (2 * p) + 2 * p * (2 * p) + 3 * p * (2 * p) + p * (3 * p) <
          1 * (3 * (4 * p) * (2 * p)) + p * (4 * p) by nlinarith)
  · unfold scaledResNetCost oneLayerAttnCost CostVector.dense; dsimp only
    exact_mod_cast
      (show 1 * (3 * (4 * p) * (2 * p)) + p * (4 * p) <
          2 * p * (2 * p) + 2 * (2 * p) + 2 * p * (2 * 2 * (2 * p) + 2 * 1 * (2 * p)) by nlinarith)
  · unfold oneLayerAttnCost softmaxTransformerCost CostVector.dense; dsimp only
    exact_mod_cast
      (show 2 * p * (2 * p) + 2 * (2 * p) + 2 * p * (2 * 2 * (2 * p) + 2 * 1 * (2 * p)) <
          2 * p * (2 * p) + 4 * (2 * p) * (2 * p) + 3 * (2 * p) * (2 * p) + p + 1 by nlinarith)

omit [NeZero p] [NeZero q] in
/-- **12-Architecture `SwiGLUNet` Bracket, `SparseMoE` `O(p³)` Parameter Crossover, & Active-FLOP
Hierarchy (`sota_twelve_arch_flops_and_moe_crossover`):**
completes `sota_twelve_arch_comparison` for every `p ≥ 2`:
* `QuadMLP (12 p²) < SwiGLUNet (12 p² + 1) < LTISSM (13 p² + 4 p)`,
* for all `p ≥ 16` (in particular every `p ≥ 17`),
  `SoftmaxTransformer (32 p² + p + 1) < SparseMoE (2 p³ + p²)`,
* active FLOPs obey `CircularConvNet (π = 1 only, p²) < SparseMoE (2 p² + p) < GLUNet (4 p (p + 1)) < QuadMLP (8 p (p + 1))`. -/
theorem sota_twelve_arch_flops_and_moe_crossover (hp : 2 ≤ p) :
    ((quadMLPCost p (4 * p)).params < (swiGLUNetCost p (4 * p)).params) ∧
    ((swiGLUNetCost p (4 * p)).params < (ltiSSMCost p (2 * p) (3 * p)).params) ∧
    (16 ≤ p → (softmaxTransformerCost p (2 * p) (2 * p)).params <
      (sparseMoECost p p p 1).params) ∧
    ((circConvNetCost p).activeFlops < (sparseMoECost p p p 1).activeFlops) ∧
    ((sparseMoECost p p p 1).activeFlops < (gluNetCost p (2 * p)).activeFlops) ∧
    ((gluNetCost p (2 * p)).activeFlops < (quadMLPCost p (4 * p)).activeFlops) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold quadMLPCost swiGLUNetCost CostVector.dense; dsimp only
    exact_mod_cast (show 3 * p * (4 * p) < 3 * p * (4 * p) + 1 by omega)
  · unfold swiGLUNetCost ltiSSMCost CostVector.dense; dsimp only
    exact_mod_cast
      (show 3 * p * (4 * p) + 1 < 2 * (2 * p) + 2 * p * (2 * p) + 3 * p * (2 * p) + p * (3 * p) by
        nlinarith)
  · intro hp16
    unfold softmaxTransformerCost sparseMoECost CostVector.dense CostVector.sparseMoE; dsimp only
    exact_mod_cast
      (show 2 * p * (2 * p) + 4 * (2 * p) * (2 * p) + 3 * (2 * p) * (2 * p) + p + 1 <
          p * p + p * (2 * p * p) by nlinarith)
  · unfold circConvNetCost sparseMoECost CostVector.dense CostVector.sparseMoE; dsimp only
    exact_mod_cast (show p * p < p + 2 * 1 * p * p by nlinarith)
  · unfold sparseMoECost gluNetCost CostVector.sparseMoE CostVector.dense; dsimp only
    exact_mod_cast (show p + 2 * 1 * p * p < 2 * (2 * p) * (p + 1) by nlinarith)
  · unfold gluNetCost quadMLPCost CostVector.dense; dsimp only
    exact_mod_cast (show 2 * (2 * p) * (p + 1) < 2 * (4 * p) * (p + 1) by nlinarith)

omit [NeZero p] [NeZero q] in
/-- Depth-1 genuine sequential `ScaledResNet` (`d = 4 * p`, `m_blk = 2 * p`, `28 * p²` params)
sits strictly between `LTISSM` (`13 * p² + 4 * p`) and `OneLayerAttention` (`28 * p² + 4 * p`). -/
theorem scaledResNet_depth1_param_bracket (hp : 2 ≤ p) :
    (ltiSSMCost p (2 * p) (3 * p)).params < (scaledResNetCost p 1 (4 * p) (2 * p)).params ∧
    (scaledResNetCost p 1 (4 * p) (2 * p)).params <
      (oneLayerAttnCost p (2 * p) (2 * p) 2 1).params := by
  have hcmp := sota_twelve_arch_comparison hp
  exact ⟨hcmp.2.2.2.2.2.1, hcmp.2.2.2.2.2.2.1⟩

/-- **Exact Task-1 Expressivity Summary across ALL 6 New SOTA Architectures (`1 ≤ L`).** -/
theorem sota_six_new_archs_exact_task1 (hL : 1 ≤ L) (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    (smtLogits (fourierSoftmaxTransformer π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
    (gluLogits (fourierGLUNet π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
    (swiGLULogits (fourierSwiGLUNet π 1) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
    (sparseMoELogits (tokenRoutedMoE π) (a, b) c =
      if c = relabelTarget π (a, b) then (1 : ℝ) else 0) ∧
    (scaledResNetLogits (fourierScaledResNet L π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
    (circConvNetLogits (canonicalConvNet p) (a, b) c =
      if c = addTarget p (a, b) then (1 : ℝ) else 0) ∧
    (cayleyGNNLogits (fourierCayleyGNN π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) :=
  ⟨softmaxTransformer_exact_task1 π a b c,
   gluNet_exact_task1 π a b c,
   (swiGLUNet_exact_argmax_task1 π (by norm_num) a b).1 c,
   sparseMoE_exact_task1 π a b c,
   scaledResNet_exact_task1 hL π a b c,
   circularConvNet_exact_task1 a b c,
   cayleyGNN_exact_task1 π a b c⟩

/-- **Exact Task-2 Expressivity Summary across ALL 6 New SOTA Architectures (`1 ≤ L`).** -/
theorem sota_six_new_archs_exact_task2 (hL : 1 ≤ L)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) (y : ZMod q) :
    (foldModHead p q π_in π_out (smtLogits (fourierSoftmaxTransformer π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
    (foldModHead p q π_in π_out (gluLogits (fourierGLUNet π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
    (foldModHead p q π_in π_out (swiGLULogits (fourierSwiGLUNet π_in 1) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
    (foldModHead p q π_in π_out (sparseMoELogits (tokenRoutedMoE π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (1 : ℝ) else 0) ∧
    (foldModHead p q π_in π_out (scaledResNetLogits (fourierScaledResNet L π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
    (foldModHead p q 1 1 (circConvNetLogits (canonicalConvNet p) (a, b)) y =
      if y = foldedTarget p q (a, b) then (1 : ℝ) else 0) ∧
    (foldModHead p q π_in π_out (cayleyGNNLogits (fourierCayleyGNN π_in) (a, b)) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) :=
  ⟨softmaxTransformer_exact_task2 π_in π_out a b y,
   gluNet_exact_task2 π_in π_out a b y,
   (swiGLUNet_exact_argmax_task2 π_in π_out (by norm_num) a b).1 y,
   sparseMoE_exact_task2 π_in π_out a b y,
   scaledResNet_exact_task2 hL π_in π_out a b y,
   circularConvNet_exact_task2 a b y,
   cayleyGNN_exact_task2 π_in π_out a b y⟩

end TwelveArchComparison

/-! ## Section 8: Layer-2 `Objects.Architecture` SOTA Atom & `Zoo2` Realization Bridges -/

section SOTAArchAtomBridges

open Spec TorchLean TorchLean.Tensor

variable {p m d : ℕ} [NeZero p]

/-- Exact real-valued identity: TorchLean's `Activation.Math.swishSpec` equals `smoothSiLU`
identically on all of `ℝ`. -/
theorem torchSwish_eq_smoothSiLU :
    ∀ z : ℝ, Activation.Math.swishSpec z = smoothSiLU z := by
  intro z
  unfold Activation.Math.swishSpec Activation.Math.sigmoidSpec smoothSiLU
  change z * (if z > 0 then 1 / (1 + Real.exp (-z)) else Real.exp z / (1 + Real.exp z)) =
    z / (1 + Real.exp (-z))
  by_cases hz : z > 0
  · simp only [hz, ↓reduceIte]
    ring
  · simp only [hz, ↓reduceIte]
    have h1 : 0 < 1 + Real.exp z := by positivity
    have h2 : 0 < 1 + Real.exp (-z) := by positivity
    have hexp : Real.exp z * Real.exp (-z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [ne_of_gt h1, ne_of_gt h2]
    linear_combination z * hexp

/-- Gate linear layer `W₁` of `SwiGLUNet p m` packed as a TorchLean `LinearSpec ℝ (2 * p) m`
reading the second one-hot slot `b` scaled by `θ.β`. -/
def SwiGLUNet.gateLinearSpec (θ : SwiGLUNet p m) : LinearSpec ℝ (2 * p) m where
  weights := Torch.matrix (Matrix.of fun j (k : Fin (2 * p)) =>
    if k.val < p then 0 else θ.β * θ.W_up j ((k.val - p : ℕ) : ZMod p))
  bias := Torch.vector (fun _ : Fin m => (0 : ℝ))

/-- Value linear layer `V` of `SwiGLUNet p m` packed as a TorchLean `LinearSpec ℝ (2 * p) m`
reading the first one-hot slot `a`. -/
def SwiGLUNet.valLinearSpec (θ : SwiGLUNet p m) : LinearSpec ℝ (2 * p) m where
  weights := Torch.matrix (Matrix.of fun j (k : Fin (2 * p)) =>
    if k.val < p then θ.W_gate j (k.val : ZMod p) else 0)
  bias := Torch.vector (fun _ : Fin m => (0 : ℝ))

/-- Output linear layer `W₂` of `SwiGLUNet p m` packed as a TorchLean `LinearSpec ℝ m p`. -/
def SwiGLUNet.outLinearSpec (θ : SwiGLUNet p m) : LinearSpec ℝ m p where
  weights := Torch.matrix (Matrix.of fun (c : Fin p) j => θ.U (c.val : ZMod p) j)
  bias := Torch.vector (fun _ : Fin p => (0 : ℝ))

/-- Canonical `TensorPack` realizing `SwiGLUNet p m` inside `Objects.Architecture.Zoo.swiglu`. -/
def SwiGLUNet.toZooPack (θ : SwiGLUNet p m) : TensorPack ℝ (Zoo.gatedMlpParams (2 * p) m p) :=
  .cons θ.gateLinearSpec.weights
    (.cons θ.gateLinearSpec.bias
      (.cons θ.valLinearSpec.weights
        (.cons θ.valLinearSpec.bias
          (.cons θ.outLinearSpec.weights
            (.cons θ.outLinearSpec.bias .nil)))))

omit [NeZero p] in
private theorem sum_fin_two_mul_split (f : Fin (2 * p) → ℝ) :
    (∑ k : Fin (2 * p), f k) =
      (∑ i : Fin p, f ⟨i.val, by omega⟩) + (∑ i : Fin p, f ⟨p + i.val, by omega⟩) := by
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p + i.val, by omega⟩)
      invFun := fun k =>
        if hk : k.val < p then Sum.inl ⟨k.val, hk⟩
        else Sum.inr ⟨k.val - p, by omega⟩
      left_inv := by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · simp [hi]
        · have hnot : ¬ (p + i < p) := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      right_inv := by
        rintro ⟨k, hk⟩
        by_cases hlt : k < p
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte, Sum.elim_inr]
          ext; dsimp only; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]

private theorem sum_fin_oneHot_select (w : ZMod p → ℝ) (a : ZMod p) :
    (∑ i : Fin p, w (i.val : ZMod p) * RelabelledModAddNeural.oneHot a (i.val : ZMod p)) = w a := by
  have hpt : ∀ i : Fin p,
      w (i.val : ZMod p) * RelabelledModAddNeural.oneHot a (i.val : ZMod p) =
        if i = ⟨a.val, ZMod.val_lt a⟩ then w a else 0 := by
    intro i
    unfold RelabelledModAddNeural.oneHot
    by_cases h : (i.val : ZMod p) = a
    · have hi : i = ⟨a.val, ZMod.val_lt a⟩ := by
        ext; dsimp only; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
      simp [hi]
    · have hi : i ≠ ⟨a.val, ZMod.val_lt a⟩ := by
        intro heq; apply h
        have hv : i.val = a.val := congrArg Fin.val heq
        rw [hv, ZMod.natCast_zmod_val]
      simp [h, hi]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Canonical `Objects.Architecture.Zoo.swiglu` Realization (`Atom.act .silu` + `Atom.mul`):**
every `SwiGLUNet p m` computes identically to `Zoo.swiglu (2 * p) m p` evaluated on `θ.toZooPack`
and `oneHotZooInputTensor (a, b)`. -/
theorem swiGLUNet_eq_zooSwiglu (θ : SwiGLUNet p m) (a b c : ZMod p) :
    Tensor.getScalar
        ((Zoo.swiglu (2 * p) m p).apply θ.toZooPack (oneHotZooInputTensor (a, b)))
        ⟨c.val, ZMod.val_lt c⟩ =
      swiGLULogits θ (a, b) c := by
  rw [SwiGLUNet.toZooPack, Zoo.swiglu_eval_eq, Torch.affine_coordinate]
  simp only [SwiGLUNet.outLinearSpec, Torch.get2_matrix, Torch.getScalar_vector,
    Matrix.of_apply, add_zero, ZMod.natCast_zmod_val]
  unfold swiGLULogits swiGLUHidden
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [mulSpec, getScalar_map2Spec]
  have hswish :
      Tensor.getScalar
          (Activation.swishSpec (linearSpec θ.gateLinearSpec (oneHotZooInputTensor (a, b)))) j =
        smoothSiLU (θ.β * θ.W_up j b) := by
    simp only [Activation.swishSpec, getScalar_map, torchSwish_eq_smoothSiLU]
    congr 1
    rw [Torch.affine_coordinate]
    simp only [SwiGLUNet.gateLinearSpec, oneHotZooInputTensor, Torch.get2_matrix,
      Torch.getScalar_vector, Matrix.of_apply, add_zero]
    rw [sum_fin_two_mul_split]
    have h1 : (∑ i : Fin p,
        (if i.val < p then (0 : ℝ) else θ.β * θ.W_up j ((i.val - p : ℕ) : ZMod p)) *
          (if i.val < p then oneHot a (i.val : ZMod p) else oneHot b ((i.val - p : ℕ) : ZMod p))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [i.isLt]
    have h2 : (∑ i : Fin p,
        (if p + i.val < p then (0 : ℝ) else θ.β * θ.W_up j ((p + i.val - p : ℕ) : ZMod p)) *
          (if p + i.val < p then oneHot a ((p + i.val : ℕ) : ZMod p)
           else oneHot b ((p + i.val - p : ℕ) : ZMod p))) = θ.β * θ.W_up j b := by
      have hpt : ∀ i : Fin p,
          (if p + i.val < p then (0 : ℝ) else θ.β * θ.W_up j ((p + i.val - p : ℕ) : ZMod p)) *
            (if p + i.val < p then oneHot a ((p + i.val : ℕ) : ZMod p)
             else oneHot b ((p + i.val - p : ℕ) : ZMod p)) =
          (θ.β * θ.W_up j (i.val : ZMod p)) * oneHot b (i.val : ZMod p) := by
        intro i
        have hnot : ¬ (p + i.val < p) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      simp_rw [hpt]
      exact sum_fin_oneHot_select (fun s => θ.β * θ.W_up j s) b
    rw [h1, h2, zero_add]
  have hval :
      Tensor.getScalar (linearSpec θ.valLinearSpec (oneHotZooInputTensor (a, b))) j =
        θ.W_gate j a := by
    rw [Torch.affine_coordinate]
    simp only [SwiGLUNet.valLinearSpec, oneHotZooInputTensor, Torch.get2_matrix,
      Torch.getScalar_vector, Matrix.of_apply, add_zero]
    rw [sum_fin_two_mul_split]
    have h1 : (∑ i : Fin p,
        (if i.val < p then θ.W_gate j (i.val : ZMod p) else (0 : ℝ)) *
          (if i.val < p then oneHot a (i.val : ZMod p) else oneHot b ((i.val - p : ℕ) : ZMod p))) =
        θ.W_gate j a := by
      have hpt : ∀ i : Fin p,
          (if i.val < p then θ.W_gate j (i.val : ZMod p) else (0 : ℝ)) *
            (if i.val < p then oneHot a (i.val : ZMod p) else oneHot b ((i.val - p : ℕ) : ZMod p)) =
          θ.W_gate j (i.val : ZMod p) * oneHot a (i.val : ZMod p) := by
        intro i; simp [i.isLt]
      simp_rw [hpt]
      exact sum_fin_oneHot_select (θ.W_gate j) a
    have h2 : (∑ i : Fin p,
        (if p + i.val < p then θ.W_gate j ((p + i.val : ℕ) : ZMod p) else (0 : ℝ)) *
          (if p + i.val < p then oneHot a ((p + i.val : ℕ) : ZMod p)
           else oneHot b ((p + i.val - p : ℕ) : ZMod p))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (p + i.val < p) := by omega
      simp [hnot]
    rw [h1, h2, add_zero]
  rw [hswish, hval, mul_comm]

/-- **Canonical `Objects.Architecture.Ops.rope` Atom Realization at `pos = 0` (`startPos = 0`):**
the closed RoPE atom `Ops.rope 2 d 0` acts as the exact identity on row `0`, matching `smtQuery`
at query position `0`. -/
theorem rope_atom_pos0_id {d : ℕ} (x : Tensor ℝ [2, d]) (j : Fin d) :
    get2 ((Ops.rope 2 d 0).apply .nil x) 0 j = get2 x 0 j := by
  change get2 (Spec.ropeApplySpec x 0) 0 j = get2 x 0 j
  unfold Spec.ropeApplySpec
  rw [get2_eq_getScalar_get, get_dim]
  simp only [Nat.zero_add, Fin.val_zero, addSpec, mulSpec, getScalar_map2Spec]
  have hcos : Tensor.getScalar (Spec.ropeCosVectorSpec (α := ℝ) 0 d) j = 1 := by
    unfold Spec.ropeCosVectorSpec
    rw [getScalar_dim_entry]
    split_ifs
    · exact item_scalar (1 : ℝ)
    · dsimp only
      rw [item_scalar]
      unfold Spec.posencAngleSpec
      simp only [Nat.cast_zero, zero_div]
      exact Real.cos_zero
  have hsin : Tensor.getScalar (Spec.ropeSinVectorSpec (α := ℝ) 0 d) j = 0 := by
    unfold Spec.ropeSinVectorSpec
    rw [getScalar_dim_entry]
    split_ifs
    · exact item_scalar (0 : ℝ)
    · dsimp only
      rw [item_scalar]
      unfold Spec.posencAngleSpec
      simp only [Nat.cast_zero, zero_div]
      exact Real.sin_zero
  rw [hcos, hsin, mul_one, mul_zero, add_zero]
  exact (get2_eq_getScalar_get x 0 j).symm

private theorem foldl_finRange_add_eq_sum {n : ℕ} (f : Fin n → ℝ) (init : ℝ) :
    (List.finRange n).foldl (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i := by
  induction n generalizing init with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil,
      ih (fun i : Fin k => f i.castSucc) init, Fin.sum_univ_castSucc]
    ring

/-- Reversed filter kernel `[1, 1, p]` realizing `CircularConvNet p` inside
`Objects.Architecture.Ops.circularConv1d 1 1 p p`. -/
def CircularConvNet.toConvKernel (θ : CircularConvNet p) : Tensor ℝ [1, 1, p] :=
  Tensor.dim fun _ : Fin 1 =>
    Tensor.dim fun _ : Fin 1 =>
      Tensor.dim fun k : Fin p => Tensor.scalar (θ.filter (-(k.val : ZMod p)))

/-- Zero bias `[1]` for `Ops.circularConv1d 1 1 p p`. -/
def circConvZeroBias : Tensor ℝ [1] :=
  Tensor.full [1] 0

/-- Single-channel `[1, p]` cross-convolved one-hot pair input tensor for `Ops.circularConv1d`. -/
def circConvInputTensor (x : ZMod p × ZMod p) : Tensor ℝ [1, p] :=
  Tensor.dim fun _ : Fin 1 =>
    Tensor.dim fun s : Fin p =>
      Tensor.scalar (circConv (oneHot x.1) (oneHot x.2) (s.val : ZMod p))

/-- **Canonical `Objects.Architecture.Ops.circularConv1d` Atom Realization:**
every `CircularConvNet p` computes identically to the closed cyclic 1D convolution atom
`Ops.circularConv1d 1 1 p p` evaluated on `θ.toConvKernel`, zero bias, and `circConvInputTensor`. -/
theorem circConvNet_eq_circularConv1dAtom (θ : CircularConvNet p) (a b c : ZMod p) :
    get2
        ((Ops.circularConv1d 1 1 p p (Nat.pos_of_ne_zero (NeZero.ne p))).apply
          (.cons θ.toConvKernel (.cons circConvZeroBias .nil))
          (circConvInputTensor (a, b)))
        0 ⟨c.val, ZMod.val_lt c⟩ =
      circConvNetLogits θ (a, b) c := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  change get2
    (circularConv1dTensor hp_pos θ.toConvKernel circConvZeroBias (circConvInputTensor (a, b)))
    0 ⟨c.val, ZMod.val_lt c⟩ = _
  unfold circularConv1dTensor
  rw [get2_dim]
  have hfr1 : List.finRange 1 = [0] := rfl
  rw [hfr1, List.foldl_cons, List.foldl_nil]
  have hbias0 : Tensor.getScalar circConvZeroBias 0 = 0 := by
    unfold circConvZeroBias; rw [getScalar_full]
  rw [hbias0, foldl_finRange_add_eq_sum, zero_add]
  have hterm : ∀ k : Fin p,
      Tensor.getScalar (get (get θ.toConvKernel 0) 0) k *
        get2 (circConvInputTensor (a, b)) 0 ⟨(c.val + k.val) % p, Nat.mod_lt _ hp_pos⟩ =
      θ.filter (-(k.val : ZMod p)) *
        circConv (oneHot a) (oneHot b) (c + (k.val : ZMod p)) := by
    intro k
    have hw : Tensor.getScalar (get (get θ.toConvKernel 0) 0) k = θ.filter (-(k.val : ZMod p)) := by
      unfold CircularConvNet.toConvKernel
      rw [get_dim, get_dim, getScalar_dim]
    have hx : get2 (circConvInputTensor (a, b)) 0 ⟨(c.val + k.val) % p, Nat.mod_lt _ hp_pos⟩ =
        circConv (oneHot a) (oneHot b) (c + (k.val : ZMod p)) := by
      unfold circConvInputTensor
      rw [get2_dim]
      congr 1
      have hmod : (((c.val + k.val) % p : ℕ) : ZMod p) = ((c.val + k.val : ℕ) : ZMod p) := by
        exact ZMod.natCast_mod (c.val + k.val) p
      rw [hmod, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hw, hx]
  simp_rw [hterm]
  rw [← Equiv.sum_comp (zmodEquivFin p)]
  unfold circConvNetLogits circConv
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun s => s - c
      invFun := fun t => c + t
      left_inv := fun s => by ring
      right_inv := fun t => by ring }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hzval : ((zmodEquivFin p (e s)).val : ZMod p) = s - c := by
    change (((s - c).val : ℕ) : ZMod p) = s - c
    exact ZMod.natCast_zmod_val (s - c)
  rw [hzval]
  have h1 : -(s - c) = c - s := by ring
  have h2 : c + (s - c) = s := by ring
  rw [h1, h2]

/-- Router matrix `[p, 2 * p]` packing `(tokenRoutedMoE π).routerW` on the first `p` one-hot slots
for `Objects.Architecture.Ops.topKMoE p 1 (2 * p) p p`. -/
def tokenRoutedMoERouterTensor (π : Equiv.Perm (ZMod p)) : Tensor ℝ [p, 2 * p] :=
  Torch.matrix (Matrix.of fun (e : Fin p) (k : Fin (2 * p)) =>
    if k.val < p then (tokenRoutedMoE π).routerW e (k.val : ZMod p) else 0)

/-- Expert first-layer tensor `[p, p, 2 * p]` packing `(tokenRoutedMoE π).W_exp` on the second `p`
one-hot slots for `Objects.Architecture.Ops.topKMoE p 1 (2 * p) p p`. -/
def tokenRoutedMoEW1Tensor (π : Equiv.Perm (ZMod p)) : Tensor ℝ [p, p, 2 * p] :=
  Tensor.dim fun e : Fin p =>
    Torch.matrix (Matrix.of fun (j : Fin p) (k : Fin (2 * p)) =>
      if k.val < p then 0 else (tokenRoutedMoE π).W_exp e j ((k.val - p : ℕ) : ZMod p))

/-- Expert readout tensor `[p, p, p]` packing `(tokenRoutedMoE π).U_exp` for
`Objects.Architecture.Ops.topKMoE p 1 (2 * p) p p`. -/
def tokenRoutedMoEW2Tensor (π : Equiv.Perm (ZMod p)) : Tensor ℝ [p, p, p] :=
  Tensor.dim fun e : Fin p =>
    Torch.matrix (Matrix.of fun (c : Fin p) (j : Fin p) =>
      (tokenRoutedMoE π).U_exp e (c.val : ZMod p) j)

private theorem foldl_hardMaskedMax_singleton {n : ℕ} (scores : Tensor ℝ [n])
    (mask : Tensor Bool [n]) (e₀ : Fin n)
    (hmask : ∀ e : Fin n, Tensor.getScalar mask e = decide (e = e₀)) :
    Spec.hardMaskedMax? scores mask = some (Tensor.getScalar scores e₀) := by
  unfold Spec.hardMaskedMax?
  have hgen : ∀ (l : List (Fin n)) (best : Option ℝ),
      l.Nodup →
      (∀ x ∈ l, x = e₀ → best = none) →
      (l.foldl (fun b i =>
        have score := Tensor.getScalar scores i
        have allowed := Tensor.getScalar mask i
        if allowed then
          match b with
          | none => some score
          | some current => some (if score > current then score else current)
        else b) best) =
        if e₀ ∈ l then some (Tensor.getScalar scores e₀) else best := by
    intro l
    induction l with
    | nil => intro best _ _; simp
    | cons x xs ih =>
      intro best hnd hnone
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, hmask x]
      by_cases hx : x = e₀
      · subst hx
        have hnot : x ∉ xs := hnd.1
        have hbn : best = none := hnone x (by simp) rfl
        subst hbn
        simp only [decide_true, ↓reduceIte, List.mem_cons, true_or]
        rw [ih (some (Tensor.getScalar scores x)) hnd.2 (fun y hy hyx => absurd (hyx ▸ hy) hnot)]
        simp [hnot]
      · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          Ne.symm hx, false_or]
        exact ih best hnd.2 (fun y hy hy0 => hnone y (List.mem_cons_of_mem x hy) hy0)
  have hres := hgen (List.finRange n) none (List.nodup_finRange n) (fun _ _ _ => rfl)
  simp only [List.mem_finRange, ↓reduceIte] at hres
  dsimp only
  convert hres
  rename_i b i _
  cases b with
  | none => rfl
  | some c => congr 1

private theorem sumSpec_vec_eq_sum {n : ℕ} (t : Tensor ℝ [n]) :
    sumSpec t = ∑ i : Fin n, Tensor.getScalar t i := by
  have htdim : t = Tensor.dim (fun i : Fin n => Tensor.scalar (Tensor.getScalar t i)) := by
    apply Tensor.Internal.Rep.ext
    rintro ⟨i, ⟨⟩⟩
    rw [← Tensor.getScalar_eq_apply, ← Tensor.getScalar_eq_apply, getScalar_dim]
  conv_lhs => rw [htdim]
  unfold sumSpec
  rw [foldlSpec_dim, foldlSpec.go_zero_eq_fin_foldl]
  have hstep : ∀ (a : ℝ) (i : Fin n),
      foldlSpec (· + ·) a (Tensor.scalar (Tensor.getScalar t i)) = a + Tensor.getScalar t i := by
    intro a i; exact foldlSpec_scalar _ a _
  simp_rw [hstep]
  have hfin_eq : ∀ (k : ℕ) (hk : k ≤ n) (init : ℝ),
      Fin.foldl k (fun acc (i : Fin k) => acc + Tensor.getScalar t ⟨i.val, by omega⟩) init =
        init + ∑ i : Fin k, Tensor.getScalar t ⟨i.val, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _ init; simp
    | succ m ih =>
      intro hk init
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      dsimp only [Fin.castSucc, Fin.last]
      simp only [Fin.val_castAdd]
      rw [ih (Nat.le_of_succ_le hk)]
      ring
  have h0 := hfin_eq n (le_refl n) 0
  rw [zero_add] at h0
  exact h0

private theorem foldl_topKMoE_singleton {E dOut : ℕ} (e₀ : Fin E)
    (mask : Tensor Bool [E]) (hmask : ∀ e : Fin E, Tensor.getScalar mask e = decide (e = e₀))
    (f : Fin E → Tensor ℝ [dOut]) :
    (List.finRange E).foldl
      (fun acc e => if Tensor.getScalar mask e then addSpec acc (f e) else acc)
      (Tensor.full [dOut] 0) =
      addSpec (Tensor.full [dOut] 0) (f e₀) := by
  have hgen : ∀ (l : List (Fin E)) (acc : Tensor ℝ [dOut]),
      l.Nodup →
      l.foldl (fun a e => if Tensor.getScalar mask e then addSpec a (f e) else a) acc =
        if e₀ ∈ l then addSpec acc (f e₀) else acc := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, hmask x]
      by_cases hx : x = e₀
      · subst hx
        simp only [decide_true, ↓reduceIte, List.mem_cons, true_or]
        rw [ih (addSpec acc (f x)) hnd.2]
        simp [hnd.1]
      · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          Ne.symm hx, false_or]
        exact ih acc hnd.2
  have hres := hgen (List.finRange E) (Tensor.full [dOut] 0) (List.nodup_finRange E)
  simpa [List.mem_finRange] using hres

/-- **Canonical `Objects.Architecture.Ops.topKMoE` Atom Realization:**
`tokenRoutedMoE π` computes identically to the closed sparse top-`1` MoE atom
`Ops.topKMoE p 1 (2 * p) p p` on `oneHotZooInputTensor (a, b)`! -/
theorem tokenRoutedMoE_eq_topKMoEAtom (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    Tensor.getScalar
        ((Ops.topKMoE p 1 (2 * p) p p).apply
          (.cons (tokenRoutedMoERouterTensor π)
            (.cons (tokenRoutedMoEW1Tensor π) (.cons (tokenRoutedMoEW2Tensor π) .nil)))
          (oneHotZooInputTensor (a, b)))
        ⟨c.val, ZMod.val_lt c⟩ =
      sparseMoELogits (tokenRoutedMoE π) (a, b) c := by
  let xT := oneHotZooInputTensor (a, b)
  let e₀ : Fin p := zmodEquivFin p (π.symm a)
  change Tensor.getScalar
    (topKMoETensor (tokenRoutedMoERouterTensor π) (tokenRoutedMoEW1Tensor π)
      (tokenRoutedMoEW2Tensor π) xT) ⟨c.val, ZMod.val_lt c⟩ = _
  unfold topKMoETensor
  -- Step 1: Router scores equal `if e = e₀ then 1 else 0`
  have hscores : ∀ e : Fin p,
      Tensor.getScalar (matVecMulSpec (tokenRoutedMoERouterTensor π) xT) e =
        if e = e₀ then (1 : ℝ) else 0 := by
    intro e
    rw [Spec.getScalar_mat_vec_mul_spec]
    simp only [tokenRoutedMoERouterTensor, xT, oneHotZooInputTensor, Torch.get2_matrix,
      Torch.getScalar_vector, Matrix.of_apply]
    rw [sum_fin_two_mul_split]
    have h1 : (∑ i : Fin p,
        (if i.val < p then (tokenRoutedMoE π).routerW e (i.val : ZMod p) else (0 : ℝ)) *
          (if i.val < p then oneHot a (i.val : ZMod p) else oneHot b ((i.val - p : ℕ) : ZMod p))) =
        (tokenRoutedMoE π).routerW e a := by
      have hpt : ∀ i : Fin p,
          (if i.val < p then (tokenRoutedMoE π).routerW e (i.val : ZMod p) else (0 : ℝ)) *
            (if i.val < p then oneHot a (i.val : ZMod p) else oneHot b ((i.val - p : ℕ) : ZMod p)) =
          (tokenRoutedMoE π).routerW e (i.val : ZMod p) * oneHot a (i.val : ZMod p) := by
        intro i; simp [i.isLt]
      simp_rw [hpt]
      exact sum_fin_oneHot_select ((tokenRoutedMoE π).routerW e) a
    have h2 : (∑ i : Fin p,
        (if p + i.val < p then (tokenRoutedMoE π).routerW e ((p + i.val : ℕ) : ZMod p) else (0 : ℝ)) *
          (if p + i.val < p then oneHot a ((p + i.val : ℕ) : ZMod p)
           else oneHot b ((p + i.val - p : ℕ) : ZMod p))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (p + i.val < p) := by omega
      simp [hnot]
    rw [h1, h2, add_zero]
    by_cases he : e = e₀
    · subst he
      simpa [e₀] using (tokenRoutedMoE_router_strict_max π (a, b)).1.symm.trans (routerScore_eq _ _ _) |>.symm
    · have h0 := ((tokenRoutedMoE_router_strict_max π (a, b)).2 e he).1
      rw [routerScore_eq] at h0
      simp [he, h0]
  -- Step 2: Top-1 mask selects exclusively `e₀`
  have hmask : ∀ e : Fin p,
      Tensor.getScalar (topKActiveMask 1 (matVecMulSpec (tokenRoutedMoERouterTensor π) xT)) e =
        decide (e = e₀) := by
    intro e
    unfold topKActiveMask
    rw [getScalar_dim]
    by_cases he : e = e₀
    · subst he
      have hempty : ((List.finRange p).filter fun j =>
          topKExpertBeats (matVecMulSpec (tokenRoutedMoERouterTensor π) xT) j e₀) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j _
        unfold topKExpertBeats
        rw [hscores j, hscores e₀]
        by_cases hj : j = e₀
        · subst hj; simp
        · simp [hj]
      simp [hempty]
    · have hmem : e₀ ∈ (List.finRange p).filter fun j =>
          topKExpertBeats (matVecMulSpec (tokenRoutedMoERouterTensor π) xT) j e := by
        rw [List.mem_filter]
        refine ⟨List.mem_finRange e₀, ?_⟩
        unfold topKExpertBeats
        rw [hscores e₀, hscores e]
        simp [he]
      have hpos : 0 < ((List.finRange p).filter fun j =>
          topKExpertBeats (matVecMulSpec (tokenRoutedMoERouterTensor π) xT) j e).length :=
        List.length_pos_of_mem hmem
      have hnot : ¬ (((List.finRange p).filter fun j =>
          topKExpertBeats (matVecMulSpec (tokenRoutedMoERouterTensor π) xT) j e).length < 1) := by
        omega
      simp [he, hnot]
  -- Step 3: Hard-masked softmax gate at `e₀` is `1`
  have hgate_e₀ :
      Tensor.getScalar
        (Spec.hardMaskedSoftmaxVecSpec (matVecMulSpec (tokenRoutedMoERouterTensor π) xT)
          (topKActiveMask 1 (matVecMulSpec (tokenRoutedMoERouterTensor π) xT))) e₀ = 1 := by
    unfold Spec.hardMaskedSoftmaxVecSpec
    rw [foldl_hardMaskedMax_singleton _ _ e₀ hmask]
    dsimp only
    rw [divSpec, getScalar_map2Spec, getScalar_replicate, getScalar_map2Spec, hmask e₀]
    simp only [decide_true, ↓reduceIte, sub_self]
    have hnum_sum :
        sumSpec (map2Spec (fun score allowed => if allowed then MathFunctions.exp
          (score - Tensor.getScalar (matVecMulSpec (tokenRoutedMoERouterTensor π) xT) e₀) else 0)
          (matVecMulSpec (tokenRoutedMoERouterTensor π) xT)
          (topKActiveMask 1 (matVecMulSpec (tokenRoutedMoERouterTensor π) xT))) = 1 := by
      rw [sumSpec_vec_eq_sum]
      have hpt : ∀ e : Fin p,
          Tensor.getScalar
            (map2Spec (fun score allowed => if allowed then MathFunctions.exp
              (score - Tensor.getScalar (matVecMulSpec (tokenRoutedMoERouterTensor π) xT) e₀) else 0)
              (matVecMulSpec (tokenRoutedMoERouterTensor π) xT)
              (topKActiveMask 1 (matVecMulSpec (tokenRoutedMoERouterTensor π) xT))) e =
            if e = e₀ then (1 : ℝ) else 0 := by
        intro e
        rw [getScalar_map2Spec, hmask e]
        by_cases he : e = e₀
        · subst he
          simp only [decide_true, ↓reduceIte, sub_self]
          exact Real.exp_zero
        · simp [he]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hnum_sum]
    change Real.exp 0 / 1 = 1
    simp
  -- Step 4: Fold over experts collapses to the single active expert `e₀`
  rw [foldl_topKMoE_singleton e₀ _ hmask]
  rw [addSpec, getScalar_map2Spec, getScalar_full, zero_add]
  rw [scaleSpec, getScalar_map, hgate_e₀, mul_one]
  -- Step 5: Active expert `e₀`'s ReLU FFN matches `sparseMoELogits (tokenRoutedMoE π) (a, b) c`
  unfold topKMoEExpert
  rw [Spec.getScalar_mat_vec_mul_spec]
  have hw2 : ∀ j : Fin p,
      get2 (get (tokenRoutedMoEW2Tensor π) e₀) ⟨c.val, ZMod.val_lt c⟩ j =
        (tokenRoutedMoE π).U_exp e₀ c j := by
    intro j
    unfold tokenRoutedMoEW2Tensor
    rw [get_dim, Torch.get2_matrix]
    simp [Matrix.of_apply]
  have hw1 : ∀ j : Fin p,
      Tensor.getScalar (Activation.reluSpec (matVecMulSpec (get (tokenRoutedMoEW1Tensor π) e₀) xT)) j =
        (tokenRoutedMoE π).W_exp e₀ j b := by
    intro j
    simp only [Activation.reluSpec, getScalar_map, Activation.Math.reluSpec_eq_max]
    rw [Spec.getScalar_mat_vec_mul_spec]
    unfold tokenRoutedMoEW1Tensor
    rw [get_dim]
    simp only [xT, oneHotZooInputTensor, Torch.get2_matrix, Torch.getScalar_vector, Matrix.of_apply]
    rw [sum_fin_two_mul_split]
    have h1 : (∑ i : Fin p,
        (if i.val < p then (0 : ℝ) else (tokenRoutedMoE π).W_exp e₀ j ((i.val - p : ℕ) : ZMod p)) *
          (if i.val < p then oneHot a (i.val : ZMod p) else oneHot b ((i.val - p : ℕ) : ZMod p))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [i.isLt]
    have h2 : (∑ i : Fin p,
        (if p + i.val < p then (0 : ℝ) else (tokenRoutedMoE π).W_exp e₀ j ((p + i.val - p : ℕ) : ZMod p)) *
          (if p + i.val < p then oneHot a ((p + i.val : ℕ) : ZMod p)
           else oneHot b ((p + i.val - p : ℕ) : ZMod p))) = (tokenRoutedMoE π).W_exp e₀ j b := by
      have hpt : ∀ i : Fin p,
          (if p + i.val < p then (0 : ℝ) else (tokenRoutedMoE π).W_exp e₀ j ((p + i.val - p : ℕ) : ZMod p)) *
            (if p + i.val < p then oneHot a ((p + i.val : ℕ) : ZMod p)
             else oneHot b ((p + i.val - p : ℕ) : ZMod p)) =
          (tokenRoutedMoE π).W_exp e₀ j (i.val : ZMod p) * oneHot b (i.val : ZMod p) := by
        intro i
        have hnot : ¬ (p + i.val < p) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      simp_rw [hpt]
      exact sum_fin_oneHot_select ((tokenRoutedMoE π).W_exp e₀ j) b
    rw [h1, h2, zero_add]
    have hnn : 0 ≤ (tokenRoutedMoE π).W_exp e₀ j b := by
      unfold tokenRoutedMoE; dsimp only; split_ifs <;> norm_num
    exact max_eq_left hnn
  simp_rw [hw2, hw1]
  unfold sparseMoELogits sparseMoEExpertOut tokenRoutedMoE
  simp only [Finset.sum_singleton, ↓reduceIte, one_mul, e₀]

/-- Adjacency matrix `[[0, 1], [1, 0]]` of the 2-node undirected graph `{0, 1}` for
`Objects.Architecture.Ops.mpnn 2 d d`. -/
def twoNodeAdjTensor : Tensor ℝ [2, 2] :=
  Torch.matrix (Matrix.of fun i j : Fin 2 => if i = j then (0 : ℝ) else 1)

/-- Pack a pair of `d`-dimensional node feature vectors `(h₀, h₁)` into a `[2, d]` graph node
feature tensor. -/
def twoNodeFeatureTensor {d : ℕ} (h₀ h₁ : Fin d → ℝ) : Tensor ℝ [2, d] :=
  Torch.matrix (Matrix.of fun (v : Fin 2) (t : Fin d) => if v = 0 then h₀ t else h₁ t)

/-- **Canonical `Objects.Architecture.Ops.mpnn` Atom Permutation Symmetry:**
for EVERY message weight `wMsg`, self weight `wSelf`, and bias `b`, evaluating the closed MPNN atom
`Ops.mpnn 2 d d` on the undirected 2-node adjacency `twoNodeAdjTensor` swaps node outputs when the
two input nodes `(h₀, h₁)` are swapped, so sum-pooling the two node outputs is identically
permutation-symmetric (matching `cayleyGNN_permutation_symmetric`)! -/
theorem mpnn_atom_twoNode_symmetric {d : ℕ}
    (wMsg wSelf : Tensor ℝ [d, d]) (b : Tensor ℝ [d]) (h₀ h₁ : Fin d → ℝ) (t : Fin d) :
    get2 ((Ops.mpnn 2 d d).apply
        (.cons twoNodeAdjTensor (.cons wMsg (.cons wSelf (.cons b .nil))))
        (twoNodeFeatureTensor h₀ h₁)) 0 t +
      get2 ((Ops.mpnn 2 d d).apply
        (.cons twoNodeAdjTensor (.cons wMsg (.cons wSelf (.cons b .nil))))
        (twoNodeFeatureTensor h₀ h₁)) 1 t =
      get2 ((Ops.mpnn 2 d d).apply
        (.cons twoNodeAdjTensor (.cons wMsg (.cons wSelf (.cons b .nil))))
        (twoNodeFeatureTensor h₁ h₀)) 0 t +
      get2 ((Ops.mpnn 2 d d).apply
        (.cons twoNodeAdjTensor (.cons wMsg (.cons wSelf (.cons b .nil))))
        (twoNodeFeatureTensor h₁ h₀)) 1 t := by
  change get2 (mpnnTensor twoNodeAdjTensor wMsg wSelf b (twoNodeFeatureTensor h₀ h₁)) 0 t +
      get2 (mpnnTensor twoNodeAdjTensor wMsg wSelf b (twoNodeFeatureTensor h₀ h₁)) 1 t =
    get2 (mpnnTensor twoNodeAdjTensor wMsg wSelf b (twoNodeFeatureTensor h₁ h₀)) 0 t +
      get2 (mpnnTensor twoNodeAdjTensor wMsg wSelf b (twoNodeFeatureTensor h₁ h₀)) 1 t
  have hget2_mm : ∀ {m k n : ℕ} (A : Tensor ℝ [m, k]) (B : Tensor ℝ [k, n]) (i : Fin m) (j : Fin n),
      get2 (matMulSpec A B) i j = ∑ r : Fin k, get2 A i r * get2 B r j := by
    intro m k n A B i j
    rw [get2_eq_apply, matMulSpec, TorchLean.Tensor.Internal.Rep.get_ofFn,
      foldl_finRange_add_eq_sum, zero_add]
  have hAx : ∀ (u v : Fin d → ℝ) (i : Fin 2) (r : Fin d),
      get2 (matMulSpec twoNodeAdjTensor (twoNodeFeatureTensor u v)) i r =
        if i = 0 then v r else u r := by
    intro u v i r
    rw [hget2_mm, Fin.sum_univ_two]
    fin_cases i <;> simp [twoNodeAdjTensor, twoNodeFeatureTensor, Torch.get2_matrix]
  have hbr_eq : ∀ i : Fin 2, get2 (broadcastTo (rowsBroadcast 2 d) b) i t = Tensor.getScalar b t := by
    intro i
    have hdim : broadcastTo (rowsBroadcast 2 d) b = Tensor.dim fun _ : Fin 2 => b := by
      rw [broadcastTo_expand (le_refl _)]
      simp only [broadcastTo_self]
    rw [hdim, get2_eq_getScalar_get, get_dim]
  have hswap : ∀ (i : Fin 2),
      get2 (mpnnTensor twoNodeAdjTensor wMsg wSelf b (twoNodeFeatureTensor h₀ h₁)) i t =
        get2 (mpnnTensor twoNodeAdjTensor wMsg wSelf b (twoNodeFeatureTensor h₁ h₀))
          (if i = 0 then 1 else 0) t := by
    intro i
    unfold mpnnTensor
    simp only [addSpec, get2_map2Spec, hbr_eq]
    rw [hget2_mm, hget2_mm, hget2_mm, hget2_mm]
    simp_rw [hAx]
    fin_cases i <;> simp [twoNodeFeatureTensor, Torch.get2_matrix]
  rw [hswap 0, hswap 1]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  ring

end SOTAArchAtomBridges

/-! ## Section 9: Multi-Resource `CostVector` Pareto Dominance & Incomparability -/

section CostPareto

variable {p : ℕ} [NeZero p]

/-- **Strict `CostVector` Pareto Dominance (`GLUNet < QuadMLP`):**
for EVERY `p ≥ 1`, `gluNetCost p (2 * p)` is strictly below `quadMLPCost p (4 * p)` in the full
7-coordinate `Objects.Architecture.CostVector` partial order (`params`, `activeParams`,
`totalFlops`, `activeFlops`, `memory`, `latency`, `queries`). -/
theorem gluNet_strictly_pareto_dominates_quadMLP :
    gluNetCost p (2 * p) < quadMLPCost p (4 * p) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [lt_iff_le_and_ne]
  refine ⟨?_, ?_⟩
  · unfold gluNetCost quadMLPCost CostVector.dense
    refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl⟩
    · dsimp only; exact_mod_cast (show 3 * p * (2 * p) ≤ 3 * p * (4 * p) by nlinarith)
    · dsimp only; exact_mod_cast (show 3 * p * (2 * p) ≤ 3 * p * (4 * p) by nlinarith)
    · dsimp only; exact_mod_cast (show 2 * (2 * p) * (p + 1) ≤ 2 * (4 * p) * (p + 1) by nlinarith)
    · dsimp only; exact_mod_cast (show 2 * (2 * p) * (p + 1) ≤ 2 * (4 * p) * (p + 1) by nlinarith)
    · dsimp only; exact_mod_cast (show 3 * p * (2 * p) + 2 * p ≤ 3 * p * (4 * p) + 4 * p by nlinarith)
  · intro heq
    have hpar := congrArg CostVector.params heq
    unfold gluNetCost quadMLPCost CostVector.dense at hpar
    dsimp only at hpar
    have hnat : 3 * p * (2 * p) = 3 * p * (4 * p) := by exact_mod_cast hpar
    nlinarith

/-- **Strict `CostVector` Pareto Dominance (`QuadMLP < SwiGLUNet`):**
for EVERY `p ≥ 1`, `quadMLPCost p (4 * p) < swiGLUNetCost p (4 * p)` in the full 7-coordinate
`CostVector` partial order. -/
theorem quadMLP_strictly_pareto_dominates_swiGLUNet :
    quadMLPCost p (4 * p) < swiGLUNetCost p (4 * p) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [lt_iff_le_and_ne]
  refine ⟨?_, ?_⟩
  · unfold quadMLPCost swiGLUNetCost CostVector.dense
    refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl⟩
    · dsimp only; exact_mod_cast (show 3 * p * (4 * p) ≤ 3 * p * (4 * p) + 1 by omega)
    · dsimp only; exact_mod_cast (show 3 * p * (4 * p) ≤ 3 * p * (4 * p) + 1 by omega)
    · dsimp only; exact_mod_cast (show 2 * (4 * p) * (p + 1) ≤ 2 * (4 * p) * (p + 2) by nlinarith)
    · dsimp only; exact_mod_cast (show 2 * (4 * p) * (p + 1) ≤ 2 * (4 * p) * (p + 2) by nlinarith)
    · dsimp only; exact_mod_cast (show 3 * p * (4 * p) + 4 * p ≤ 3 * p * (4 * p) + 1 + 4 * p by omega)
  · intro heq
    have hpar := congrArg CostVector.params heq
    unfold quadMLPCost swiGLUNetCost CostVector.dense at hpar
    dsimp only at hpar
    have hnat : 3 * p * (4 * p) = 3 * p * (4 * p) + 1 := by exact_mod_cast hpar
    omega

/-- **Strict `CostVector` Pareto Dominance (`GLUNet < SwiGLUNet`):**
follows immediately by transitivity of `CostVector`'s `PartialOrder`. -/
theorem gluNet_strictly_pareto_dominates_swiGLUNet :
    gluNetCost p (2 * p) < swiGLUNetCost p (4 * p) :=
  lt_trans (gluNet_strictly_pareto_dominates_quadMLP (p := p))
    (quadMLP_strictly_pareto_dominates_swiGLUNet (p := p))

omit [NeZero p] in
/-- **Genuine Pareto Incomparability (`GLUNet ⊥ SparseMoE` for `p ≥ 3`):**
neither `gluNetCost p (2 * p)` nor `sparseMoECost p p p 1` dominates the other in `CostVector`'s
`PartialOrder`: `SparseMoE` has strictly fewer active FLOPs (`2 p² + p < 4 p (p + 1)`) and active
parameters (`3 p² < 6 p²`), while `GLUNet` has strictly fewer total parameters (`6 p² < 2 p³ + p²`). -/
theorem gluNet_pareto_incomparable_sparseMoE (hp : 3 ≤ p) :
    ¬ (gluNetCost p (2 * p) ≤ sparseMoECost p p p 1) ∧
    ¬ (sparseMoECost p p p 1 ≤ gluNetCost p (2 * p)) := by
  refine ⟨?_, ?_⟩
  · intro hle
    have hfl := hle.2.2.2.1
    unfold gluNetCost sparseMoECost CostVector.dense CostVector.sparseMoE at hfl
    dsimp only at hfl
    have hnat : 2 * (2 * p) * (p + 1) ≤ p + 2 * 1 * p * p := by exact_mod_cast hfl
    nlinarith
  · intro hle
    have hpar := hle.1
    unfold gluNetCost sparseMoECost CostVector.dense CostVector.sparseMoE at hpar
    dsimp only at hpar
    have hnat : p * p + p * (2 * p * p) ≤ 3 * p * (2 * p) := by exact_mod_cast hpar
    nlinarith

omit [NeZero p] in
/-- **Genuine Pareto Incomparability (`QuadMLP ⊥ SparseMoE` for `p ≥ 6`):**
`SparseMoE` achieves strictly fewer active FLOPs (`2 p² + p < 8 p (p + 1)`) while `QuadMLP` uses
strictly fewer total parameters (`12 p² < 2 p³ + p²`) for all `p ≥ 6`. -/
theorem quadMLP_pareto_incomparable_sparseMoE (hp : 6 ≤ p) :
    ¬ (quadMLPCost p (4 * p) ≤ sparseMoECost p p p 1) ∧
    ¬ (sparseMoECost p p p 1 ≤ quadMLPCost p (4 * p)) := by
  refine ⟨?_, ?_⟩
  · intro hle
    have hfl := hle.2.2.2.1
    unfold quadMLPCost sparseMoECost CostVector.dense CostVector.sparseMoE at hfl
    dsimp only at hfl
    have hnat : 2 * (4 * p) * (p + 1) ≤ p + 2 * 1 * p * p := by exact_mod_cast hfl
    nlinarith
  · intro hle
    have hpar := hle.1
    unfold quadMLPCost sparseMoECost CostVector.dense CostVector.sparseMoE at hpar
    dsimp only at hpar
    have hnat : p * p + p * (2 * p * p) ≤ 3 * p * (4 * p) := by exact_mod_cast hpar
    nlinarith

/-- **Inductive-Bias Cost-vs-Universality Separation (`CircularConvNet` vs. `GLUNet`, `p ≥ 4`):**
`CircularConvNet` strictly Pareto-dominates `GLUNet` on EVERY `CostVector` coordinate
(`circConvNetCost p < gluNetCost p (2 * p)`), yet is provably impossible on arbitrary relabelled
modular addition (`relabelTarget π`) where `GLUNet` is exact for all `π ∈ S_p`! -/
theorem circConvNet_strictly_pareto_dominates_gluNet_cost_but_fails_relabel (hp : 4 ≤ p) :
    circConvNetCost p < gluNetCost p (2 * p) ∧
    (∃ π : Equiv.Perm (ZMod p),
      (∀ θ : CircularConvNet p,
        ¬ (∀ a b c : ZMod p, c ≠ relabelTarget π (a, b) →
          circConvNetLogits θ (a, b) c <
            circConvNetLogits θ (a, b) (relabelTarget π (a, b)))) ∧
      (∀ a b c : ZMod p,
        gluLogits (fourierGLUNet π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0)) := by
  refine ⟨?_, ?_⟩
  · rw [lt_iff_le_and_ne]
    refine ⟨?_, ?_⟩
    · unfold circConvNetCost gluNetCost CostVector.dense
      refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl⟩
      · dsimp only; exact_mod_cast (show p ≤ 3 * p * (2 * p) by nlinarith)
      · dsimp only; exact_mod_cast (show p ≤ 3 * p * (2 * p) by nlinarith)
      · dsimp only; exact_mod_cast (show p * p ≤ 2 * (2 * p) * (p + 1) by nlinarith)
      · dsimp only; exact_mod_cast (show p * p ≤ 2 * (2 * p) * (p + 1) by nlinarith)
      · dsimp only; exact_mod_cast (show 2 * p ≤ 3 * p * (2 * p) + 2 * p by omega)
    · intro heq
      have hpar := congrArg CostVector.params heq
      unfold circConvNetCost gluNetCost CostVector.dense at hpar
      dsimp only at hpar
      have hnat : p = 3 * p * (2 * p) := by exact_mod_cast hpar
      nlinarith
  · obtain ⟨π, hno⟩ := circularConvNet_cannot_solve_arbitrary_relabel (p := p) hp
    exact ⟨π, hno, gluNet_exact_task1 π⟩

end CostPareto

/-! ## Section 10: `Problems.TheoremFamily` & Kernel-Checked `Problems.Dominates` Exports -/

section TheoremFamilies

variable {p q L : ℕ} [NeZero p] [NeZero q]

/-- **Theorem Family (RoPE `SoftmaxTransformer` Exact Task-1 over `relabelRegion`)**. -/
def softmaxTransformerExactRelabelFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ a b c : ZMod p,
        smtLogits (fourierSoftmaxTransformer π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, softmaxTransformer_exact_task1 π⟩

/-- **Theorem Family (`GLUNet` Width-`2 * p` Exact Task-1 over `relabelRegion`)**. -/
def gluNetExactRelabelFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ a b c : ZMod p,
        gluLogits (fourierGLUNet π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, gluNet_exact_task1 π⟩

/-- **Theorem Family (`GLUNet` Exact Task-1 Specialized to `exactRegion`, `π = 1`)**. -/
def gluNetExactAddFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := exactRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ a b c : ZMod p,
        gluLogits (fourierGLUNet π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    exact (gluNetExactRelabelFamily (p := p) O Θ U n).proved s
      (exactRegion_subset_relabelRegion p O Θ U n hs)

/-- **Theorem Family (`SwiGLUNet` Finite-`β` Exact Task-1 over `relabelRegion`)**. -/
def swiGLUNetExactRelabelFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ a b c : ZMod p,
        swiGLULogits (fourierSwiGLUNet π 1) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, fun a b c => (swiGLUNet_exact_argmax_task1 π zero_lt_one a b).1 c⟩

/-- **Theorem Family (Top-1 `SparseMoE` Exact Task-1 over `relabelRegion`)**. -/
def sparseMoEExactRelabelFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      IsValidTopKRouter (tokenRoutedMoE π) 1 ∧
      ∀ a b c : ZMod p,
        sparseMoELogits (tokenRoutedMoE π) (a, b) c =
          if c = relabelTarget π (a, b) then (1 : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, tokenRoutedMoE_valid_top1 π, sparseMoE_exact_task1 π⟩

/-- **Theorem Family (`CayleyGNN` Permutation-Symmetric Exact Task-1 over `relabelRegion`)**. -/
def cayleyGNNExactRelabelFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ a b c : ZMod p,
        cayleyGNNLogits (fourierCayleyGNN π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, cayleyGNN_exact_task1 π⟩

/-- **Theorem Family (Unified All-6 Universal SOTA Architectures Exact Task-1 over `relabelRegion`)**. -/
def sotaSixArchsTask1Family (hL : 1 ≤ L) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      IsValidTopKRouter (tokenRoutedMoE π) 1 ∧
      (∀ a b c : ZMod p,
        smtLogits (fourierSoftmaxTransformer π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
      (∀ a b c : ZMod p,
        gluLogits (fourierGLUNet π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
      (∀ a b c : ZMod p,
        swiGLULogits (fourierSwiGLUNet π 1) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
      (∀ a b c : ZMod p,
        sparseMoELogits (tokenRoutedMoE π) (a, b) c =
          if c = relabelTarget π (a, b) then (1 : ℝ) else 0) ∧
      (∀ a b c : ZMod p,
        scaledResNetLogits (fourierScaledResNet L π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
      (∀ a b c : ZMod p,
        cayleyGNNLogits (fourierCayleyGNN π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0)
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, tokenRoutedMoE_valid_top1 π,
      softmaxTransformer_exact_task1 π,
      gluNet_exact_task1 π,
      fun a b c => (swiGLUNet_exact_argmax_task1 π zero_lt_one a b).1 c,
      sparseMoE_exact_task1 π,
      scaledResNet_exact_task1 hL π,
      cayleyGNN_exact_task1 π⟩

/-- **Theorem Family (Unified All-6 Universal SOTA Architectures Exact Task-2 over `foldedRegion`)**. -/
def sotaSixArchsTask2Family (hL : 1 ≤ L) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
      s.world.task = relabelFoldedTask π_in π_out ∧
      ∀ a b : ZMod p, ∀ y : ZMod q,
        (foldModHead p q π_in π_out (smtLogits (fourierSoftmaxTransformer π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
        (foldModHead p q π_in π_out (gluLogits (fourierGLUNet π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
        (foldModHead p q π_in π_out (swiGLULogits (fourierSwiGLUNet π_in 1) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
        (foldModHead p q π_in π_out (sparseMoELogits (tokenRoutedMoE π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (1 : ℝ) else 0) ∧
        (foldModHead p q π_in π_out (scaledResNetLogits (fourierScaledResNet L π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
        (foldModHead p q π_in π_out (cayleyGNNLogits (fourierCayleyGNN π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0)
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π_in, π_out, htask, _⟩ := hs.2
    refine ⟨π_in, π_out, htask, fun a b y => ?_⟩
    have h6 := sota_six_new_archs_exact_task2 (q := q) hL π_in π_out a b y
    exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2.2⟩

/-- **Theorem Family (`CircularConvNet` `p`-Parameter Exact Task-1 over `exactRegion`, `π = 1`)**. -/
def circularConvNetExactAddFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := exactRegion p O Θ U n
  conclusion := fun s =>
    s.world.task = addTask p ∧
    (circConvNetCost p).params = ((p : ℕ) : ℝ≥0∞) ∧
    ∀ a b c : ZMod p,
      circConvNetLogits (canonicalConvNet p) (a, b) c =
        if c = addTarget p (a, b) then (1 : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .deterministic, .exact⟩
  proved := by
    intro s hs
    exact ⟨hs.2.1, rfl, circularConvNet_exact_task1⟩

/-- **Theorem Family (`CircularConvNet` Impossibility over Arbitrary Relabellings, `p ≥ 4`)**. -/
def circularConvNetRelabelImpossibilityFamily (hp : 4 ≤ p) (O Θ U : Type*) [MeasurableSpace U]
    (n : ℕ) : TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun _ =>
    ∃ π : Equiv.Perm (ZMod p),
      ∀ θ : CircularConvNet p,
        ¬ (∀ a b c : ZMod p, c ≠ relabelTarget π (a, b) →
          circConvNetLogits θ (a, b) c <
            circConvNetLogits θ (a, b) (relabelTarget π (a, b)))
  family := .limits
  signature := ⟨.approximation, .testabilityNoGo, .existential, .nogo⟩
  proved := fun _ _ => circularConvNet_cannot_solve_arbitrary_relabel (p := p) hp

/-- **Theorem Family (Cost-Bounded Universal Realization over `relabelRegion`)**:
existence of an exact Task-1 logit predictor with `CostVector ≤ budget` for every setup in
`relabelRegion`. Parameterizing by `budget : CostVector` induces exact kernel-checked `Dominates`
edges directly from the `CostVector` Pareto partial order! -/
def costBoundedExactRelabelFamily (budget : CostVector)
    (h_ach : gluNetCost p (2 * p) ≤ budget)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ (π : Equiv.Perm (ZMod p)) (cost : CostVector) (f : ZMod p × ZMod p → ZMod p → ℝ),
      s.world.task = relabelTask π ∧
      cost ≤ budget ∧
      (∀ a b c : ZMod p, f (a, b) c = if c = relabelTarget π (a, b) then (p : ℝ) else 0)
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .upper⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, gluNetCost p (2 * p), gluLogits (fourierGLUNet π),
      htask, h_ach, gluNet_exact_task1 π⟩

/-- **Theorem Family (`GLUNet` Cost-Bounded Exact Realization at `gluNetCost p (2 * p)`)**. -/
def gluNetCostBoundFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  costBoundedExactRelabelFamily (p := p) (gluNetCost p (2 * p)) le_rfl O Θ U n

/-- **Theorem Family (`QuadMLP` Cost-Bounded Exact Realization at `quadMLPCost p (4 * p)`)**. -/
def quadMlpCostBoundFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  costBoundedExactRelabelFamily (p := p) (quadMLPCost p (4 * p))
    (le_of_lt (gluNet_strictly_pareto_dominates_quadMLP (p := p))) O Θ U n

/-- **Theorem Family (`SwiGLUNet` Cost-Bounded Exact Realization at `swiGLUNetCost p (4 * p)`)**. -/
def swiGLUCostBoundFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  costBoundedExactRelabelFamily (p := p) (swiGLUNetCost p (4 * p))
    (le_of_lt (gluNet_strictly_pareto_dominates_swiGLUNet (p := p))) O Θ U n

/-- **Kernel-checked Dominance**: `GLUNet` cost-bounded exact realization (`gluNetCost p (2 * p)`)
dominates `QuadMLP` cost-bounded exact realization (`quadMLPCost p (4 * p)`). -/
theorem gluNetCostBound_dominates_quadMlpCostBound (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (gluNetCostBoundFamily (p := p) O Θ U n).toClaimSpec
      (quadMlpCostBoundFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, c, f, htask, hc, hex⟩ =>
    ⟨π, c, f, htask, le_trans hc (le_of_lt (gluNet_strictly_pareto_dominates_quadMLP (p := p))), hex⟩⟩

/-- **Kernel-checked Dominance**: `GLUNet` cost-bounded exact realization dominates `SwiGLUNet`
cost-bounded exact realization. -/
theorem gluNetCostBound_dominates_swiGLUCostBound (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (gluNetCostBoundFamily (p := p) O Θ U n).toClaimSpec
      (swiGLUCostBoundFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, c, f, htask, hc, hex⟩ =>
    ⟨π, c, f, htask, le_trans hc (le_of_lt (gluNet_strictly_pareto_dominates_swiGLUNet (p := p))), hex⟩⟩

/-- **Kernel-checked Dominance**: `QuadMLP` cost-bounded exact realization dominates `SwiGLUNet`
cost-bounded exact realization. -/
theorem quadMlpCostBound_dominates_swiGLUCostBound (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (quadMlpCostBoundFamily (p := p) O Θ U n).toClaimSpec
      (swiGLUCostBoundFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, c, f, htask, hc, hex⟩ =>
    ⟨π, c, f, htask, le_trans hc (le_of_lt (quadMLP_strictly_pareto_dominates_swiGLUNet (p := p))), hex⟩⟩

/-- **Kernel-checked Dominance**: universal `GLUNet` over `relabelRegion` dominates its `π = 1`
specialization over `exactRegion`. -/
theorem gluNetExactRelabel_dominates_exactAdd (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (gluNetExactRelabelFamily (p := p) O Θ U n).toClaimSpec
      (gluNetExactAddFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨exactRegion_subset_relabelRegion p O Θ U n, fun _ _ h => h⟩

/-- **Kernel-checked Dominance**: unified 6-SOTA-architecture Task-1 family dominates
`softmaxTransformerExactRelabelFamily`. -/
theorem sotaSixArchsTask1_dominates_softmaxTransformer (hL : 1 ≤ L)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (sotaSixArchsTask1Family (p := p) hL O Θ U n).toClaimSpec
      (softmaxTransformerExactRelabelFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, htask, _, hsmt, _, _, _, _, _⟩ => ⟨π, htask, hsmt⟩⟩

/-- **Kernel-checked Dominance**: unified 6-SOTA-architecture Task-1 family dominates
`gluNetExactRelabelFamily`. -/
theorem sotaSixArchsTask1_dominates_gluNet (hL : 1 ≤ L)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (sotaSixArchsTask1Family (p := p) hL O Θ U n).toClaimSpec
      (gluNetExactRelabelFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, htask, _, _, hglu, _, _, _, _⟩ => ⟨π, htask, hglu⟩⟩

/-- **Kernel-checked Dominance**: unified 6-SOTA-architecture Task-1 family dominates
`swiGLUNetExactRelabelFamily`. -/
theorem sotaSixArchsTask1_dominates_swiGLUNet (hL : 1 ≤ L)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (sotaSixArchsTask1Family (p := p) hL O Θ U n).toClaimSpec
      (swiGLUNetExactRelabelFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, htask, _, _, _, hswi, _, _, _⟩ => ⟨π, htask, hswi⟩⟩

/-- **Kernel-checked Dominance**: unified 6-SOTA-architecture Task-1 family dominates
`sparseMoEExactRelabelFamily`. -/
theorem sotaSixArchsTask1_dominates_sparseMoE (hL : 1 ≤ L)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (sotaSixArchsTask1Family (p := p) hL O Θ U n).toClaimSpec
      (sparseMoEExactRelabelFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, htask, hval, _, _, _, hmoe, _, _⟩ => ⟨π, htask, hval, hmoe⟩⟩

/-- **Kernel-checked Dominance**: unified 6-SOTA-architecture Task-1 family dominates
`cayleyGNNExactRelabelFamily`. -/
theorem sotaSixArchsTask1_dominates_cayleyGNN (hL : 1 ≤ L)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (sotaSixArchsTask1Family (p := p) hL O Θ U n).toClaimSpec
      (cayleyGNNExactRelabelFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, htask, _, _, _, _, _, _, hgnn⟩ => ⟨π, htask, hgnn⟩⟩

end TheoremFamilies

end OpenTheory.Theorems.Instances.ModArith.SOTAArchs

