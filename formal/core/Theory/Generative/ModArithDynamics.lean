import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Assumptions.Generative.Optimizers
import Theory.Generative.RelabelledModAddNeural
import Theory.Generative.ModArithArchitectures
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Training Dynamics, Implicit Bias, All-4-Optimizer Equivariance & Internal Representation Emergence

Formalizes the training-dynamics, implicit-bias, and representation-emergence theory on the
tractable slice `R_solved` for BOTH Task 1 (`RelabelledModularAddition.relabelTarget π`) and
Task 2 (`FoldedModularAddition.relabelFoldedTarget π_in π_out`) across neural architectures and
first-order optimizers:

1. **Complete Calculus Partial Derivatives & All-4-Optimizer Gauge Equivariance (Task 1 & Task 2):**
   * Completes `RelabelledModAddNeural` with genuine `HasDerivAt` proofs for `W2`, `b`, and
     `softmaxCrossEntropyLoss` (`empLoss_hasDerivAt_W2`, `empLoss_hasDerivAt_b`,
     `softmaxCrossEntropyLoss_hasDerivAt_logit`).
   * Proves all-step `π`-gauge equivariance across ALL 4 optimizers — SGD, Momentum-SGD, Adam,
     and AdamW — plus exact zero-weight-decay AdamW/Adam equivalence (`adamW_zero_wd_eq_adam_mlp`,
     `all_four_optimizers_gauge_equivariant`).
   * Extends forward equivariance, `L₂` norm invariance, squared/cross-entropy loss invariance,
     gradient equivariance, and all-step `(π_in, π_out)`-gauge equivariance across ALL 4 optimizers
     to Task 2's `FoldedOneHotMLP` (`folded_all_four_optimizers_gauge_equivariant`).
2. **Min-`L₂` Fourier Implicit Bias vs. Memorization & NTK / Lazy-Init Failure (Task 1 & Task 2):**
   * Exact `L₂²` norm computation for `fourierQuadMLP` (`(73/16) p² - p/4`) versus memorizing
     lookup-table MLPs (`lookupMemorizationMLP` with `p⁴ + 3 p²` and `lookupQuadMLP` with
     `(3/4) p⁴ + 4 p²`), proving strict `L₂²` separation for both Task 1 and Task 2, including
     rescaling-invariant separation at unit margin (`fourier_l2NormSq_lt_lookup_l2NormSq`,
     `fourier_unitMargin_l2NormSq_lt_lookup_allScales`, `folded_fourier_l2NormSq_lt_lookup_l2NormSq`).
   * Exact Pythagorean squared-error and 0-1 classification lower bounds proving that NO additive
     separable / lazy-NTK predictor `u c a + v c b` can fit `relabelTarget π` or
     `relabelFoldedTarget π_in π_out`, together with exact Fourier cross-character orthogonality to
     the additive space (`ntk_additive_cannot_fit_modAdd`, `ntk_additive_cannot_fit_foldedModAdd`).
3. **Exact Multi-Step Training Dynamics, Convergence Time `T`, & Internal Representation Emergence
   (explicit restricted tractable slice `R_solved`):**
   * **Frozen-backbone spectral GD (`QuadMLP`, `OneLayerAttention`, `SelectiveSSM` × both tasks):**
     trains the linear readout head under full-population (`p²`-input) weight-decayed squared loss
     on the frozen `π`-aligned Fourier feature backbone via a unified orthogonal-projection spectral
     GD engine with genuine calculus `HasDerivAt`, exact multi-step closed-form trajectory, explicit
     convergence time `T(ε)`, and exact zero 0-1 classification error after `T_cls`.
   * **Momentum-SGD & decoupled AdamW vs. Adam:** exact Momentum-SGD multi-step geometric
     contraction on the frozen-backbone spectral objective, AdamW vs. Adam spurious-mode decay
     separation, and decoupled AdamW sign-step finite-time entry.
   * **Decoupled balanced 2-layer Fourier-mode dynamics (`a(t+1) = a(t) + η a(t) (s* - a(t)²)`):**
     trains `p` decoupled 2-layer Fourier-mode amplitudes `(a_k, b_k)` under full-population cubic
     GD with exact balance preservation, monotone invariance, matching `Θ(log(1/a₀) / (η s*))`
     small-init saddle-escape plateau delay, Phase-2 geometric convergence, and genuine cosine-
     similarity emergence from strictly non-uniform initialization `nonUniformBalancedInit`
     (`cosSim(t = 0) < 1` strictly before training, rising to `≥ 1 - ε` after `T₁ + T₂`).
   * **Task-2 two-stage oracle-supervised emergence (`internal_twoStage_folded_rep_emergence_task2`):**
     trains Stage 1 on oracle `ZMod p` full-population squared loss and Stage 2 independently on
     oracle `oneHot → foldModMatrix` targets, combining them via a post-hoc composition accuracy
     bound. -/

noncomputable section

open Finset
open scoped Classical

namespace OpenTheory.Generative.ModArithDynamics

open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Generative.RelabelledModAddNeural
open OpenTheory.Generative.ModArithArchitectures

/-! ## Section 0: Shared Bridges & Discrete Fourier Orthogonality Helpers -/

section SharedHelpers

/-- Exact definitional identification between `ModArithArchitectures.relabelFoldTarget` and
`FoldedModularAddition.relabelFoldedTarget`. -/
theorem relabelFoldTarget_eq_relabelFoldedTarget {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (x : ZMod p × ZMod p) :
    ModArithArchitectures.relabelFoldTarget p q π_in π_out x =
      OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x := by
  rcases x with ⟨a, b⟩
  simp [ModArithArchitectures.relabelFoldTarget, relabelTarget,
    ModArithArchitectures.foldMod,
    OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget,
    OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd,
    OpenTheory.Assumptions.Instances.FoldedModularAddition.addMod,
    OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod]

/-- Discrete sine character sum vanishes identically over `ZMod p` for every integer frequency `m`. -/
theorem sum_sin_zmod_eq_zero {p : ℕ} [NeZero p] (m : ℤ) :
    ∑ k : Fin p, Real.sin (2 * Real.pi * (k.val : ℝ) * (m : ℝ) / (p : ℝ)) = 0 := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))
  have him : ∀ k : ℕ,
      (ζ ^ k).im = Real.sin (2 * Real.pi * (k : ℝ) * (m : ℝ) / (p : ℝ)) := by
    intro k
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) =
        (((2 * Real.pi * (k : ℝ) * (m : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  have hsum_im :
      ∑ k : Fin p, Real.sin (2 * Real.pi * (k.val : ℝ) * (m : ℝ) / (p : ℝ)) =
        (∑ k ∈ Finset.range p, ζ ^ k).im := by
    rw [Complex.im_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => (him k.val).symm
  rw [hsum_im]
  by_cases hm : (m : ZMod p) = 0
  · have hdvd : (p : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
    obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have harg : 2 * Real.pi * Complex.I * (((p : ℤ) * q : ℤ) : ℂ) / (p : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hpC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hdiv : (m : ℂ) / (p : ℂ) = (q : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I) * ((m : ℂ) / (p : ℂ)) =
            (2 * Real.pi * Complex.I) * (q : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (p : ℂ))
              = 2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
            _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
        exact mul_left_cancel₀ h2piI hmul
      have hmC : (m : ℂ) = ((p : ℤ) * q : ℤ) := by
        have h1 : (m : ℂ) = (q : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hdiv
        push_cast
        rw [h1, mul_comm]
      have hmZ : m = (p : ℤ) * q := Int.cast_inj.mp hmC
      have hdvd : (p : ℤ) ∣ m := ⟨q, hmZ⟩
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd)
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hpC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hgeom : (∑ k ∈ Finset.range p, ζ ^ k) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζp, sub_self]
    have hsum0 : ∑ k ∈ Finset.range p, ζ ^ k = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
    rw [hsum0, Complex.zero_im]

/-- Sum of `cos (fourierAngle π k c)` over all frequencies `k : Fin p` equals `p` at `c = π 0`
and `0` elsewhere. -/
theorem sum_cos_fourierAngle_freq {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p)) (c : ZMod p) :
    ∑ k : Fin p, Real.cos (fourierAngle π k c) = if c = π 0 then (p : ℝ) else 0 := by
  have harg : ∀ k : Fin p,
      fourierAngle π k c =
        2 * Real.pi * (k.val : ℝ) * (((π.symm c).val : ℤ) : ℝ) / (p : ℝ) := by
    intro k
    unfold fourierAngle
    push_cast
    rfl
  simp_rw [harg]
  rw [sum_cos_zmod_orthogonality ((π.symm c).val : ℤ)]
  have hiff : (((π.symm c).val : ℤ) : ZMod p) = 0 ↔ c = π 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    constructor
    · intro h
      calc c = π (π.symm c) := (π.apply_symm_apply c).symm
        _ = π 0 := by rw [h]
    · intro h
      rw [h, π.symm_apply_apply]
  simp only [hiff]

/-- Sum of `sin (fourierAngle π k c)` over all frequencies `k : Fin p` vanishes identically. -/
theorem sum_sin_fourierAngle_freq {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p)) (c : ZMod p) :
    ∑ k : Fin p, Real.sin (fourierAngle π k c) = 0 := by
  have harg : ∀ k : Fin p,
      fourierAngle π k c =
        2 * Real.pi * (k.val : ℝ) * (((π.symm c).val : ℤ) : ℝ) / (p : ℝ) := by
    intro k
    unfold fourierAngle
    push_cast
    rfl
  simp_rw [harg]
  exact sum_sin_zmod_eq_zero ((π.symm c).val : ℤ)

/-- Sum of `cos (fourierAngle π k a)` over all tokens `a : ZMod p` vanishes for nonzero `k`. -/
theorem sum_cos_fourierAngle_token {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p)) (k : Fin p) :
    ∑ a : ZMod p, Real.cos (fourierAngle π k a) = if k.val = 0 then (p : ℝ) else 0 := by
  let e : Fin p ≃ ZMod p := (zmodEquivFin p).symm.trans π
  rw [← Equiv.sum_comp e]
  have harg : ∀ x : Fin p,
      fourierAngle π k (e x) =
        2 * Real.pi * (x.val : ℝ) * ((k.val : ℤ) : ℝ) / (p : ℝ) := by
    intro x
    unfold fourierAngle
    have hx : (π.symm (e x)).val = x.val := by
      dsimp only [e]
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
    rw [hx]
    push_cast
    ring
  simp_rw [harg]
  rw [sum_cos_zmod_orthogonality (k.val : ℤ)]
  have hiff : (((k.val : ℤ) : ZMod p) = 0) ↔ k.val = 0 := by
    push_cast
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt, ZMod.val_zero] at hv
      exact hv
    · intro h
      rw [h, Nat.cast_zero]
  simp only [hiff]

/-- Sum of `sin (fourierAngle π k a)` over all tokens `a : ZMod p` vanishes for every `k`. -/
theorem sum_sin_fourierAngle_token {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p)) (k : Fin p) :
    ∑ a : ZMod p, Real.sin (fourierAngle π k a) = 0 := by
  let e : Fin p ≃ ZMod p := (zmodEquivFin p).symm.trans π
  rw [← Equiv.sum_comp e]
  have harg : ∀ x : Fin p,
      fourierAngle π k (e x) =
        2 * Real.pi * (x.val : ℝ) * ((k.val : ℤ) : ℝ) / (p : ℝ) := by
    intro x
    unfold fourierAngle
    have hx : (π.symm (e x)).val = x.val := by
      dsimp only [e]
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
    rw [hx]
    push_cast
    ring
  simp_rw [harg]
  exact sum_sin_zmod_eq_zero (k.val : ℤ)

/-- Canonical equivalence `ZMod p × ZMod p ≃ Fin (p * p)`. -/
def zmodPairEquiv (p : ℕ) [NeZero p] : ZMod p × ZMod p ≃ Fin (p * p) :=
  (Equiv.prodCongr (zmodEquivFin p) (zmodEquivFin p)).trans finProdFinEquiv

end SharedHelpers

/-! ## Section 1: Complete Calculus Derivatives & All-4-Optimizer Gauge Equivariance -/

section DerivativesAndOptimizers

variable {p q m : ℕ} [NeZero p] [NeZero q]

/-! ### 1A. Complete Missing Partial Derivatives (`W2`, `b`, and Softmax Cross-Entropy) -/

/-- **Calculus verification of `mlpGrad` (second embedding `W2 j₀ b₀`):** when `σ` is
differentiable with derivative `σ'`, the `W2 j₀ b₀` entry of `mlpGrad` is the genuine real
derivative of `empLoss σ sqOneHotLoss S` with respect to `θ.W2 j₀ b₀`. -/
theorem empLoss_hasDerivAt_W2 {n : ℕ} {σ σ' : ℝ → ℝ}
    (hσ : ∀ u : ℝ, HasDerivAt σ (σ' u) u)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (θ : OneHotMLP p m) (j₀ : Fin m) (b₀ : ZMod p) :
    HasDerivAt
      (fun t : ℝ => empLoss σ sqOneHotLoss S
        { θ with W2 := fun j b => if j = j₀ ∧ b = b₀ then t else θ.W2 j b })
      ((mlpGrad σ σ' sqOneHotLossGrad S θ).W2 j₀ b₀)
      (θ.W2 j₀ b₀) := by
  let θ_of : ℝ → OneHotMLP p m :=
    fun t => { θ with W2 := fun j b => if j = j₀ ∧ b = b₀ then t else θ.W2 j b }
  have hθ_eq : θ_of (θ.W2 j₀ b₀) = θ := by
    cases θ
    simp only [θ_of, OneHotMLP.mk.injEq, true_and, and_true]
    funext j b
    by_cases h : j = j₀ ∧ b = b₀ <;> simp [h]
  have hpre_deriv : ∀ (x : ZMod p × ZMod p) (j : Fin m),
      HasDerivAt (fun t : ℝ => preAct (θ_of t) x j)
        (if j = j₀ then oneHot x.2 b₀ else 0) (θ.W2 j₀ b₀) := by
    intro x j
    have hfun : (fun t : ℝ => preAct (θ_of t) x j) =
        fun t : ℝ => θ.W1 j x.1 + (if j = j₀ ∧ x.2 = b₀ then t else θ.W2 j x.2) + θ.b j := by
      funext t
      exact preAct_eq (θ_of t) x.1 x.2 j
    rw [hfun]
    by_cases hj : j = j₀
    · subst hj
      by_cases hb : x.2 = b₀
      · simp only [hb, and_self, ↓reduceIte, oneHot]
        simpa using ((hasDerivAt_id (θ.W2 j b₀)).const_add (θ.W1 j x.1)).add_const (θ.b j)
      · have hne : b₀ ≠ x.2 := Ne.symm hb
        simp only [hb, and_false, ↓reduceIte, oneHot, hne]
        exact hasDerivAt_const (θ.W2 j b₀) (θ.W1 j x.1 + θ.W2 j x.2 + θ.b j)
    · simp only [hj, false_and, ↓reduceIte]
      exact hasDerivAt_const (θ.W2 j₀ b₀) (θ.W1 j x.1 + θ.W2 j x.2 + θ.b j)
  have hlog_deriv : ∀ (x : ZMod p × ZMod p) (c : ZMod p),
      HasDerivAt (fun t : ℝ => logits σ (θ_of t) x c)
        (θ.U c j₀ * σ' (preAct θ x j₀) * oneHot x.2 b₀) (θ.W2 j₀ b₀) := by
    intro x c
    unfold logits RelabelledModAddNeural.hidden
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun t : ℝ => (θ_of t).U c j * σ (preAct (θ_of t) x j))
          (θ.U c j * (σ' (preAct θ x j) * (if j = j₀ then oneHot x.2 b₀ else 0)))
          (θ.W2 j₀ b₀) := by
      intro j _
      have hcomp := (hσ (preAct (θ_of (θ.W2 j₀ b₀)) x j)).comp (θ.W2 j₀ b₀) (hpre_deriv x j)
      rw [hθ_eq] at hcomp
      exact hcomp.const_mul (θ.U c j)
    have hsum := HasDerivAt.fun_sum hterm
    have hsimp : (∑ j : Fin m, θ.U c j * (σ' (preAct θ x j) *
        (if j = j₀ then oneHot x.2 b₀ else 0))) =
        θ.U c j₀ * σ' (preAct θ x j₀) * oneHot x.2 b₀ := by
      have hpt : ∀ j : Fin m,
          θ.U c j * (σ' (preAct θ x j) * (if j = j₀ then oneHot x.2 b₀ else 0)) =
            if j = j₀ then θ.U c j₀ * σ' (preAct θ x j₀) * oneHot x.2 b₀ else 0 := by
        intro j
        by_cases hj : j = j₀ <;> simp [hj, mul_assoc]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rwa [hsimp] at hsum
  have hloss_deriv : ∀ (i : Fin n),
      HasDerivAt (fun t : ℝ => sqOneHotLoss (logits σ (θ_of t) (S i).1) (S i).2)
        ((∑ c : ZMod p, sqOneHotLossGrad (logits σ θ (S i).1) (S i).2 c * θ.U c j₀) *
          σ' (preAct θ (S i).1 j₀) * oneHot (S i).1.2 b₀)
        (θ.W2 j₀ b₀) := by
    intro i
    unfold sqOneHotLoss
    have hcterm : ∀ c ∈ (Finset.univ : Finset (ZMod p)),
        HasDerivAt (fun t : ℝ => (logits σ (θ_of t) (S i).1 c - oneHot (S i).2 c) ^ 2)
          (2 * (logits σ θ (S i).1 c - oneHot (S i).2 c) *
            (θ.U c j₀ * σ' (preAct θ (S i).1 j₀) * oneHot (S i).1.2 b₀)) (θ.W2 j₀ b₀) := by
      intro c _
      have hpow := ((hlog_deriv (S i).1 c).sub_const (oneHot (S i).2 c)).fun_pow 2
      have hval : logits σ (θ_of (θ.W2 j₀ b₀)) (S i).1 c = logits σ θ (S i).1 c := by
        rw [hθ_eq]
      rw [hval] at hpow
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hpow
    have hsum := (HasDerivAt.fun_sum hcterm).const_mul (1 / 2 : ℝ)
    have hsimp : (1 / 2 : ℝ) *
        (∑ c : ZMod p, 2 * (logits σ θ (S i).1 c - oneHot (S i).2 c) *
          (θ.U c j₀ * σ' (preAct θ (S i).1 j₀) * oneHot (S i).1.2 b₀)) =
        (∑ c : ZMod p, sqOneHotLossGrad (logits σ θ (S i).1) (S i).2 c * θ.U c j₀) *
          σ' (preAct θ (S i).1 j₀) * oneHot (S i).1.2 b₀ := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold sqOneHotLossGrad
      ring
    rwa [hsimp] at hsum
  unfold empLoss mlpGrad
  dsimp only
  exact (HasDerivAt.fun_sum (fun i _ => hloss_deriv i)).const_mul (1 / (n : ℝ))

/-- **Calculus verification of `mlpGrad` (hidden bias `b j₀`):** when `σ` is differentiable with
derivative `σ'`, the `b j₀` entry of `mlpGrad` is the genuine real derivative of
`empLoss σ sqOneHotLoss S` with respect to `θ.b j₀`. -/
theorem empLoss_hasDerivAt_b {n : ℕ} {σ σ' : ℝ → ℝ}
    (hσ : ∀ u : ℝ, HasDerivAt σ (σ' u) u)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (θ : OneHotMLP p m) (j₀ : Fin m) :
    HasDerivAt
      (fun t : ℝ => empLoss σ sqOneHotLoss S
        { θ with b := fun j => if j = j₀ then t else θ.b j })
      ((mlpGrad σ σ' sqOneHotLossGrad S θ).b j₀)
      (θ.b j₀) := by
  let θ_of : ℝ → OneHotMLP p m :=
    fun t => { θ with b := fun j => if j = j₀ then t else θ.b j }
  have hθ_eq : θ_of (θ.b j₀) = θ := by
    cases θ
    simp only [θ_of, OneHotMLP.mk.injEq, true_and, and_true]
    funext j
    by_cases h : j = j₀ <;> simp [h]
  have hpre_deriv : ∀ (x : ZMod p × ZMod p) (j : Fin m),
      HasDerivAt (fun t : ℝ => preAct (θ_of t) x j)
        (if j = j₀ then (1 : ℝ) else 0) (θ.b j₀) := by
    intro x j
    have hfun : (fun t : ℝ => preAct (θ_of t) x j) =
        fun t : ℝ => θ.W1 j x.1 + θ.W2 j x.2 + (if j = j₀ then t else θ.b j) := by
      funext t
      exact preAct_eq (θ_of t) x.1 x.2 j
    rw [hfun]
    by_cases hj : j = j₀
    · simp only [hj, ↓reduceIte]
      simpa using (hasDerivAt_id (θ.b j₀)).const_add (θ.W1 j₀ x.1 + θ.W2 j₀ x.2)
    · simp only [hj, ↓reduceIte]
      exact hasDerivAt_const (θ.b j₀) (θ.W1 j x.1 + θ.W2 j x.2 + θ.b j)
  have hlog_deriv : ∀ (x : ZMod p × ZMod p) (c : ZMod p),
      HasDerivAt (fun t : ℝ => logits σ (θ_of t) x c)
        (θ.U c j₀ * σ' (preAct θ x j₀)) (θ.b j₀) := by
    intro x c
    unfold logits RelabelledModAddNeural.hidden
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun t : ℝ => (θ_of t).U c j * σ (preAct (θ_of t) x j))
          (θ.U c j * (σ' (preAct θ x j) * (if j = j₀ then (1 : ℝ) else 0)))
          (θ.b j₀) := by
      intro j _
      have hcomp := (hσ (preAct (θ_of (θ.b j₀)) x j)).comp (θ.b j₀) (hpre_deriv x j)
      rw [hθ_eq] at hcomp
      exact hcomp.const_mul (θ.U c j)
    have hsum := HasDerivAt.fun_sum hterm
    have hsimp : (∑ j : Fin m, θ.U c j * (σ' (preAct θ x j) *
        (if j = j₀ then (1 : ℝ) else 0))) =
        θ.U c j₀ * σ' (preAct θ x j₀) := by
      have hpt : ∀ j : Fin m,
          θ.U c j * (σ' (preAct θ x j) * (if j = j₀ then (1 : ℝ) else 0)) =
            if j = j₀ then θ.U c j₀ * σ' (preAct θ x j₀) else 0 := by
        intro j
        by_cases hj : j = j₀ <;> simp [hj]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rwa [hsimp] at hsum
  have hloss_deriv : ∀ (i : Fin n),
      HasDerivAt (fun t : ℝ => sqOneHotLoss (logits σ (θ_of t) (S i).1) (S i).2)
        ((∑ c : ZMod p, sqOneHotLossGrad (logits σ θ (S i).1) (S i).2 c * θ.U c j₀) *
          σ' (preAct θ (S i).1 j₀))
        (θ.b j₀) := by
    intro i
    unfold sqOneHotLoss
    have hcterm : ∀ c ∈ (Finset.univ : Finset (ZMod p)),
        HasDerivAt (fun t : ℝ => (logits σ (θ_of t) (S i).1 c - oneHot (S i).2 c) ^ 2)
          (2 * (logits σ θ (S i).1 c - oneHot (S i).2 c) *
            (θ.U c j₀ * σ' (preAct θ (S i).1 j₀))) (θ.b j₀) := by
      intro c _
      have hpow := ((hlog_deriv (S i).1 c).sub_const (oneHot (S i).2 c)).fun_pow 2
      have hval : logits σ (θ_of (θ.b j₀)) (S i).1 c = logits σ θ (S i).1 c := by
        rw [hθ_eq]
      rw [hval] at hpow
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hpow
    have hsum := (HasDerivAt.fun_sum hcterm).const_mul (1 / 2 : ℝ)
    have hsimp : (1 / 2 : ℝ) *
        (∑ c : ZMod p, 2 * (logits σ θ (S i).1 c - oneHot (S i).2 c) *
          (θ.U c j₀ * σ' (preAct θ (S i).1 j₀))) =
        (∑ c : ZMod p, sqOneHotLossGrad (logits σ θ (S i).1) (S i).2 c * θ.U c j₀) *
          σ' (preAct θ (S i).1 j₀) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold sqOneHotLossGrad
      ring
    rwa [hsimp] at hsum
  unfold empLoss mlpGrad
  dsimp only
  exact (HasDerivAt.fun_sum (fun i _ => hloss_deriv i)).const_mul (1 / (n : ℝ))

/-- Softmax probability distribution over `ZMod p` induced by logits `z : ZMod p → ℝ`. -/
def softmax (z : ZMod p → ℝ) (c : ZMod p) : ℝ :=
  Real.exp (z c) / ∑ c' : ZMod p, Real.exp (z c')

/-- Exact per-logit gradient of `softmaxCrossEntropyLoss`: `softmax z c - oneHot y c`. -/
def softmaxCrossEntropyLossGrad (z : ZMod p → ℝ) (y c : ZMod p) : ℝ :=
  softmax z c - oneHot y c

/-- The softmax cross-entropy logit gradient is permutation-equivariant under every token
permutation `π : Equiv.Perm (ZMod p)`. -/
theorem softmaxCrossEntropyLossGrad_permEquivariant :
    PermEquivariantLossGrad (softmaxCrossEntropyLossGrad (p := p)) := by
  intro π z y c
  unfold softmaxCrossEntropyLossGrad softmax
  dsimp only
  rw [Equiv.sum_comp π.symm (fun c' => Real.exp (z c')), π.symm_apply_apply, oneHot_perm_reindex]

/-- **Calculus verification of softmax cross-entropy loss:** the exact real derivative of
`softmaxCrossEntropyLoss` with respect to logit `z c₀` equals `softmax z c₀ - oneHot y c₀`. -/
theorem softmaxCrossEntropyLoss_hasDerivAt_logit (z : ZMod p → ℝ) (y c₀ : ZMod p) :
    HasDerivAt
      (fun t : ℝ => softmaxCrossEntropyLoss (fun c => if c = c₀ then t else z c) y)
      (softmax z c₀ - oneHot y c₀)
      (z c₀) := by
  let z_of : ℝ → ZMod p → ℝ := fun t c => if c = c₀ then t else z c
  have hz_eq : z_of (z c₀) = z := by
    funext c
    by_cases h : c = c₀ <;> simp [z_of, h]
  have hexp_term : ∀ c ∈ (Finset.univ : Finset (ZMod p)),
      HasDerivAt (fun t : ℝ => Real.exp (z_of t c))
        (if c = c₀ then Real.exp (z c₀) else 0) (z c₀) := by
    intro c _
    by_cases h : c = c₀
    · subst h
      simp only [z_of, ↓reduceIte]
      exact Real.hasDerivAt_exp (z c)
    · simp only [z_of, h, ↓reduceIte]
      exact hasDerivAt_const (z c₀) (Real.exp (z c))
  have hsum_deriv : HasDerivAt (fun t : ℝ => ∑ c : ZMod p, Real.exp (z_of t c))
      (Real.exp (z c₀)) (z c₀) := by
    have h := HasDerivAt.fun_sum hexp_term
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hZ_pos : 0 < ∑ c : ZMod p, Real.exp (z c) := by
    refine Finset.sum_pos (fun c _ => Real.exp_pos (z c)) ?_
    exact ⟨0, Finset.mem_univ 0⟩
  have hZ_at : (∑ c : ZMod p, Real.exp (z_of (z c₀) c)) = ∑ c : ZMod p, Real.exp (z c) := by
    rw [hz_eq]
  have hlog_deriv :
      HasDerivAt (fun t : ℝ => Real.log (∑ c : ZMod p, Real.exp (z_of t c)))
        (softmax z c₀) (z c₀) := by
    have h := hsum_deriv.log (by rw [hZ_at]; exact ne_of_gt hZ_pos)
    rw [hZ_at] at h
    exact h
  have hlin_deriv :
      HasDerivAt (fun t : ℝ => z_of t y) (oneHot y c₀) (z c₀) := by
    unfold oneHot
    by_cases h : y = c₀
    · subst h
      simp only [z_of, ↓reduceIte]
      exact hasDerivAt_id (z y)
    · have hne : c₀ ≠ y := Ne.symm h
      simp only [z_of, h, hne, ↓reduceIte]
      exact hasDerivAt_const (z c₀) (z y)
  unfold softmaxCrossEntropyLoss
  exact hlog_deriv.sub hlin_deriv

/-! ### 1B. All 4 Optimizers `π`-Gauge Equivariance on `OneHotMLP` (Task 1) -/

/-- Optimizer state for Momentum-SGD on `OneHotMLP` parameters: weights `params` and velocity `vel`. -/
structure MomentumMLPState (p m : ℕ) [NeZero p] where
  params : OneHotMLP p m
  vel : OneHotMLP p m

/-- Gauge action lifted to Momentum-SGD states. -/
def gaugeActMomentum (π : Equiv.Perm (ZMod p)) (st : MomentumMLPState p m) :
    MomentumMLPState p m where
  params := gaugeAct π st.params
  vel := gaugeAct π st.vel

/-- One Momentum-SGD step (`v' = β * v + g`, `w' = (1 - η * wd) * w - η * v'`) on `OneHotMLP`. -/
def momentumMLPStep (η β wd : ℝ) (g : OneHotMLP p m) (st : MomentumMLPState p m) :
    MomentumMLPState p m where
  params :=
    { W1 := fun j i => (1 - η * wd) * st.params.W1 j i - η * (β * st.vel.W1 j i + g.W1 j i)
      W2 := fun j i => (1 - η * wd) * st.params.W2 j i - η * (β * st.vel.W2 j i + g.W2 j i)
      b := fun j => (1 - η * wd) * st.params.b j - η * (β * st.vel.b j + g.b j)
      U := fun c j => (1 - η * wd) * st.params.U c j - η * (β * st.vel.U c j + g.U c j) }
  vel :=
    { W1 := fun j i => β * st.vel.W1 j i + g.W1 j i
      W2 := fun j i => β * st.vel.W2 j i + g.W2 j i
      b := fun j => β * st.vel.b j + g.b j
      U := fun c j => β * st.vel.U c j + g.U c j }

theorem momentumMLPStep_gaugeAct (η β wd : ℝ) (π : Equiv.Perm (ZMod p))
    (g : OneHotMLP p m) (st : MomentumMLPState p m) :
    momentumMLPStep η β wd (gaugeAct π g) (gaugeActMomentum π st) =
      gaugeActMomentum π (momentumMLPStep η β wd g st) := by
  rfl

/-- `t`-step Momentum-SGD trajectory on dataset `S` from initialization `st₀`. -/
def momentumMLPTrajectory {n : ℕ} (η β wd : ℝ) (σ σ' : ℝ → ℝ)
    (dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (st₀ : MomentumMLPState p m) :
    ℕ → MomentumMLPState p m
  | 0 => st₀
  | t + 1 =>
    let st := momentumMLPTrajectory η β wd σ σ' dℓ S st₀ t
    momentumMLPStep η β wd (mlpGrad σ σ' dℓ S st.params) st

/-- **Momentum-SGD `π`-gauge equivariance:** for every step `t : ℕ`, Momentum-SGD on the
`π`-relabelled dataset from `gaugeActMomentum π st₀` equals `gaugeActMomentum π` of training on
the original dataset. -/
theorem momentum_oneHot_gauge_equivariance {n : ℕ} (η β wd : ℝ) (σ σ' : ℝ → ℝ)
    {dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ} (hdℓ : PermEquivariantLossGrad dℓ)
    (π : Equiv.Perm (ZMod p)) (S : Fin n → (ZMod p × ZMod p) × ZMod p)
    (st₀ : MomentumMLPState p m) (t : ℕ) :
    momentumMLPTrajectory η β wd σ σ' dℓ (relabelDataset π S) (gaugeActMomentum π st₀) t =
      gaugeActMomentum π (momentumMLPTrajectory η β wd σ σ' dℓ S st₀ t) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [momentumMLPTrajectory, ih]
    change momentumMLPStep η β wd
        (mlpGrad σ σ' dℓ (relabelDataset π S)
          (gaugeAct π (momentumMLPTrajectory η β wd σ σ' dℓ S st₀ k).params))
        (gaugeActMomentum π (momentumMLPTrajectory η β wd σ σ' dℓ S st₀ k)) = _
    rw [mlpGrad_gaugeAct σ σ' hdℓ π S (momentumMLPTrajectory η β wd σ σ' dℓ S st₀ k).params,
      momentumMLPStep_gaugeAct]

/-- Scalar Adam coordinate update with bias correction at step `t + 1` (zero decoupled weight decay). -/
def adamScalarUpdate (η β₁ β₂ ε : ℝ) (step : ℕ) (w mVal vVal g : ℝ) : ℝ × ℝ × ℝ :=
  let mNew := β₁ * mVal + (1 - β₁) * g
  let vNew := β₂ * vVal + (1 - β₂) * g ^ 2
  let mHat := mNew / (1 - β₁ ^ (step + 1))
  let vHat := vNew / (1 - β₂ ^ (step + 1))
  let wNew := w - η * (mHat / (Real.sqrt vHat + ε))
  (wNew, mNew, vNew)

/-- Full coordinatewise Adam update on `RelabelledModAddNeural.AdamWState p m` (sharing the exact
moment/step-count state with `adamWStep`, mirroring `Assumptions.Generative.Optimizers.adamWAlgorithm_zero_wd_eq_adam_params`). -/
def adamMLPStep (η β₁ β₂ ε : ℝ) (g : OneHotMLP p m) (st : RelabelledModAddNeural.AdamWState p m) :
    RelabelledModAddNeural.AdamWState p m where
  params :=
    { W1 := fun j i => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.W1 j i) (st.m1.W1 j i) (st.v2.W1 j i) (g.W1 j i)).1
      W2 := fun j i => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.W2 j i) (st.m1.W2 j i) (st.v2.W2 j i) (g.W2 j i)).1
      b := fun j => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.b j) (st.m1.b j) (st.v2.b j) (g.b j)).1
      U := fun c j => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.U c j) (st.m1.U c j) (st.v2.U c j) (g.U c j)).1 }
  m1 :=
    { W1 := fun j i => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.W1 j i) (st.m1.W1 j i) (st.v2.W1 j i) (g.W1 j i)).2.1
      W2 := fun j i => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.W2 j i) (st.m1.W2 j i) (st.v2.W2 j i) (g.W2 j i)).2.1
      b := fun j => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.b j) (st.m1.b j) (st.v2.b j) (g.b j)).2.1
      U := fun c j => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.U c j) (st.m1.U c j) (st.v2.U c j) (g.U c j)).2.1 }
  v2 :=
    { W1 := fun j i => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.W1 j i) (st.m1.W1 j i) (st.v2.W1 j i) (g.W1 j i)).2.2
      W2 := fun j i => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.W2 j i) (st.m1.W2 j i) (st.v2.W2 j i) (g.W2 j i)).2.2
      b := fun j => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.b j) (st.m1.b j) (st.v2.b j) (g.b j)).2.2
      U := fun c j => (adamScalarUpdate η β₁ β₂ ε st.step (st.params.U c j) (st.m1.U c j) (st.v2.U c j) (g.U c j)).2.2 }
  step := st.step + 1

/-- **Zero weight-decay AdamW = Adam equivalence on `OneHotMLP`:** directly mirroring TorchLean's
`OpenTheory.Generative.adamWAlgorithm_zero_wd_eq_adam_params`, `adamWStep` with `wd = 0` equals
`adamMLPStep` identically on every parameter, moment, and step counter. -/
theorem adamW_zero_wd_eq_adam_mlp (η β₁ β₂ ε : ℝ)
    (g : OneHotMLP p m) (st : RelabelledModAddNeural.AdamWState p m) :
    RelabelledModAddNeural.adamWStep η 0 β₁ β₂ ε g st = adamMLPStep η β₁ β₂ ε g st := by
  have hsc : ∀ (step : ℕ) (w mVal vVal gv : ℝ),
      adamWScalarUpdate η 0 β₁ β₂ ε step w mVal vVal gv =
        adamScalarUpdate η β₁ β₂ ε step w mVal vVal gv := by
    intro step w mVal vVal gv
    unfold adamWScalarUpdate adamScalarUpdate
    simp
  unfold RelabelledModAddNeural.adamWStep adamMLPStep
  simp only [hsc]

/-- `t`-step Adam trajectory on dataset `S`. -/
def adamMLPTrajectory {n : ℕ} (η β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    (dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (st₀ : RelabelledModAddNeural.AdamWState p m) :
    ℕ → RelabelledModAddNeural.AdamWState p m
  | 0 => st₀
  | t + 1 =>
    let st := adamMLPTrajectory η β₁ β₂ ε σ σ' dℓ S st₀ t
    adamMLPStep η β₁ β₂ ε (mlpGrad σ σ' dℓ S st.params) st

/-- Multi-step trajectory equality between `adamWTrajectory` at `wd = 0` and `adamMLPTrajectory`. -/
theorem adamWTrajectory_zero_wd_eq_adam {n : ℕ} (η β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    (dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (st₀ : RelabelledModAddNeural.AdamWState p m)
    (t : ℕ) :
    adamWTrajectory η 0 β₁ β₂ ε σ σ' dℓ S st₀ t =
      adamMLPTrajectory η β₁ β₂ ε σ σ' dℓ S st₀ t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [adamWTrajectory, adamMLPTrajectory, ih]
    exact adamW_zero_wd_eq_adam_mlp η β₁ β₂ ε _ _

/-- **Adam `π`-gauge equivariance:** for every step `t : ℕ`, Adam training on the `π`-relabelled
dataset from `gaugeActAdamW π st₀` equals `gaugeActAdamW π` of training on the original dataset. -/
theorem adam_oneHot_gauge_equivariance {n : ℕ} (η β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    {dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ} (hdℓ : PermEquivariantLossGrad dℓ)
    (π : Equiv.Perm (ZMod p)) (S : Fin n → (ZMod p × ZMod p) × ZMod p)
    (st₀ : RelabelledModAddNeural.AdamWState p m) (t : ℕ) :
    adamMLPTrajectory η β₁ β₂ ε σ σ' dℓ (relabelDataset π S) (gaugeActAdamW π st₀) t =
      gaugeActAdamW π (adamMLPTrajectory η β₁ β₂ ε σ σ' dℓ S st₀ t) := by
  rw [← adamWTrajectory_zero_wd_eq_adam, ← adamWTrajectory_zero_wd_eq_adam]
  exact adamW_oneHot_gauge_equivariance η 0 β₁ β₂ ε σ σ' hdℓ π S st₀ t

/-- **All-4-Optimizer Task-1 `π`-Gauge Equivariance Summary:** SGD, Momentum-SGD, Adam, and AdamW
all commute identically with `gaugeAct π` at every training step `t : ℕ` for any permutation-equivariant
loss gradient (including both `sqOneHotLossGrad` and `softmaxCrossEntropyLossGrad`). -/
theorem all_four_optimizers_gauge_equivariant {n : ℕ}
    (η β wd β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    {dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ} (hdℓ : PermEquivariantLossGrad dℓ)
    (π : Equiv.Perm (ZMod p)) (S : Fin n → (ZMod p × ZMod p) × ZMod p)
    (θ₀ : OneHotMLP p m) (mst₀ : MomentumMLPState p m)
    (ast₀ : RelabelledModAddNeural.AdamWState p m) (t : ℕ) :
    gdTrajectory η wd σ σ' dℓ (relabelDataset π S) (gaugeAct π θ₀) t =
        gaugeAct π (gdTrajectory η wd σ σ' dℓ S θ₀ t) ∧
    momentumMLPTrajectory η β wd σ σ' dℓ (relabelDataset π S) (gaugeActMomentum π mst₀) t =
        gaugeActMomentum π (momentumMLPTrajectory η β wd σ σ' dℓ S mst₀ t) ∧
    adamMLPTrajectory η β₁ β₂ ε σ σ' dℓ (relabelDataset π S) (gaugeActAdamW π ast₀) t =
        gaugeActAdamW π (adamMLPTrajectory η β₁ β₂ ε σ σ' dℓ S ast₀ t) ∧
    adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ (relabelDataset π S) (gaugeActAdamW π ast₀) t =
        gaugeActAdamW π (adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ S ast₀ t) :=
  ⟨gd_oneHot_gauge_equivariance η wd σ σ' hdℓ π S θ₀ t,
   momentum_oneHot_gauge_equivariance η β wd σ σ' hdℓ π S mst₀ t,
   adam_oneHot_gauge_equivariance η β₁ β₂ ε σ σ' hdℓ π S ast₀ t,
   adamW_oneHot_gauge_equivariance η wd β₁ β₂ ε σ σ' hdℓ π S ast₀ t⟩

/-! ### 1C. Task 2 `(π_in, π_out)`-Gauge Equivariance (`FoldedOneHotMLP`) across All 4 Optimizers -/

/-- Two-stage one-hot 2-layer MLP for Task 2 (`ZMod p × ZMod p → (ZMod q → ℝ)`): input token
embeddings `W1, W2` on `ZMod p`, hidden bias `b`, and output unembedding `U` on `ZMod q`. -/
structure FoldedOneHotMLP (p q m : ℕ) [NeZero p] [NeZero q] where
  W1 : Fin m → ZMod p → ℝ
  W2 : Fin m → ZMod p → ℝ
  b : Fin m → ℝ
  U : ZMod q → Fin m → ℝ

/-- Pre-activation of hidden unit `j` in `FoldedOneHotMLP` on one-hot pair `oneHotPair x`. -/
def foldedPreAct (θ : FoldedOneHotMLP p q m) (x : ZMod p × ZMod p) (j : Fin m) : ℝ :=
  (∑ i : ZMod p, θ.W1 j i * oneHot x.1 i) +
    (∑ i : ZMod p, θ.W2 j i * oneHot x.2 i) + θ.b j

/-- Hidden post-activation of unit `j` in `FoldedOneHotMLP`. -/
def foldedHidden (σ : ℝ → ℝ) (θ : FoldedOneHotMLP p q m) (x : ZMod p × ZMod p) (j : Fin m) : ℝ :=
  σ (foldedPreAct θ x j)

/-- Output logits vector `ZMod q → ℝ` of `FoldedOneHotMLP` on input pair `x`. -/
def foldedLogits (σ : ℝ → ℝ) (θ : FoldedOneHotMLP p q m) (x : ZMod p × ZMod p) (y : ZMod q) : ℝ :=
  ∑ j : Fin m, θ.U y j * foldedHidden σ θ x j

theorem foldedPreAct_eq (θ : FoldedOneHotMLP p q m) (a b : ZMod p) (j : Fin m) :
    foldedPreAct θ (a, b) j = θ.W1 j a + θ.W2 j b + θ.b j := by
  unfold foldedPreAct oneHot
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem foldedHidden_eq (σ : ℝ → ℝ) (θ : FoldedOneHotMLP p q m) (a b : ZMod p) (j : Fin m) :
    foldedHidden σ θ (a, b) j = σ (θ.W1 j a + θ.W2 j b + θ.b j) := by
  rw [foldedHidden, foldedPreAct_eq]

/-- Task-2 `(π_in, π_out)`-gauge action on `FoldedOneHotMLP`: permutes input columns of `W1, W2`
by `π_in` and output rows of `U` by `π_out`. -/
def foldedGaugeAct (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (θ : FoldedOneHotMLP p q m) : FoldedOneHotMLP p q m where
  W1 := fun j i => θ.W1 j (π_in.symm i)
  W2 := fun j i => θ.W2 j (π_in.symm i)
  b := θ.b
  U := fun y j => θ.U (π_out.symm y) j

theorem foldedGaugeAct_one (θ : FoldedOneHotMLP p q m) :
    foldedGaugeAct (1 : Equiv.Perm (ZMod p)) (1 : Equiv.Perm (ZMod q)) θ = θ := by
  cases θ
  rfl

theorem foldedGaugeAct_mul (π₁ π₂ : Equiv.Perm (ZMod p)) (τ₁ τ₂ : Equiv.Perm (ZMod q))
    (θ : FoldedOneHotMLP p q m) :
    foldedGaugeAct (π₁ * π₂) (τ₁ * τ₂) θ =
      foldedGaugeAct π₁ τ₁ (foldedGaugeAct π₂ τ₂ θ) := by
  cases θ
  rfl

/-- **Task-2 forward-pass `(π_in, π_out)`-gauge equivariance:** conjugates input pairs by `π_in`
and output classes by `π_out`, matching `relabelFoldedTarget π_in π_out`. -/
theorem foldedOneHot_perm_equivariance (σ : ℝ → ℝ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (θ : FoldedOneHotMLP p q m) (a b : ZMod p) (y : ZMod q) :
    foldedLogits σ (foldedGaugeAct π_in π_out θ) (π_in a, π_in b) (π_out y) =
      foldedLogits σ θ (a, b) y := by
  unfold foldedLogits
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [foldedHidden_eq, foldedHidden_eq]
  simp [foldedGaugeAct]

theorem foldedOneHot_perm_equivariance_symm (σ : ℝ → ℝ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (θ : FoldedOneHotMLP p q m) (a b : ZMod p) (y : ZMod q) :
    foldedLogits σ (foldedGaugeAct π_in π_out θ) (a, b) y =
      foldedLogits σ θ (π_in.symm a, π_in.symm b) (π_out.symm y) := by
  have h := foldedOneHot_perm_equivariance σ π_in π_out θ (π_in.symm a) (π_in.symm b) (π_out.symm y)
  simpa using h

/-- Squared `L₂` parameter norm of `FoldedOneHotMLP p q m`. -/
def foldedL2NormSq (θ : FoldedOneHotMLP p q m) : ℝ :=
  (∑ j : Fin m, ∑ i : ZMod p, (θ.W1 j i) ^ 2) +
  (∑ j : Fin m, ∑ i : ZMod p, (θ.W2 j i) ^ 2) +
  (∑ j : Fin m, (θ.b j) ^ 2) +
  (∑ y : ZMod q, ∑ j : Fin m, (θ.U y j) ^ 2)

/-- **Task-2 `L₂`-norm invariance under `(π_in, π_out)`-gauge action.** -/
theorem foldedL2NormSq_gaugeAct (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (θ : FoldedOneHotMLP p q m) :
    foldedL2NormSq (foldedGaugeAct π_in π_out θ) = foldedL2NormSq θ := by
  unfold foldedL2NormSq foldedGaugeAct
  dsimp only
  have h1 : ∀ j : Fin m,
      ∑ i : ZMod p, (θ.W1 j (π_in.symm i)) ^ 2 = ∑ i : ZMod p, (θ.W1 j i) ^ 2 :=
    fun j => Equiv.sum_comp π_in.symm (fun i => (θ.W1 j i) ^ 2)
  have h2 : ∀ j : Fin m,
      ∑ i : ZMod p, (θ.W2 j (π_in.symm i)) ^ 2 = ∑ i : ZMod p, (θ.W2 j i) ^ 2 :=
    fun j => Equiv.sum_comp π_in.symm (fun i => (θ.W2 j i) ^ 2)
  have hU : ∑ y : ZMod q, ∑ j : Fin m, (θ.U (π_out.symm y) j) ^ 2 =
      ∑ y : ZMod q, ∑ j : Fin m, (θ.U y j) ^ 2 :=
    Equiv.sum_comp π_out.symm (fun y => ∑ j : Fin m, (θ.U y j) ^ 2)
  simp_rw [h1, h2, hU]

/-- Relabel all inputs by `π_in` and targets by `π_out` on a Task-2 dataset `S`. -/
def relabelFoldedDataset {n : ℕ} (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (S : Fin n → (ZMod p × ZMod p) × ZMod q) : Fin n → (ZMod p × ZMod p) × ZMod q :=
  fun i => ((π_in (S i).1.1, π_in (S i).1.2), π_out (S i).2)

/-- Empirical average loss of a `FoldedOneHotMLP` on a Task-2 dataset `S`. -/
def foldedEmpLoss {n : ℕ} (σ : ℝ → ℝ) (ℓ : (ZMod q → ℝ) → ZMod q → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod q) (θ : FoldedOneHotMLP p q m) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (foldedLogits σ θ (S i).1) (S i).2

/-- **Task-2 empirical loss invariance** (holds for both `sqOneHotLoss` and `softmaxCrossEntropyLoss`). -/
theorem foldedEmpLoss_gaugeAct {n : ℕ} (σ : ℝ → ℝ) {ℓ : (ZMod q → ℝ) → ZMod q → ℝ}
    (hℓ : PermInvariantLoss ℓ) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (S : Fin n → (ZMod p × ZMod p) × ZMod q) (θ : FoldedOneHotMLP p q m) :
    foldedEmpLoss σ ℓ (relabelFoldedDataset π_in π_out S) (foldedGaugeAct π_in π_out θ) =
      foldedEmpLoss σ ℓ S θ := by
  unfold foldedEmpLoss relabelFoldedDataset
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlog : foldedLogits σ (foldedGaugeAct π_in π_out θ) (π_in (S i).1.1, π_in (S i).1.2) =
      fun y => foldedLogits σ θ (S i).1 (π_out.symm y) := by
    funext y
    exact (foldedOneHot_perm_equivariance_symm σ π_in π_out θ
      (π_in (S i).1.1) (π_in (S i).1.2) y).trans (by simp)
  rw [hlog]
  exact hℓ π_out (foldedLogits σ θ (S i).1) (S i).2

/-- Exact backpropagated empirical-loss gradient for `FoldedOneHotMLP`. -/
def foldedMLPGrad {n : ℕ} (σ σ' : ℝ → ℝ) (dℓ : (ZMod q → ℝ) → ZMod q → ZMod q → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod q) (θ : FoldedOneHotMLP p q m) :
    FoldedOneHotMLP p q m where
  W1 := fun j a =>
    (1 / (n : ℝ)) * ∑ i : Fin n,
      (∑ y : ZMod q, dℓ (foldedLogits σ θ (S i).1) (S i).2 y * θ.U y j) *
        σ' (foldedPreAct θ (S i).1 j) * oneHot (S i).1.1 a
  W2 := fun j b =>
    (1 / (n : ℝ)) * ∑ i : Fin n,
      (∑ y : ZMod q, dℓ (foldedLogits σ θ (S i).1) (S i).2 y * θ.U y j) *
        σ' (foldedPreAct θ (S i).1 j) * oneHot (S i).1.2 b
  b := fun j =>
    (1 / (n : ℝ)) * ∑ i : Fin n,
      (∑ y : ZMod q, dℓ (foldedLogits σ θ (S i).1) (S i).2 y * θ.U y j) *
        σ' (foldedPreAct θ (S i).1 j)
  U := fun y j =>
    (1 / (n : ℝ)) * ∑ i : Fin n,
      dℓ (foldedLogits σ θ (S i).1) (S i).2 y * foldedHidden σ θ (S i).1 j

/-- **Task-2 gradient `(π_in, π_out)`-gauge equivariance.** -/
theorem foldedMLPGrad_gaugeAct {n : ℕ} (σ σ' : ℝ → ℝ) {dℓ : (ZMod q → ℝ) → ZMod q → ZMod q → ℝ}
    (hdℓ : PermEquivariantLossGrad dℓ) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (S : Fin n → (ZMod p × ZMod p) × ZMod q) (θ : FoldedOneHotMLP p q m) :
    foldedMLPGrad σ σ' dℓ (relabelFoldedDataset π_in π_out S) (foldedGaugeAct π_in π_out θ) =
      foldedGaugeAct π_in π_out (foldedMLPGrad σ σ' dℓ S θ) := by
  have hpre : ∀ (i : Fin n) (j : Fin m),
      foldedPreAct (foldedGaugeAct π_in π_out θ) (relabelFoldedDataset π_in π_out S i).1 j =
        foldedPreAct θ (S i).1 j := by
    intro i j
    dsimp only [relabelFoldedDataset]
    rw [foldedPreAct_eq, foldedPreAct_eq]
    simp [foldedGaugeAct]
  have hlog : ∀ (i : Fin n),
      foldedLogits σ (foldedGaugeAct π_in π_out θ) (relabelFoldedDataset π_in π_out S i).1 =
        fun y => foldedLogits σ θ (S i).1 (π_out.symm y) := by
    intro i
    funext y
    dsimp only [relabelFoldedDataset]
    have h := foldedOneHot_perm_equivariance_symm σ π_in π_out θ
      (π_in (S i).1.1) (π_in (S i).1.2) y
    simpa using h
  have hdelta : ∀ (i : Fin n) (j : Fin m),
      (∑ y : ZMod q,
        dℓ (foldedLogits σ (foldedGaugeAct π_in π_out θ)
            (relabelFoldedDataset π_in π_out S i).1)
          (relabelFoldedDataset π_in π_out S i).2 y *
          (foldedGaugeAct π_in π_out θ).U y j) =
      ∑ y : ZMod q, dℓ (foldedLogits σ θ (S i).1) (S i).2 y * θ.U y j := by
    intro i j
    rw [← Equiv.sum_comp π_out]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hlog i]
    dsimp only [relabelFoldedDataset, foldedGaugeAct]
    rw [hdℓ π_out (foldedLogits σ θ (S i).1) (S i).2 y, π_out.symm_apply_apply]
  have hW1 : (foldedMLPGrad σ σ' dℓ (relabelFoldedDataset π_in π_out S)
      (foldedGaugeAct π_in π_out θ)).W1 =
      (foldedGaugeAct π_in π_out (foldedMLPGrad σ σ' dℓ S θ)).W1 := by
    funext j a
    dsimp only [foldedMLPGrad, foldedGaugeAct]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ y : ZMod q, dℓ (foldedLogits σ (foldedGaugeAct π_in π_out θ)
        (relabelFoldedDataset π_in π_out S i).1)
        (relabelFoldedDataset π_in π_out S i).2 y * (foldedGaugeAct π_in π_out θ).U y j) *
        σ' (foldedPreAct (foldedGaugeAct π_in π_out θ)
          (relabelFoldedDataset π_in π_out S i).1 j) *
        oneHot (relabelFoldedDataset π_in π_out S i).1.1 a = _
    rw [hdelta i j, hpre i j]
    dsimp only [relabelFoldedDataset]
    rw [oneHot_perm_symm]
  have hW2 : (foldedMLPGrad σ σ' dℓ (relabelFoldedDataset π_in π_out S)
      (foldedGaugeAct π_in π_out θ)).W2 =
      (foldedGaugeAct π_in π_out (foldedMLPGrad σ σ' dℓ S θ)).W2 := by
    funext j b
    dsimp only [foldedMLPGrad, foldedGaugeAct]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ y : ZMod q, dℓ (foldedLogits σ (foldedGaugeAct π_in π_out θ)
        (relabelFoldedDataset π_in π_out S i).1)
        (relabelFoldedDataset π_in π_out S i).2 y * (foldedGaugeAct π_in π_out θ).U y j) *
        σ' (foldedPreAct (foldedGaugeAct π_in π_out θ)
          (relabelFoldedDataset π_in π_out S i).1 j) *
        oneHot (relabelFoldedDataset π_in π_out S i).1.2 b = _
    rw [hdelta i j, hpre i j]
    dsimp only [relabelFoldedDataset]
    rw [oneHot_perm_symm]
  have hb : (foldedMLPGrad σ σ' dℓ (relabelFoldedDataset π_in π_out S)
      (foldedGaugeAct π_in π_out θ)).b =
      (foldedGaugeAct π_in π_out (foldedMLPGrad σ σ' dℓ S θ)).b := by
    funext j
    dsimp only [foldedMLPGrad, foldedGaugeAct]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ y : ZMod q, dℓ (foldedLogits σ (foldedGaugeAct π_in π_out θ)
        (relabelFoldedDataset π_in π_out S i).1)
        (relabelFoldedDataset π_in π_out S i).2 y * (foldedGaugeAct π_in π_out θ).U y j) *
        σ' (foldedPreAct (foldedGaugeAct π_in π_out θ)
          (relabelFoldedDataset π_in π_out S i).1 j) = _
    rw [hdelta i j, hpre i j]
  have hU : (foldedMLPGrad σ σ' dℓ (relabelFoldedDataset π_in π_out S)
      (foldedGaugeAct π_in π_out θ)).U =
      (foldedGaugeAct π_in π_out (foldedMLPGrad σ σ' dℓ S θ)).U := by
    funext y j
    dsimp only [foldedMLPGrad, foldedGaugeAct]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change dℓ (foldedLogits σ (foldedGaugeAct π_in π_out θ)
        (relabelFoldedDataset π_in π_out S i).1)
        (relabelFoldedDataset π_in π_out S i).2 y *
        foldedHidden σ (foldedGaugeAct π_in π_out θ)
          (relabelFoldedDataset π_in π_out S i).1 j = _
    rw [hlog i]
    dsimp only [relabelFoldedDataset]
    have hy : dℓ (fun y' => foldedLogits σ θ (S i).1 (π_out.symm y')) (π_out (S i).2) y =
        dℓ (foldedLogits σ θ (S i).1) (S i).2 (π_out.symm y) := by
      have h := hdℓ π_out (foldedLogits σ θ (S i).1) (S i).2 (π_out.symm y)
      simpa using h
    rw [hy]
    unfold foldedHidden
    change _ * σ (foldedPreAct (foldedGaugeAct π_in π_out θ)
      (relabelFoldedDataset π_in π_out S i).1 j) = _
    rw [hpre i j]
  have hext : ∀ (A B : FoldedOneHotMLP p q m),
      A.W1 = B.W1 → A.W2 = B.W2 → A.b = B.b → A.U = B.U → A = B := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl rfl rfl
    rfl
  exact hext _ _ hW1 hW2 hb hU

/-- Weight-decayed SGD step on `FoldedOneHotMLP`. -/
def foldedGDStep (η wd : ℝ) (g θ : FoldedOneHotMLP p q m) : FoldedOneHotMLP p q m where
  W1 := fun j i => (1 - η * wd) * θ.W1 j i - η * g.W1 j i
  W2 := fun j i => (1 - η * wd) * θ.W2 j i - η * g.W2 j i
  b := fun j => (1 - η * wd) * θ.b j - η * g.b j
  U := fun y j => (1 - η * wd) * θ.U y j - η * g.U y j

/-- `t`-step GD trajectory on `FoldedOneHotMLP`. -/
def foldedGDTrajectory {n : ℕ} (η wd : ℝ) (σ σ' : ℝ → ℝ)
    (dℓ : (ZMod q → ℝ) → ZMod q → ZMod q → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod q) (θ₀ : FoldedOneHotMLP p q m) :
    ℕ → FoldedOneHotMLP p q m
  | 0 => θ₀
  | t + 1 =>
    let θt := foldedGDTrajectory η wd σ σ' dℓ S θ₀ t
    foldedGDStep η wd (foldedMLPGrad σ σ' dℓ S θt) θt

/-- Momentum-SGD state on `FoldedOneHotMLP`. -/
structure FoldedMomentumState (p q m : ℕ) [NeZero p] [NeZero q] where
  params : FoldedOneHotMLP p q m
  vel : FoldedOneHotMLP p q m

/-- Gauge action lifted to Task-2 Momentum-SGD states. -/
def foldedGaugeActMomentum (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (st : FoldedMomentumState p q m) : FoldedMomentumState p q m where
  params := foldedGaugeAct π_in π_out st.params
  vel := foldedGaugeAct π_in π_out st.vel

/-- One Momentum-SGD step on `FoldedOneHotMLP`. -/
def foldedMomentumStep (η β wd : ℝ) (g : FoldedOneHotMLP p q m)
    (st : FoldedMomentumState p q m) : FoldedMomentumState p q m where
  params :=
    { W1 := fun j i => (1 - η * wd) * st.params.W1 j i - η * (β * st.vel.W1 j i + g.W1 j i)
      W2 := fun j i => (1 - η * wd) * st.params.W2 j i - η * (β * st.vel.W2 j i + g.W2 j i)
      b := fun j => (1 - η * wd) * st.params.b j - η * (β * st.vel.b j + g.b j)
      U := fun y j => (1 - η * wd) * st.params.U y j - η * (β * st.vel.U y j + g.U y j) }
  vel :=
    { W1 := fun j i => β * st.vel.W1 j i + g.W1 j i
      W2 := fun j i => β * st.vel.W2 j i + g.W2 j i
      b := fun j => β * st.vel.b j + g.b j
      U := fun y j => β * st.vel.U y j + g.U y j }

/-- `t`-step Momentum-SGD trajectory on `FoldedOneHotMLP`. -/
def foldedMomentumTrajectory {n : ℕ} (η β wd : ℝ) (σ σ' : ℝ → ℝ)
    (dℓ : (ZMod q → ℝ) → ZMod q → ZMod q → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod q) (st₀ : FoldedMomentumState p q m) :
    ℕ → FoldedMomentumState p q m
  | 0 => st₀
  | t + 1 =>
    let st := foldedMomentumTrajectory η β wd σ σ' dℓ S st₀ t
    foldedMomentumStep η β wd (foldedMLPGrad σ σ' dℓ S st.params) st

/-- Adam / AdamW optimizer state on `FoldedOneHotMLP`. -/
structure FoldedAdamWState (p q m : ℕ) [NeZero p] [NeZero q] where
  params : FoldedOneHotMLP p q m
  m1 : FoldedOneHotMLP p q m
  v2 : FoldedOneHotMLP p q m
  step : ℕ

/-- Gauge action lifted to Task-2 Adam/AdamW states. -/
def foldedGaugeActAdamW (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (st : FoldedAdamWState p q m) : FoldedAdamWState p q m where
  params := foldedGaugeAct π_in π_out st.params
  m1 := foldedGaugeAct π_in π_out st.m1
  v2 := foldedGaugeAct π_in π_out st.v2
  step := st.step

/-- One AdamW step on `FoldedOneHotMLP`. -/
def foldedAdamWStep (η wd β₁ β₂ ε : ℝ) (g : FoldedOneHotMLP p q m)
    (st : FoldedAdamWState p q m) : FoldedAdamWState p q m where
  params :=
    { W1 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W1 j i) (st.m1.W1 j i) (st.v2.W1 j i) (g.W1 j i)).1
      W2 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W2 j i) (st.m1.W2 j i) (st.v2.W2 j i) (g.W2 j i)).1
      b := fun j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.b j) (st.m1.b j) (st.v2.b j) (g.b j)).1
      U := fun y j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.U y j) (st.m1.U y j) (st.v2.U y j) (g.U y j)).1 }
  m1 :=
    { W1 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W1 j i) (st.m1.W1 j i) (st.v2.W1 j i) (g.W1 j i)).2.1
      W2 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W2 j i) (st.m1.W2 j i) (st.v2.W2 j i) (g.W2 j i)).2.1
      b := fun j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.b j) (st.m1.b j) (st.v2.b j) (g.b j)).2.1
      U := fun y j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.U y j) (st.m1.U y j) (st.v2.U y j) (g.U y j)).2.1 }
  v2 :=
    { W1 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W1 j i) (st.m1.W1 j i) (st.v2.W1 j i) (g.W1 j i)).2.2
      W2 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W2 j i) (st.m1.W2 j i) (st.v2.W2 j i) (g.W2 j i)).2.2
      b := fun j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.b j) (st.m1.b j) (st.v2.b j) (g.b j)).2.2
      U := fun y j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.U y j) (st.m1.U y j) (st.v2.U y j) (g.U y j)).2.2 }
  step := st.step + 1

/-- One Adam step (zero weight decay) on `FoldedOneHotMLP`. -/
def foldedAdamStep (η β₁ β₂ ε : ℝ) (g : FoldedOneHotMLP p q m)
    (st : FoldedAdamWState p q m) : FoldedAdamWState p q m :=
  foldedAdamWStep η 0 β₁ β₂ ε g st

/-- `t`-step AdamW trajectory on `FoldedOneHotMLP`. -/
def foldedAdamWTrajectory {n : ℕ} (η wd β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    (dℓ : (ZMod q → ℝ) → ZMod q → ZMod q → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod q) (st₀ : FoldedAdamWState p q m) :
    ℕ → FoldedAdamWState p q m
  | 0 => st₀
  | t + 1 =>
    let st := foldedAdamWTrajectory η wd β₁ β₂ ε σ σ' dℓ S st₀ t
    foldedAdamWStep η wd β₁ β₂ ε (foldedMLPGrad σ σ' dℓ S st.params) st

/-- `t`-step Adam trajectory on `FoldedOneHotMLP`. -/
def foldedAdamTrajectory {n : ℕ} (η β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    (dℓ : (ZMod q → ℝ) → ZMod q → ZMod q → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod q) (st₀ : FoldedAdamWState p q m) :
    ℕ → FoldedAdamWState p q m :=
  foldedAdamWTrajectory η 0 β₁ β₂ ε σ σ' dℓ S st₀

/-- **All-4-Optimizer Task-2 `(π_in, π_out)`-Gauge Equivariance:** SGD, Momentum-SGD, Adam, and
AdamW all commute identically with `foldedGaugeAct π_in π_out` at every step `t : ℕ`. -/
theorem folded_all_four_optimizers_gauge_equivariant {n : ℕ}
    (η β wd β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    {dℓ : (ZMod q → ℝ) → ZMod q → ZMod q → ℝ} (hdℓ : PermEquivariantLossGrad dℓ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (S : Fin n → (ZMod p × ZMod p) × ZMod q)
    (θ₀ : FoldedOneHotMLP p q m) (mst₀ : FoldedMomentumState p q m)
    (ast₀ : FoldedAdamWState p q m) (t : ℕ) :
    foldedGDTrajectory η wd σ σ' dℓ (relabelFoldedDataset π_in π_out S)
        (foldedGaugeAct π_in π_out θ₀) t =
      foldedGaugeAct π_in π_out (foldedGDTrajectory η wd σ σ' dℓ S θ₀ t) ∧
    foldedMomentumTrajectory η β wd σ σ' dℓ (relabelFoldedDataset π_in π_out S)
        (foldedGaugeActMomentum π_in π_out mst₀) t =
      foldedGaugeActMomentum π_in π_out (foldedMomentumTrajectory η β wd σ σ' dℓ S mst₀ t) ∧
    foldedAdamTrajectory η β₁ β₂ ε σ σ' dℓ (relabelFoldedDataset π_in π_out S)
        (foldedGaugeActAdamW π_in π_out ast₀) t =
      foldedGaugeActAdamW π_in π_out (foldedAdamTrajectory η β₁ β₂ ε σ σ' dℓ S ast₀ t) ∧
    foldedAdamWTrajectory η wd β₁ β₂ ε σ σ' dℓ (relabelFoldedDataset π_in π_out S)
        (foldedGaugeActAdamW π_in π_out ast₀) t =
      foldedGaugeActAdamW π_in π_out (foldedAdamWTrajectory η wd β₁ β₂ ε σ σ' dℓ S ast₀ t) := by
  have hgd : ∀ k : ℕ,
      foldedGDTrajectory η wd σ σ' dℓ (relabelFoldedDataset π_in π_out S)
          (foldedGaugeAct π_in π_out θ₀) k =
        foldedGaugeAct π_in π_out (foldedGDTrajectory η wd σ σ' dℓ S θ₀ k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [foldedGDTrajectory, ih]
      rw [foldedMLPGrad_gaugeAct σ σ' hdℓ π_in π_out S]
      rfl
  have hmom : ∀ k : ℕ,
      foldedMomentumTrajectory η β wd σ σ' dℓ (relabelFoldedDataset π_in π_out S)
          (foldedGaugeActMomentum π_in π_out mst₀) k =
        foldedGaugeActMomentum π_in π_out (foldedMomentumTrajectory η β wd σ σ' dℓ S mst₀ k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [foldedMomentumTrajectory, ih]
      change foldedMomentumStep η β wd
          (foldedMLPGrad σ σ' dℓ (relabelFoldedDataset π_in π_out S)
            (foldedGaugeAct π_in π_out (foldedMomentumTrajectory η β wd σ σ' dℓ S mst₀ k).params))
          (foldedGaugeActMomentum π_in π_out (foldedMomentumTrajectory η β wd σ σ' dℓ S mst₀ k)) = _
      rw [foldedMLPGrad_gaugeAct σ σ' hdℓ π_in π_out S]
      rfl
  have hadamW : ∀ (wd' : ℝ) (k : ℕ),
      foldedAdamWTrajectory η wd' β₁ β₂ ε σ σ' dℓ (relabelFoldedDataset π_in π_out S)
          (foldedGaugeActAdamW π_in π_out ast₀) k =
        foldedGaugeActAdamW π_in π_out (foldedAdamWTrajectory η wd' β₁ β₂ ε σ σ' dℓ S ast₀ k) := by
    intro wd' k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [foldedAdamWTrajectory, ih]
      change foldedAdamWStep η wd' β₁ β₂ ε
          (foldedMLPGrad σ σ' dℓ (relabelFoldedDataset π_in π_out S)
            (foldedGaugeAct π_in π_out
              (foldedAdamWTrajectory η wd' β₁ β₂ ε σ σ' dℓ S ast₀ k).params))
          (foldedGaugeActAdamW π_in π_out
            (foldedAdamWTrajectory η wd' β₁ β₂ ε σ σ' dℓ S ast₀ k)) = _
      rw [foldedMLPGrad_gaugeAct σ σ' hdℓ π_in π_out S]
      rfl
  exact ⟨hgd t, hmom t, hadamW 0 t, hadamW wd t⟩

end DerivativesAndOptimizers

/-! ## Section 2: Min-`L₂` Fourier Implicit Bias vs. Memorization & NTK / Lazy-Init Failure -/

section ImplicitBiasAndNTKFailure

variable {p q : ℕ} [NeZero p] [NeZero q]

/-! ### 2A. Exact `L₂` Norm Separation: Fourier Circuit vs. Memorizing Lookup Table (Task 1 & 2) -/

/-- Squared `L₂` parameter norm of a bias-free quadratic MLP `QuadMLP p m`. -/
def quadL2NormSq {m : ℕ} (θ : QuadMLP p m) : ℝ :=
  (∑ j : Fin m, ∑ a : ZMod p, (θ.W1 j a) ^ 2) +
  (∑ j : Fin m, ∑ b : ZMod p, (θ.W2 j b) ^ 2) +
  (∑ c : ZMod p, ∑ j : Fin m, (θ.U c j) ^ 2)

/-- Exact squared `L₂` norm of the generalizing Fourier quadratic MLP `fourierQuadMLP π`:
`(73 / 16) * p² - (1 / 4) * p = O(p²)`. -/
theorem fourierQuadMLP_l2NormSq (π : Equiv.Perm (ZMod p)) :
    quadL2NormSq (fourierQuadMLP π) = (73 / 16 : ℝ) * (p : ℝ) ^ 2 - (1 / 4 : ℝ) * (p : ℝ) := by
  have hW1 : (∑ j : Fin (4 * p), ∑ a : ZMod p, ((fourierQuadMLP π).W1 j a) ^ 2) =
      2 * (p : ℝ) ^ 2 := by
    rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
    have hinner : ∀ k : Fin p,
        (∑ r : Fin 4, ∑ a : ZMod p,
          ((fourierQuadMLP π).W1 (quadIdxEquiv p (k, r)) a) ^ 2) = 2 * (p : ℝ) := by
      intro k
      rw [Finset.sum_comm]
      have ha : ∀ a : ZMod p,
          (∑ r : Fin 4, ((fourierQuadMLP π).W1 (quadIdxEquiv p (k, r)) a) ^ 2) = 2 := by
        intro a
        rw [Fin.sum_univ_four]
        unfold fourierQuadMLP
        simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 by rfl, true_or, or_true, ↓reduceIte,
          show ¬((1 : ℕ) = 0 ∨ (1 : ℕ) = 2) by decide,
          show ¬((3 : ℕ) = 0 ∨ (3 : ℕ) = 2) by decide]
        have hsq := Real.cos_sq_add_sin_sq (fourierAngle π k a)
        linarith
      simp_rw [ha]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hW2 : (∑ j : Fin (4 * p), ∑ b : ZMod p, ((fourierQuadMLP π).W2 j b) ^ 2) =
      2 * (p : ℝ) ^ 2 := by
    rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
    have hinner : ∀ k : Fin p,
        (∑ r : Fin 4, ∑ b : ZMod p,
          ((fourierQuadMLP π).W2 (quadIdxEquiv p (k, r)) b) ^ 2) = 2 * (p : ℝ) := by
      intro k
      rw [Finset.sum_comm]
      have hb : ∀ b : ZMod p,
          (∑ r : Fin 4, ((fourierQuadMLP π).W2 (quadIdxEquiv p (k, r)) b) ^ 2) = 2 := by
        intro b
        rw [Fin.sum_univ_four]
        unfold fourierQuadMLP
        simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 by rfl]
        have hsq := Real.cos_sq_add_sin_sq (fourierAngle π k b)
        nlinarith
      simp_rw [hb]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hS : ∀ c : ZMod p,
      (∑ k' : Fin p, (Real.cos (fourierAngle π k' c) + Real.sin (fourierAngle π k' c))) =
        if c = π 0 then (p : ℝ) else 0 := by
    intro c
    rw [Finset.sum_add_distrib, sum_cos_fourierAngle_freq, sum_sin_fourierAngle_freq, add_zero]
  have hU : (∑ c : ZMod p, ∑ j : Fin (4 * p), ((fourierQuadMLP π).U c j) ^ 2) =
      (9 / 16 : ℝ) * (p : ℝ) ^ 2 - (1 / 4 : ℝ) * (p : ℝ) := by
    have hc_sum : ∀ c : ZMod p,
        (∑ j : Fin (4 * p), ((fourierQuadMLP π).U c j) ^ 2) =
          (1 / 2 : ℝ) * (p : ℝ) +
            (if c = π 0 then (p : ℝ) ^ 2 / 16 - (p : ℝ) / 4 else 0) := by
      intro c
      rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
      have hk_sum : ∀ k : Fin p,
          (∑ r : Fin 4, ((fourierQuadMLP π).U c (quadIdxEquiv p (k, r))) ^ 2) =
            (1 / 2 : ℝ) +
              (if k.val = 0 ∧ c = π 0 then (p : ℝ) ^ 2 / 16 - (p : ℝ) / 4 else 0) := by
        intro k
        rw [Fin.sum_univ_four]
        have hUval : ∀ r : Fin 4,
            (fourierQuadMLP π).U c (quadIdxEquiv p (k, r)) =
              (if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
               else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)) -
              (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * (if c = π 0 then (p : ℝ) else 0)
               else 0) := by
          intro r
          unfold fourierQuadMLP
          simp only [Equiv.symm_apply_apply, hS c]
        rw [hUval 0, hUval 1, hUval 2, hUval 3]
        have hsq := Real.cos_sq_add_sin_sq (fourierAngle π k c)
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩ := Fin.ext hk0
          have hcos0 : Real.cos (fourierAngle π k c) = 1 := by
            rw [hk_eq, fourierAngle_freq_zero, Real.cos_zero]
          have hsin0 : Real.sin (fourierAngle π k c) = 0 := by
            rw [hk_eq, fourierAngle_freq_zero, Real.sin_zero]
          rw [hcos0, hsin0]
          by_cases hc0 : c = π 0
          · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
              hk0, hc0, and_self, and_false, ↓reduceIte, sub_zero,
              show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
              show ¬((2 : ℕ) < 2) by decide, show ¬((3 : ℕ) < 2) by decide,
              show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide]
            ring
          · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
              hk0, hc0, and_self, and_false, ↓reduceIte, sub_zero, mul_zero,
              show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
              show ¬((2 : ℕ) < 2) by decide, show ¬((3 : ℕ) < 2) by decide,
              show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide]
            ring
        · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
            hk0, false_and, ↓reduceIte, sub_zero, add_zero,
            show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
            show ¬((2 : ℕ) < 2) by decide, show ¬((3 : ℕ) < 2) by decide]
          nlinarith
      simp_rw [hk_sum, Finset.sum_add_distrib]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcorr :
          (∑ k : Fin p, if k.val = 0 ∧ c = π 0 then (p : ℝ) ^ 2 / 16 - (p : ℝ) / 4 else 0) =
            if c = π 0 then (p : ℝ) ^ 2 / 16 - (p : ℝ) / 4 else 0 := by
        let k0 : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
        have hpt : ∀ k : Fin p,
            (if k.val = 0 ∧ c = π 0 then (p : ℝ) ^ 2 / 16 - (p : ℝ) / 4 else 0) =
              if k = k0 then (if c = π 0 then (p : ℝ) ^ 2 / 16 - (p : ℝ) / 4 else 0) else 0 := by
          intro k
          by_cases hk : k = k0
          · subst hk; simp [k0]
          · have hne : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
            simp [hk, hne]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hcorr]
      ring
    simp_rw [hc_sum, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  unfold quadL2NormSq
  rw [hW1, hW2, hU]
  ring

/-- Memorizing lookup-table 2-layer ReLU `OneHotMLP` of width `p * p` (one neuron per input pair
`(a₀, b₀)`) achieving exact indicator logits `if c = relabelTarget π (a, b) then p else 0`
(identical margin `p` to `fourierQuadMLP π`). -/
def lookupMemorizationMLP (π : Equiv.Perm (ZMod p)) : OneHotMLP p (p * p) where
  W1 j a := if a = ((zmodPairEquiv p).symm j).1 then 1 else 0
  W2 j b := if b = ((zmodPairEquiv p).symm j).2 then 1 else 0
  b _ := -1
  U c j := if c = relabelTarget π ((zmodPairEquiv p).symm j) then (p : ℝ) else 0

/-- `lookupMemorizationMLP π` achieves exact indicator logits `p * 1_{c = relabelTarget π (a, b)}`
under ReLU activation `u ↦ max u 0`. -/
theorem lookupMemorizationMLP_exact_logits (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    logits (fun u => max u 0) (lookupMemorizationMLP π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  unfold logits
  rw [← Equiv.sum_comp (zmodPairEquiv p)]
  have hpt : ∀ ab : ZMod p × ZMod p,
      (lookupMemorizationMLP π).U c (zmodPairEquiv p ab) *
        hidden (fun u => max u 0) (lookupMemorizationMLP π) (a, b) (zmodPairEquiv p ab) =
      if ab = (a, b) then (if c = relabelTarget π (a, b) then (p : ℝ) else 0) else 0 := by
    intro ab
    rw [hidden_eq]
    simp only [lookupMemorizationMLP, Equiv.symm_apply_apply]
    rcases ab with ⟨a₀, b₀⟩
    by_cases ha : a = a₀
    · by_cases hb : b = b₀
      · subst ha; subst hb
        simp
      · have hb' : b₀ ≠ b := Ne.symm hb
        simp [ha, hb, hb']
    · have ha' : a₀ ≠ a := Ne.symm ha
      by_cases hb : b = b₀
      · simp [ha, hb, ha']
      · simp only [ha, hb, ha', Prod.mk.injEq, false_and, ↓reduceIte]
        have hmax : max ((0 : ℝ) + 0 + -1) 0 = 0 := by norm_num
        rw [hmax, mul_zero]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact squared `L₂` norm of `lookupMemorizationMLP π`: `p⁴ + 3 p²`. -/
theorem lookupMemorizationMLP_l2NormSq (π : Equiv.Perm (ZMod p)) :
    l2NormSq (lookupMemorizationMLP π) = (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 2 := by
  unfold l2NormSq
  have hW1 : (∑ j : Fin (p * p), ∑ a : ZMod p, ((lookupMemorizationMLP π).W1 j a) ^ 2) =
      (p : ℝ) ^ 2 := by
    have hinner : ∀ j : Fin (p * p),
        (∑ a : ZMod p, ((lookupMemorizationMLP π).W1 j a) ^ 2) = 1 := by
      intro j
      have hpt : ∀ a : ZMod p,
          ((lookupMemorizationMLP π).W1 j a) ^ 2 =
            if a = ((zmodPairEquiv p).symm j).1 then (1 : ℝ) else 0 := by
        intro a
        unfold lookupMemorizationMLP
        by_cases h : a = ((zmodPairEquiv p).symm j).1 <;> simp [h]
      simp_rw [hpt]
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hW2 : (∑ j : Fin (p * p), ∑ b : ZMod p, ((lookupMemorizationMLP π).W2 j b) ^ 2) =
      (p : ℝ) ^ 2 := by
    have hinner : ∀ j : Fin (p * p),
        (∑ b : ZMod p, ((lookupMemorizationMLP π).W2 j b) ^ 2) = 1 := by
      intro j
      have hpt : ∀ b : ZMod p,
          ((lookupMemorizationMLP π).W2 j b) ^ 2 =
            if b = ((zmodPairEquiv p).symm j).2 then (1 : ℝ) else 0 := by
        intro b
        unfold lookupMemorizationMLP
        by_cases h : b = ((zmodPairEquiv p).symm j).2 <;> simp [h]
      simp_rw [hpt]
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hb : (∑ j : Fin (p * p), ((lookupMemorizationMLP π).b j) ^ 2) = (p : ℝ) ^ 2 := by
    simp [lookupMemorizationMLP, sq]
  have hU : (∑ c : ZMod p, ∑ j : Fin (p * p), ((lookupMemorizationMLP π).U c j) ^ 2) =
      (p : ℝ) ^ 4 := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (p * p),
        (∑ c : ZMod p, ((lookupMemorizationMLP π).U c j) ^ 2) = (p : ℝ) ^ 2 := by
      intro j
      have hpt : ∀ c : ZMod p,
          ((lookupMemorizationMLP π).U c j) ^ 2 =
            if c = relabelTarget π ((zmodPairEquiv p).symm j) then (p : ℝ) ^ 2 else 0 := by
        intro c
        unfold lookupMemorizationMLP
        by_cases h : c = relabelTarget π ((zmodPairEquiv p).symm j) <;> simp [h]
      simp_rw [hpt]
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hW1, hW2, hb, hU]
  ring

/-- Indexing equivalence `(ZMod p × ZMod p) × Fin 3 ≃ Fin (3 * (p * p))` for the memorizing
quadratic lookup table. -/
def lookupQuadIdxEquiv (p : ℕ) [NeZero p] : (ZMod p × ZMod p) × Fin 3 ≃ Fin (3 * (p * p)) :=
  (Equiv.prodCongr (zmodPairEquiv p) (Equiv.refl (Fin 3))).trans
    { toFun := fun q => ⟨3 * q.1.val + q.2.val, by omega⟩
      invFun := fun j => (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩)
      left_inv := fun ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ => by ext <;> dsimp only <;> omega
      right_inv := fun ⟨j, hj⟩ => by ext; dsimp only; omega }

/-- Memorizing lookup-table `QuadMLP` (same bias-free quadratic architecture as `fourierQuadMLP`,
width `3 * p²`, scaled by arbitrary homogeneous scale `s ≠ 0` and margin `α`): uses polarization
`(1_{a=a₀} + 1_{b=b₀})² - 1_{a=a₀}² - 1_{b=b₀}² = 2 * 1_{(a,b)=(a₀,b₀)}`. -/
def lookupQuadMLP (π : Equiv.Perm (ZMod p)) (α s : ℝ) : QuadMLP p (3 * (p * p)) where
  W1 j a :=
    let pr := (lookupQuadIdxEquiv p).symm j
    if pr.2.val ≠ 2 ∧ a = pr.1.1 then s else 0
  W2 j b :=
    let pr := (lookupQuadIdxEquiv p).symm j
    if pr.2.val ≠ 1 ∧ b = pr.1.2 then s else 0
  U c j :=
    let pr := (lookupQuadIdxEquiv p).symm j
    if c = relabelTarget π pr.1 then
      if pr.2.val = 0 then α / (2 * s ^ 2) else -(α / (2 * s ^ 2))
    else 0

/-- For every nonzero scale `s ≠ 0`, `lookupQuadMLP π α s` produces exact indicator logits
`if c = relabelTarget π (a, b) then α else 0`. -/
theorem lookupQuadMLP_exact_logits (π : Equiv.Perm (ZMod p)) (α s : ℝ) (hs : s ≠ 0)
    (a b c : ZMod p) :
    quadLogits (lookupQuadMLP π α s) (a, b) c =
      if c = relabelTarget π (a, b) then α else 0 := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  unfold quadLogits
  rw [← Equiv.sum_comp (lookupQuadIdxEquiv p), Fintype.sum_prod_type]
  have hpt : ∀ ab : ZMod p × ZMod p,
      (∑ r : Fin 3, (lookupQuadMLP π α s).U c (lookupQuadIdxEquiv p (ab, r)) *
        quadHidden (lookupQuadMLP π α s) (a, b) (lookupQuadIdxEquiv p (ab, r))) =
      if ab = (a, b) then (if c = relabelTarget π (a, b) then α else 0) else 0 := by
    intro ab
    rw [Fin.sum_univ_three]
    unfold quadHidden lookupQuadMLP
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide]
    rcases ab with ⟨a₀, b₀⟩
    by_cases ha : a = a₀
    · by_cases hb : b = b₀
      · subst ha; subst hb
        by_cases hc : c = relabelTarget π (a, b)
        · simp only [hc, ↓reduceIte]
          norm_num
          field_simp [hs2]
          ring
        · simp [hc]
      · have hb' : b₀ ≠ b := Ne.symm hb
        by_cases hc : c = relabelTarget π (a₀, b₀)
        · simp only [ha, hb, hb', hc, Prod.mk.injEq, and_false, ↓reduceIte]
          norm_num
        · simp [ha, hb, hb', hc]
    · have ha' : a₀ ≠ a := Ne.symm ha
      by_cases hb : b = b₀
      · by_cases hc : c = relabelTarget π (a₀, b₀)
        · simp only [ha, hb, ha', hc, Prod.mk.injEq, false_and, ↓reduceIte]
          norm_num
        · simp [ha, hb, ha', hc]
      · by_cases hc : c = relabelTarget π (a₀, b₀) <;> simp [ha, hb, ha', hc]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact squared `L₂` norm of `lookupQuadMLP π α s`:
`4 * p² * s² + (3 / 4) * p² * (α² / s⁴)`. -/
theorem lookupQuadMLP_l2NormSq (π : Equiv.Perm (ZMod p)) (α s : ℝ) :
    quadL2NormSq (lookupQuadMLP π α s) =
      4 * (p : ℝ) ^ 2 * s ^ 2 + (3 / 4 : ℝ) * (p : ℝ) ^ 2 * (α / s ^ 2) ^ 2 := by
  have hW1 : (∑ j : Fin (3 * (p * p)), ∑ a : ZMod p, ((lookupQuadMLP π α s).W1 j a) ^ 2) =
      2 * (p : ℝ) ^ 2 * s ^ 2 := by
    rw [← Equiv.sum_comp (lookupQuadIdxEquiv p), Fintype.sum_prod_type]
    have hpair : ∀ ab : ZMod p × ZMod p,
        (∑ r : Fin 3, ∑ a : ZMod p,
          ((lookupQuadMLP π α s).W1 (lookupQuadIdxEquiv p (ab, r)) a) ^ 2) = 2 * s ^ 2 := by
      intro ab
      rw [Fin.sum_univ_three]
      have h0 : (∑ a : ZMod p, ((lookupQuadMLP π α s).W1 (lookupQuadIdxEquiv p (ab, 0)) a) ^ 2) =
          s ^ 2 := by
        have hpt : ∀ a : ZMod p,
            ((lookupQuadMLP π α s).W1 (lookupQuadIdxEquiv p (ab, 0)) a) ^ 2 =
              if a = ab.1 then s ^ 2 else 0 := by
          intro a
          unfold lookupQuadMLP
          simp only [Equiv.symm_apply_apply, Fin.val_zero]
          by_cases h : a = ab.1 <;> simp [h]
        simp_rw [hpt]; simp
      have h1 : (∑ a : ZMod p, ((lookupQuadMLP π α s).W1 (lookupQuadIdxEquiv p (ab, 1)) a) ^ 2) =
          s ^ 2 := by
        have hpt : ∀ a : ZMod p,
            ((lookupQuadMLP π α s).W1 (lookupQuadIdxEquiv p (ab, 1)) a) ^ 2 =
              if a = ab.1 then s ^ 2 else 0 := by
          intro a
          unfold lookupQuadMLP
          simp only [Equiv.symm_apply_apply, Fin.val_one]
          by_cases h : a = ab.1 <;> simp [h]
        simp_rw [hpt]; simp
      have h2 : (∑ a : ZMod p, ((lookupQuadMLP π α s).W1 (lookupQuadIdxEquiv p (ab, 2)) a) ^ 2) =
          0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [lookupQuadMLP]
      rw [h0, h1, h2]
      ring
    simp_rw [hpair]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hW2 : (∑ j : Fin (3 * (p * p)), ∑ b : ZMod p, ((lookupQuadMLP π α s).W2 j b) ^ 2) =
      2 * (p : ℝ) ^ 2 * s ^ 2 := by
    rw [← Equiv.sum_comp (lookupQuadIdxEquiv p), Fintype.sum_prod_type]
    have hpair : ∀ ab : ZMod p × ZMod p,
        (∑ r : Fin 3, ∑ b : ZMod p,
          ((lookupQuadMLP π α s).W2 (lookupQuadIdxEquiv p (ab, r)) b) ^ 2) = 2 * s ^ 2 := by
      intro ab
      rw [Fin.sum_univ_three]
      have h0 : (∑ b : ZMod p, ((lookupQuadMLP π α s).W2 (lookupQuadIdxEquiv p (ab, 0)) b) ^ 2) =
          s ^ 2 := by
        have hpt : ∀ b : ZMod p,
            ((lookupQuadMLP π α s).W2 (lookupQuadIdxEquiv p (ab, 0)) b) ^ 2 =
              if b = ab.2 then s ^ 2 else 0 := by
          intro b
          unfold lookupQuadMLP
          simp only [Equiv.symm_apply_apply, Fin.val_zero]
          by_cases h : b = ab.2 <;> simp [h]
        simp_rw [hpt]; simp
      have h1 : (∑ b : ZMod p, ((lookupQuadMLP π α s).W2 (lookupQuadIdxEquiv p (ab, 1)) b) ^ 2) =
          0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [lookupQuadMLP]
      have h2 : (∑ b : ZMod p, ((lookupQuadMLP π α s).W2 (lookupQuadIdxEquiv p (ab, 2)) b) ^ 2) =
          s ^ 2 := by
        have hpt : ∀ b : ZMod p,
            ((lookupQuadMLP π α s).W2 (lookupQuadIdxEquiv p (ab, 2)) b) ^ 2 =
              if b = ab.2 then s ^ 2 else 0 := by
          intro b
          unfold lookupQuadMLP
          simp only [Equiv.symm_apply_apply, Fin.val_two]
          by_cases h : b = ab.2 <;> simp [h]
        simp_rw [hpt]; simp
      rw [h0, h1, h2]
      ring
    simp_rw [hpair]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hU : (∑ c : ZMod p, ∑ j : Fin (3 * (p * p)), ((lookupQuadMLP π α s).U c j) ^ 2) =
      (3 / 4 : ℝ) * (p : ℝ) ^ 2 * (α / s ^ 2) ^ 2 := by
    rw [Finset.sum_comm, ← Equiv.sum_comp (lookupQuadIdxEquiv p), Fintype.sum_prod_type]
    have hpair : ∀ ab : ZMod p × ZMod p,
        (∑ r : Fin 3, ∑ c : ZMod p,
          ((lookupQuadMLP π α s).U c (lookupQuadIdxEquiv p (ab, r))) ^ 2) =
        (3 / 4 : ℝ) * (α / s ^ 2) ^ 2 := by
      intro ab
      have hr : ∀ r : Fin 3,
          (∑ c : ZMod p, ((lookupQuadMLP π α s).U c (lookupQuadIdxEquiv p (ab, r))) ^ 2) =
            (1 / 4 : ℝ) * (α / s ^ 2) ^ 2 := by
        intro r
        have hpt : ∀ c : ZMod p,
            ((lookupQuadMLP π α s).U c (lookupQuadIdxEquiv p (ab, r))) ^ 2 =
              if c = relabelTarget π ab then (1 / 4 : ℝ) * (α / s ^ 2) ^ 2 else 0 := by
          intro c
          unfold lookupQuadMLP
          simp only [Equiv.symm_apply_apply]
          by_cases hc : c = relabelTarget π ab
          · by_cases hr0 : r.val = 0 <;> simp [hc, hr0] <;> ring
          · simp [hc]
        simp_rw [hpt]; simp
      simp_rw [hr]
      rw [Fin.sum_univ_three]
      ring
    simp_rw [hpair]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  unfold quadL2NormSq
  rw [hW1, hW2, hU]
  ring

/-- **Task-1 Min-`L₂` Fourier Implicit Bias Separation (`O(p²)` vs `Ω(p⁴)`):** for EVERY `p ≥ 2`
(in particular all `p ≥ 5`) and every token permutation `π`, `fourierQuadMLP π` achieves the EXACT
same indicator logits `p * 1_{c = relabelTarget π (a, b)}` with strictly smaller squared `L₂`
weight-decay norm than BOTH `lookupMemorizationMLP π` (`p⁴ + 3 p²`) and `lookupQuadMLP π p 1`
(`(3/4) p⁴ + 4 p²`). -/
theorem fourier_l2NormSq_lt_lookup_l2NormSq (hp : 2 ≤ p) (π : Equiv.Perm (ZMod p)) :
    quadL2NormSq (fourierQuadMLP π) < l2NormSq (lookupMemorizationMLP π) ∧
    quadL2NormSq (fourierQuadMLP π) < quadL2NormSq (lookupQuadMLP π (p : ℝ) 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [fourierQuadMLP_l2NormSq, lookupMemorizationMLP_l2NormSq, lookupQuadMLP_l2NormSq]
  constructor
  · nlinarith [sq_nonneg ((p : ℝ) - 2)]
  · norm_num
    nlinarith [sq_nonneg ((p : ℝ) - 2)]

/-- Unit-margin (exact `oneHot`) rescaled `fourierQuadMLP` with embedding scale `1 / 2` and readout
scale `4 / p`: realizes exact one-hot logits with `L₂² = p² + 9 - 4 / p`. -/
def unitMarginFourierQuadMLP (π : Equiv.Perm (ZMod p)) : QuadMLP p (4 * p) where
  W1 j a := (1 / 2 : ℝ) * (fourierQuadMLP π).W1 j a
  W2 j b := (1 / 2 : ℝ) * (fourierQuadMLP π).W2 j b
  U c j := (4 / (p : ℝ)) * (fourierQuadMLP π).U c j

theorem unitMarginFourierQuadMLP_exact_oneHot (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    quadLogits (unitMarginFourierQuadMLP π) (a, b) c = oneHot (relabelTarget π (a, b)) c := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hscale : quadLogits (unitMarginFourierQuadMLP π) (a, b) c =
      (1 / (p : ℝ)) * quadLogits (fourierQuadMLP π) (a, b) c := by
    unfold quadLogits quadHidden unitMarginFourierQuadMLP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    field_simp [hp_ne]
    ring
  rw [hscale, quadMLP_exact_logits]
  unfold oneHot
  by_cases h : c = relabelTarget π (a, b) <;> simp [h, hp_ne]

/-- **Rescaling-Invariant Min-`L₂` Separation (Unit Margin, ALL Homogeneous Scales `s ≠ 0`):**
for EVERY `p ≥ 2` and EVERY nonzero rescaling `s ≠ 0`, `unitMarginFourierQuadMLP π` beats
`lookupQuadMLP π 1 s` in squared `L₂` norm (showing the `L₂` implicit-bias preference for the
Fourier circuit is intrinsic and CANNOT be undone by layerwise weight rescaling). -/
theorem fourier_unitMargin_l2NormSq_lt_lookup_allScales (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p)) (s : ℝ) (hs : s ≠ 0) :
    quadL2NormSq (unitMarginFourierQuadMLP π) < quadL2NormSq (lookupQuadMLP π 1 s) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hFour : quadL2NormSq (unitMarginFourierQuadMLP π) ≤ (p : ℝ) ^ 2 + 9 := by
    have hnorm := fourierQuadMLP_l2NormSq π
    unfold quadL2NormSq at hnorm ⊢
    unfold unitMarginFourierQuadMLP
    dsimp only
    have hW1 : (∑ j : Fin (4 * p), ∑ a : ZMod p, ((1 / 2 : ℝ) * (fourierQuadMLP π).W1 j a) ^ 2) =
        (1 / 4 : ℝ) * ∑ j : Fin (4 * p), ∑ a : ZMod p, ((fourierQuadMLP π).W1 j a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hW2 : (∑ j : Fin (4 * p), ∑ b : ZMod p, ((1 / 2 : ℝ) * (fourierQuadMLP π).W2 j b) ^ 2) =
        (1 / 4 : ℝ) * ∑ j : Fin (4 * p), ∑ b : ZMod p, ((fourierQuadMLP π).W2 j b) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hU : (∑ c : ZMod p, ∑ j : Fin (4 * p), ((4 / (p : ℝ)) * (fourierQuadMLP π).U c j) ^ 2) =
        (16 / (p : ℝ) ^ 2) * ∑ c : ZMod p, ∑ j : Fin (4 * p), ((fourierQuadMLP π).U c j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hW1_eq : (∑ j : Fin (4 * p), ∑ a : ZMod p, ((fourierQuadMLP π).W1 j a) ^ 2) =
        2 * (p : ℝ) ^ 2 := by
      rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
      have hinner : ∀ k : Fin p,
          (∑ r : Fin 4, ∑ a : ZMod p, ((fourierQuadMLP π).W1 (quadIdxEquiv p (k, r)) a) ^ 2) =
            2 * (p : ℝ) := by
        intro k
        rw [Finset.sum_comm]
        have ha : ∀ a : ZMod p,
            (∑ r : Fin 4, ((fourierQuadMLP π).W1 (quadIdxEquiv p (k, r)) a) ^ 2) = 2 := by
          intro a
          rw [Fin.sum_univ_four]
          unfold fourierQuadMLP
          simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 4).val = 3 by rfl, true_or, or_true, ↓reduceIte,
            show ¬((1 : ℕ) = 0 ∨ (1 : ℕ) = 2) by decide,
            show ¬((3 : ℕ) = 0 ∨ (3 : ℕ) = 2) by decide]
          linarith [Real.cos_sq_add_sin_sq (fourierAngle π k a)]
        simp_rw [ha]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hW2_eq : (∑ j : Fin (4 * p), ∑ b : ZMod p, ((fourierQuadMLP π).W2 j b) ^ 2) =
        2 * (p : ℝ) ^ 2 := by
      rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
      have hinner : ∀ k : Fin p,
          (∑ r : Fin 4, ∑ b : ZMod p, ((fourierQuadMLP π).W2 (quadIdxEquiv p (k, r)) b) ^ 2) =
            2 * (p : ℝ) := by
        intro k
        rw [Finset.sum_comm]
        have hb : ∀ b : ZMod p,
            (∑ r : Fin 4, ((fourierQuadMLP π).W2 (quadIdxEquiv p (k, r)) b) ^ 2) = 2 := by
          intro b
          rw [Fin.sum_univ_four]
          unfold fourierQuadMLP
          simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 4).val = 3 by rfl]
          nlinarith [Real.cos_sq_add_sin_sq (fourierAngle π k b)]
        simp_rw [hb]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hU_eq : (∑ c : ZMod p, ∑ j : Fin (4 * p), ((fourierQuadMLP π).U c j) ^ 2) =
        (9 / 16 : ℝ) * (p : ℝ) ^ 2 - (1 / 4 : ℝ) * (p : ℝ) := by
      linarith
    rw [hW1, hW2, hU, hW1_eq, hW2_eq, hU_eq]
    have hdiv : (16 / (p : ℝ) ^ 2) * ((9 / 16 : ℝ) * (p : ℝ) ^ 2 - (1 / 4 : ℝ) * (p : ℝ)) =
        9 - 4 / (p : ℝ) := by
      field_simp [hp_ne]
      ring
    rw [hdiv]
    have hpos : 0 < 4 / (p : ℝ) := div_pos (by norm_num) hp_pos
    linarith
  have hLook : 4 * (p : ℝ) ^ 2 < quadL2NormSq (lookupQuadMLP π 1 s) := by
    rw [lookupQuadMLP_l2NormSq]
    have hu : 4 * s ^ 2 + (3 / 4 : ℝ) * (1 / s ^ 2) ^ 2 > 4 := by
      have hpoly : 16 * (s ^ 2) ^ 3 - 16 * (s ^ 2) ^ 2 + 3 =
          16 * (s ^ 2 - 2 / 3 : ℝ) ^ 2 * (s ^ 2 + 1 / 3) + 17 / 27 := by ring
      have hpos : 0 < 16 * (s ^ 2) ^ 3 - 16 * (s ^ 2) ^ 2 + 3 := by
        rw [hpoly]
        have h1 : 0 ≤ 16 * (s ^ 2 - 2 / 3 : ℝ) ^ 2 * (s ^ 2 + 1 / 3) := by positivity
        linarith
      have h4s4 : 0 < 4 * (s ^ 2) ^ 2 := by positivity
      have hdiff : (4 * s ^ 2 + (3 / 4 : ℝ) * (1 / s ^ 2) ^ 2) - 4 =
          (16 * (s ^ 2) ^ 3 - 16 * (s ^ 2) ^ 2 + 3) / (4 * (s ^ 2) ^ 2) := by
        field_simp [ne_of_gt hs2]
        ring
      have hgt0 : 0 < (4 * s ^ 2 + (3 / 4 : ℝ) * (1 / s ^ 2) ^ 2) - 4 := by
        rw [hdiff]
        exact div_pos hpos h4s4
      linarith
    nlinarith [sq_pos_of_pos hp_pos]
  nlinarith

/-- Two-stage quadratic MLP for Task 2 (`ZMod p × ZMod p → (ZMod q → ℝ)`). -/
structure FoldedQuadMLP (p q m : ℕ) [NeZero p] [NeZero q] where
  W1 : Fin m → ZMod p → ℝ
  W2 : Fin m → ZMod p → ℝ
  U : ZMod q → Fin m → ℝ

/-- Output logits of `FoldedQuadMLP`. -/
def foldedQuadLogits {m : ℕ} (θ : FoldedQuadMLP p q m) (x : ZMod p × ZMod p) (y : ZMod q) : ℝ :=
  ∑ j : Fin m, θ.U y j * (θ.W1 j x.1 + θ.W2 j x.2) ^ 2

/-- Squared `L₂` parameter norm of `FoldedQuadMLP`. -/
def foldedQuadL2NormSq {m : ℕ} (θ : FoldedQuadMLP p q m) : ℝ :=
  (∑ j : Fin m, ∑ a : ZMod p, (θ.W1 j a) ^ 2) +
  (∑ j : Fin m, ∑ b : ZMod p, (θ.W2 j b) ^ 2) +
  (∑ y : ZMod q, ∑ j : Fin m, (θ.U y j) ^ 2)

/-- Task-2 Fourier `FoldedQuadMLP` obtained by folding `fourierQuadMLP π_in`'s readout through
`foldModMatrix p q π_in π_out` (`m = 4 * p`). -/
def foldedFourierQuadMLP (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    FoldedQuadMLP p q (4 * p) where
  W1 := (fourierQuadMLP π_in).W1
  W2 := (fourierQuadMLP π_in).W2
  U y j := ∑ c : ZMod p, foldModMatrix p q π_in π_out y c * (fourierQuadMLP π_in).U c j

/-- `foldedFourierQuadMLP π_in π_out` computes exact Task-2 indicator logits
`p * 1_{y = relabelFoldedTarget π_in π_out (a, b)}`. -/
theorem foldedFourierQuadMLP_exact_logits (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (a b : ZMod p) (y : ZMod q) :
    foldedQuadLogits (foldedFourierQuadMLP π_in π_out) (a, b) y =
      if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
        π_in π_out (a, b) then (p : ℝ) else 0 := by
  rw [← relabelFoldTarget_eq_relabelFoldedTarget, ← quadMLP_foldMod_exact π_in π_out a b y]
  unfold foldedQuadLogits foldedFourierQuadMLP foldModHead quadLogits quadHidden
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Task-2 memorizing lookup-table ReLU `FoldedOneHotMLP` (`m = p²`, margin `p`). -/
def foldedLookupMemorizationMLP (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    FoldedOneHotMLP p q (p * p) where
  W1 j a := if a = ((zmodPairEquiv p).symm j).1 then 1 else 0
  W2 j b := if b = ((zmodPairEquiv p).symm j).2 then 1 else 0
  b _ := -1
  U y j :=
    if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
      π_in π_out ((zmodPairEquiv p).symm j) then (p : ℝ) else 0

theorem foldedLookupMemorizationMLP_exact_logits
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) (y : ZMod q) :
    foldedLogits (fun u => max u 0) (foldedLookupMemorizationMLP π_in π_out) (a, b) y =
      if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
        π_in π_out (a, b) then (p : ℝ) else 0 := by
  unfold foldedLogits
  rw [← Equiv.sum_comp (zmodPairEquiv p)]
  have hpt : ∀ ab : ZMod p × ZMod p,
      (foldedLookupMemorizationMLP π_in π_out).U y (zmodPairEquiv p ab) *
        foldedHidden (fun u => max u 0) (foldedLookupMemorizationMLP π_in π_out) (a, b)
          (zmodPairEquiv p ab) =
      if ab = (a, b) then
        (if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out (a, b) then (p : ℝ) else 0)
      else 0 := by
    intro ab
    rw [foldedHidden_eq]
    simp only [foldedLookupMemorizationMLP, Equiv.symm_apply_apply]
    rcases ab with ⟨a₀, b₀⟩
    by_cases ha : a = a₀
    · by_cases hb : b = b₀
      · subst ha; subst hb; simp
      · have hb' : b₀ ≠ b := Ne.symm hb
        simp [ha, hb, hb']
    · have ha' : a₀ ≠ a := Ne.symm ha
      by_cases hb : b = b₀
      · simp [ha, hb, ha']
      · simp only [ha, hb, ha', Prod.mk.injEq, false_and, ↓reduceIte]
        have hmax : max ((0 : ℝ) + 0 + -1) 0 = 0 := by norm_num
        rw [hmax, mul_zero]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem foldedLookupMemorizationMLP_l2NormSq
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    foldedL2NormSq (foldedLookupMemorizationMLP π_in π_out) = (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 2 := by
  unfold foldedL2NormSq
  have hW1 : (∑ j : Fin (p * p), ∑ a : ZMod p, ((foldedLookupMemorizationMLP π_in π_out).W1 j a) ^ 2) =
      (p : ℝ) ^ 2 := by
    have hinner : ∀ j : Fin (p * p),
        (∑ a : ZMod p, ((foldedLookupMemorizationMLP π_in π_out).W1 j a) ^ 2) = 1 := by
      intro j
      have hpt : ∀ a : ZMod p,
          ((foldedLookupMemorizationMLP π_in π_out).W1 j a) ^ 2 =
            if a = ((zmodPairEquiv p).symm j).1 then (1 : ℝ) else 0 := by
        intro a
        unfold foldedLookupMemorizationMLP
        by_cases h : a = ((zmodPairEquiv p).symm j).1 <;> simp [h]
      simp_rw [hpt]; simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hW2 : (∑ j : Fin (p * p), ∑ b : ZMod p, ((foldedLookupMemorizationMLP π_in π_out).W2 j b) ^ 2) =
      (p : ℝ) ^ 2 := by
    have hinner : ∀ j : Fin (p * p),
        (∑ b : ZMod p, ((foldedLookupMemorizationMLP π_in π_out).W2 j b) ^ 2) = 1 := by
      intro j
      have hpt : ∀ b : ZMod p,
          ((foldedLookupMemorizationMLP π_in π_out).W2 j b) ^ 2 =
            if b = ((zmodPairEquiv p).symm j).2 then (1 : ℝ) else 0 := by
        intro b
        unfold foldedLookupMemorizationMLP
        by_cases h : b = ((zmodPairEquiv p).symm j).2 <;> simp [h]
      simp_rw [hpt]; simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hb : (∑ j : Fin (p * p), ((foldedLookupMemorizationMLP π_in π_out).b j) ^ 2) = (p : ℝ) ^ 2 := by
    simp [foldedLookupMemorizationMLP, sq]
  have hU : (∑ y : ZMod q, ∑ j : Fin (p * p), ((foldedLookupMemorizationMLP π_in π_out).U y j) ^ 2) =
      (p : ℝ) ^ 4 := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (p * p),
        (∑ y : ZMod q, ((foldedLookupMemorizationMLP π_in π_out).U y j) ^ 2) = (p : ℝ) ^ 2 := by
      intro j
      have hpt : ∀ y : ZMod q,
          ((foldedLookupMemorizationMLP π_in π_out).U y j) ^ 2 =
            if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out ((zmodPairEquiv p).symm j) then (p : ℝ) ^ 2 else 0 := by
        intro y
        unfold foldedLookupMemorizationMLP
        by_cases h : y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out ((zmodPairEquiv p).symm j) <;> simp [h]
      simp_rw [hpt]; simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hW1, hW2, hb, hU]
  ring

/-- **Task-2 Min-`L₂` Fourier Implicit Bias Separation (`O(p³)` vs `Ω(p⁴)`):** for EVERY `p ≥ 2`,
every `q ≥ 1`, and every `(π_in, π_out)`, `foldedFourierQuadMLP π_in π_out` achieves exact margin `p`
with strictly smaller `L₂²` norm than `foldedLookupMemorizationMLP π_in π_out` (`p⁴ + 3 p²`). -/
theorem folded_fourier_l2NormSq_lt_lookup_l2NormSq (hp : 2 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    foldedQuadL2NormSq (foldedFourierQuadMLP π_in π_out) <
      foldedL2NormSq (foldedLookupMemorizationMLP π_in π_out) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hFourNorm := fourierQuadMLP_l2NormSq π_in
  have hU_bound :
      (∑ y : ZMod q, ∑ j : Fin (4 * p), ((foldedFourierQuadMLP π_in π_out).U y j) ^ 2) ≤
        (p : ℝ) * ∑ c : ZMod p, ∑ j : Fin (4 * p), ((fourierQuadMLP π_in).U c j) ^ 2 := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcs : ∀ y : ZMod q,
        ((foldedFourierQuadMLP π_in π_out).U y j) ^ 2 ≤
          (p : ℝ) * ∑ c : ZMod p,
            foldModMatrix p q π_in π_out y c * ((fourierQuadMLP π_in).U c j) ^ 2 := by
      intro y
      unfold foldedFourierQuadMLP
      dsimp only
      let f : ZMod p → ℝ := fun c => foldModMatrix p q π_in π_out y c * (fourierQuadMLP π_in).U c j
      have hsq : (∑ c : ZMod p, f c) ^ 2 ≤ (p : ℝ) * ∑ c : ZMod p, (f c) ^ 2 := by
        have hnn : 0 ≤ ∑ c₁ : ZMod p, ∑ c₂ : ZMod p, (f c₁ - f c₂) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : (∑ c₁ : ZMod p, ∑ c₂ : ZMod p, (f c₁ - f c₂) ^ 2) =
            2 * (p : ℝ) * (∑ c : ZMod p, (f c) ^ 2) - 2 * (∑ c : ZMod p, f c) ^ 2 := by
          have hpt : ∀ c₁ c₂ : ZMod p, (f c₁ - f c₂) ^ 2 = (f c₁) ^ 2 - 2 * (f c₁ * f c₂) + (f c₂) ^ 2 :=
            fun c₁ c₂ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
        linarith
      refine le_trans hsq ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hp_pos)
      refine Finset.sum_le_sum fun c _ => ?_
      dsimp only [f]
      unfold foldModMatrix
      by_cases hy : y = π_out (ModArithArchitectures.foldMod p q (π_in.symm c)) <;> simp [hy]
    calc (∑ y : ZMod q, ((foldedFourierQuadMLP π_in π_out).U y j) ^ 2)
        ≤ ∑ y : ZMod q, (p : ℝ) * ∑ c : ZMod p,
            foldModMatrix p q π_in π_out y c * ((fourierQuadMLP π_in).U c j) ^ 2 :=
          Finset.sum_le_sum fun y _ => hcs y
      _ = (p : ℝ) * ∑ c : ZMod p,
            (∑ y : ZMod q, foldModMatrix p q π_in π_out y c) * ((fourierQuadMLP π_in).U c j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
      _ = (p : ℝ) * ∑ c : ZMod p, ((fourierQuadMLP π_in).U c j) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          have hcol : (∑ y : ZMod q, foldModMatrix p q π_in π_out y c) = 1 := by
            unfold foldModMatrix
            simp
          rw [hcol, one_mul]
  have hW1_eq : (∑ j : Fin (4 * p), ∑ a : ZMod p, ((fourierQuadMLP π_in).W1 j a) ^ 2) =
      2 * (p : ℝ) ^ 2 := by
    rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
    have hinner : ∀ k : Fin p,
        (∑ r : Fin 4, ∑ a : ZMod p, ((fourierQuadMLP π_in).W1 (quadIdxEquiv p (k, r)) a) ^ 2) =
          2 * (p : ℝ) := by
      intro k
      rw [Finset.sum_comm]
      have ha : ∀ a : ZMod p,
          (∑ r : Fin 4, ((fourierQuadMLP π_in).W1 (quadIdxEquiv p (k, r)) a) ^ 2) = 2 := by
        intro a
        rw [Fin.sum_univ_four]
        unfold fourierQuadMLP
        simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 by rfl, true_or, or_true, ↓reduceIte,
          show ¬((1 : ℕ) = 0 ∨ (1 : ℕ) = 2) by decide,
          show ¬((3 : ℕ) = 0 ∨ (3 : ℕ) = 2) by decide]
        linarith [Real.cos_sq_add_sin_sq (fourierAngle π_in k a)]
      simp_rw [ha]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hW2_eq : (∑ j : Fin (4 * p), ∑ b : ZMod p, ((fourierQuadMLP π_in).W2 j b) ^ 2) =
      2 * (p : ℝ) ^ 2 := by
    rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
    have hinner : ∀ k : Fin p,
        (∑ r : Fin 4, ∑ b : ZMod p, ((fourierQuadMLP π_in).W2 (quadIdxEquiv p (k, r)) b) ^ 2) =
          2 * (p : ℝ) := by
      intro k
      rw [Finset.sum_comm]
      have hb : ∀ b : ZMod p,
          (∑ r : Fin 4, ((fourierQuadMLP π_in).W2 (quadIdxEquiv p (k, r)) b) ^ 2) = 2 := by
        intro b
        rw [Fin.sum_univ_four]
        unfold fourierQuadMLP
        simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 by rfl]
        nlinarith [Real.cos_sq_add_sin_sq (fourierAngle π_in k b)]
      simp_rw [hb]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hU_base :
      (∑ c : ZMod p, ∑ j : Fin (4 * p), ((fourierQuadMLP π_in).U c j) ^ 2) ≤
        (9 / 16 : ℝ) * (p : ℝ) ^ 2 := by
    unfold quadL2NormSq at hFourNorm
    linarith
  have hU_tight :
      foldedQuadL2NormSq (foldedFourierQuadMLP π_in π_out) ≤
        4 * (p : ℝ) ^ 2 + (9 / 16 : ℝ) * (p : ℝ) ^ 3 := by
    have hfold_def :
        foldedQuadL2NormSq (foldedFourierQuadMLP π_in π_out) =
          (∑ j : Fin (4 * p), ∑ a : ZMod p, ((fourierQuadMLP π_in).W1 j a) ^ 2) +
          (∑ j : Fin (4 * p), ∑ b : ZMod p, ((fourierQuadMLP π_in).W2 j b) ^ 2) +
          (∑ y : ZMod q, ∑ j : Fin (4 * p), ((foldedFourierQuadMLP π_in π_out).U y j) ^ 2) := rfl
    rw [hfold_def, hW1_eq, hW2_eq]
    nlinarith
  rw [foldedLookupMemorizationMLP_l2NormSq]
  nlinarith [sq_nonneg ((p : ℝ) - 2)]

/-! ### 2B. NTK / Lazy-Init Additive Feature Failure Theorems (Task 1 & Task 2) -/

/-- **Fourier Cross-Character Orthogonality to Additive / Lazy-NTK Space:** every nonzero Fourier
cross-character `cos(α_k + β_k)` and `sin(α_k + β_k)` (`k ≠ 0`) is strictly orthogonal to EVERY
additive separable function `u(a) + v(b)` over `ZMod p × ZMod p`. -/
theorem fourier_cross_char_orthogonal_to_additive (π : Equiv.Perm (ZMod p))
    (k : Fin p) (hk : k.val ≠ 0) (u v : ZMod p → ℝ) :
    (∑ a : ZMod p, ∑ b : ZMod p,
      (u a + v b) * Real.cos (fourierAngle π k a + fourierAngle π k b)) = 0 ∧
    (∑ a : ZMod p, ∑ b : ZMod p,
      (u a + v b) * Real.sin (fourierAngle π k a + fourierAngle π k b)) = 0 := by
  have hcos_row : ∀ a : ZMod p,
      ∑ b : ZMod p, Real.cos (fourierAngle π k a + fourierAngle π k b) = 0 := by
    intro a
    simp_rw [← cos_fourierAngle_relabelTarget π k a]
    let eRow : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_row_bijective π a)
    change ∑ b : ZMod p, Real.cos (fourierAngle π k (eRow b)) = 0
    rw [Equiv.sum_comp eRow (fun z => Real.cos (fourierAngle π k z)),
      sum_cos_fourierAngle_token]
    simp [hk]
  have hcos_col : ∀ b : ZMod p,
      ∑ a : ZMod p, Real.cos (fourierAngle π k a + fourierAngle π k b) = 0 := by
    intro b
    simp_rw [← cos_fourierAngle_relabelTarget π k _ b]
    let eCol : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_col_bijective π b)
    change ∑ a : ZMod p, Real.cos (fourierAngle π k (eCol a)) = 0
    rw [Equiv.sum_comp eCol (fun z => Real.cos (fourierAngle π k z)),
      sum_cos_fourierAngle_token]
    simp [hk]
  have hsin_row : ∀ a : ZMod p,
      ∑ b : ZMod p, Real.sin (fourierAngle π k a + fourierAngle π k b) = 0 := by
    intro a
    simp_rw [← sin_fourierAngle_relabelTarget π k a]
    let eRow : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_row_bijective π a)
    change ∑ b : ZMod p, Real.sin (fourierAngle π k (eRow b)) = 0
    rw [Equiv.sum_comp eRow (fun z => Real.sin (fourierAngle π k z)),
      sum_sin_fourierAngle_token]
  have hsin_col : ∀ b : ZMod p,
      ∑ a : ZMod p, Real.sin (fourierAngle π k a + fourierAngle π k b) = 0 := by
    intro b
    simp_rw [← sin_fourierAngle_relabelTarget π k _ b]
    let eCol : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_col_bijective π b)
    change ∑ a : ZMod p, Real.sin (fourierAngle π k (eCol a)) = 0
    rw [Equiv.sum_comp eCol (fun z => Real.sin (fourierAngle π k z)),
      sum_sin_fourierAngle_token]
  constructor
  · simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ a : ZMod p, ∑ b : ZMod p,
        u a * Real.cos (fourierAngle π k a + fourierAngle π k b)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, hcos_row a, mul_zero]
    have h2 : (∑ a : ZMod p, ∑ b : ZMod p,
        v b * Real.cos (fourierAngle π k a + fourierAngle π k b)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, hcos_col b, mul_zero]
    rw [h1, h2, add_zero]
  · simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ a : ZMod p, ∑ b : ZMod p,
        u a * Real.sin (fourierAngle π k a + fourierAngle π k b)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, hsin_row a, mul_zero]
    have h2 : (∑ a : ZMod p, ∑ b : ZMod p,
        v b * Real.sin (fourierAngle π k a + fourierAngle π k b)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, hsin_col b, mul_zero]
    rw [h1, h2, add_zero]

/-- **Task-1 NTK / Lazy-Init Additive Feature Failure Theorem:**
ANY additive separable predictor `g c (a, b) = u c a + v c b` (the exact linear span of the
one-hot random-feature / lazy NTK kernel `K((a,b),(a',b')) = ⟨e_a, e_{a'}⟩ + ⟨e_b, e_{b'}⟩`)
suffers BOTH:
1. **Exact Pythagorean population squared error lower bound:**
   `∑_{a,b,c} (u c a + v c b - oneHot (relabelTarget π (a, b)) c)² ≥ p * (p - 1)`
   (average squared error `≥ (p - 1) / p`, approaching 100% error for large `p`), AND
2. **Exact 0-1 classification error lower bound (`p ≥ 2`):**
   at least `p - 1` input pairs `(a, b) ∈ ZMod p × ZMod p` fail strict argmax classification
   (at most one single row of `ZMod p × ZMod p` can be error-free). -/
theorem ntk_additive_cannot_fit_modAdd (hp : 2 ≤ p) (π : Equiv.Perm (ZMod p))
    (u v : ZMod p → ZMod p → ℝ) :
    (p : ℝ) * ((p : ℝ) - 1) ≤
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 ∧
    p - 1 ≤ (Finset.univ.filter fun x : ZMod p × ZMod p =>
      ¬ ∀ c : ZMod p, c ≠ relabelTarget π x →
        u c x.1 + v c x.2 < u (relabelTarget π x) x.1 + v (relabelTarget π x) x.2).card := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  constructor
  · -- Part 1: Exact Pythagorean ANOVA decomposition per class `c`
    have hswap :
        (∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
          (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2) =
        ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
          (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 := by
      calc (∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
              (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2)
          = ∑ a : ZMod p, ∑ c : ZMod p, ∑ b : ZMod p,
              (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
              (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 :=
            Finset.sum_comm
    rw [hswap]
    have hclass : ∀ c : ZMod p,
        ((p : ℝ) - 1) ≤
          ∑ a : ZMod p, ∑ b : ZMod p,
            (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 := by
      intro c
      let R : ZMod p → ZMod p → ℝ := fun a b => oneHot (relabelTarget π (a, b)) c - 1 / (p : ℝ)
      let A : ZMod p → ZMod p → ℝ := fun a b => u c a + v c b - 1 / (p : ℝ)
      have hrow_sum : ∀ a : ZMod p, ∑ b : ZMod p, oneHot (relabelTarget π (a, b)) c = 1 := by
        intro a
        let eRow : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_row_bijective π a)
        change ∑ b : ZMod p, oneHot (eRow b) c = 1
        rw [Equiv.sum_comp eRow (fun z => oneHot z c)]
        unfold oneHot
        simp
      have hcol_sum : ∀ b : ZMod p, ∑ a : ZMod p, oneHot (relabelTarget π (a, b)) c = 1 := by
        intro b
        let eCol : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_col_bijective π b)
        change ∑ a : ZMod p, oneHot (eCol a) c = 1
        rw [Equiv.sum_comp eCol (fun z => oneHot z c)]
        unfold oneHot
        simp
      have hR_row : ∀ a : ZMod p, ∑ b : ZMod p, R a b = 0 := by
        intro a
        dsimp only [R]
        rw [Finset.sum_sub_distrib, hrow_sum a, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
        field_simp [hp_ne]
        ring
      have hR_col : ∀ b : ZMod p, ∑ a : ZMod p, R a b = 0 := by
        intro b
        dsimp only [R]
        rw [Finset.sum_sub_distrib, hcol_sum b, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
        field_simp [hp_ne]
        ring
      have horth : ∑ a : ZMod p, ∑ b : ZMod p, A a b * R a b = 0 := by
        have hsplit : ∀ a b : ZMod p,
            A a b * R a b = (u c a - 1 / (p : ℝ)) * R a b + v c b * R a b := by
          intro a b; dsimp only [A]; ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have h1 : (∑ a : ZMod p, ∑ b : ZMod p, (u c a - 1 / (p : ℝ)) * R a b) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [← Finset.mul_sum, hR_row a, mul_zero]
        have h2 : (∑ a : ZMod p, ∑ b : ZMod p, v c b * R a b) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [← Finset.mul_sum, hR_col b, mul_zero]
        rw [h1, h2, add_zero]
      have hpyth :
          (∑ a : ZMod p, ∑ b : ZMod p,
            (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2) =
          (∑ a : ZMod p, ∑ b : ZMod p, (A a b) ^ 2) +
            (∑ a : ZMod p, ∑ b : ZMod p, (R a b) ^ 2) := by
        have hpt : ∀ a b : ZMod p,
            (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 =
              (A a b) ^ 2 - 2 * (A a b * R a b) + (R a b) ^ 2 := by
          intro a b; dsimp only [A, R]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [horth]
        ring
      have hR_norm : ∑ a : ZMod p, ∑ b : ZMod p, (R a b) ^ 2 = (p : ℝ) - 1 := by
        have hpt : ∀ a b : ZMod p,
            (R a b) ^ 2 =
              oneHot (relabelTarget π (a, b)) c -
                (2 / (p : ℝ)) * oneHot (relabelTarget π (a, b)) c + 1 / (p : ℝ) ^ 2 := by
          intro a b
          dsimp only [R]
          have hsq1 : (oneHot (relabelTarget π (a, b)) c) ^ 2 = oneHot (relabelTarget π (a, b)) c := by
            unfold oneHot; by_cases h : c = relabelTarget π (a, b) <;> simp [h]
          calc (oneHot (relabelTarget π (a, b)) c - 1 / (p : ℝ)) ^ 2
              = (oneHot (relabelTarget π (a, b)) c) ^ 2 -
                  (2 / (p : ℝ)) * oneHot (relabelTarget π (a, b)) c + 1 / (p : ℝ) ^ 2 := by
                field_simp [hp_ne]; ring
            _ = oneHot (relabelTarget π (a, b)) c -
                  (2 / (p : ℝ)) * oneHot (relabelTarget π (a, b)) c + 1 / (p : ℝ) ^ 2 := by
                rw [hsq1]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow_sum]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp [hp_ne]
        ring
      have hA_nn : 0 ≤ ∑ a : ZMod p, ∑ b : ZMod p, (A a b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    calc (p : ℝ) * ((p : ℝ) - 1)
        = ∑ _c : ZMod p, ((p : ℝ) - 1) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
            (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 :=
          Finset.sum_le_sum fun c _ => hclass c
  · -- Part 2: At most one row can be error-free, so at least `p - 1` inputs are misclassified
    let bad : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter fun x : ZMod p × ZMod p =>
        ¬ ∀ c : ZMod p, c ≠ relabelTarget π x →
          u c x.1 + v c x.2 < u (relabelTarget π x) x.1 + v (relabelTarget π x) x.2
    let goodRows : Finset (ZMod p) :=
      Finset.univ.filter fun a : ZMod p =>
        ∀ b : ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
          u c a + v c b < u (relabelTarget π (a, b)) a + v (relabelTarget π (a, b)) b
    have hgood_card : goodRows.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a₁ ha₁ a₂ ha₂
      by_contra hne
      rw [Finset.mem_filter] at ha₁ ha₂
      let φ : ZMod p → ℝ := fun c => u c a₁ - u c a₂
      have hpos : ∀ b : ZMod p, 0 < φ (relabelTarget π (a₁, b)) - φ (relabelTarget π (a₂, b)) := by
        intro b
        have hcne : relabelTarget π (a₁, b) ≠ relabelTarget π (a₂, b) := fun h =>
          hne (relabelTarget_right_cancel π a₁ a₂ b h)
        have h1 := ha₁.2 b (relabelTarget π (a₂, b)) hcne.symm
        have h2 := ha₂.2 b (relabelTarget π (a₁, b)) hcne
        dsimp only [φ]
        linarith
      have hsum_pos :
          0 < ∑ b : ZMod p, (φ (relabelTarget π (a₁, b)) - φ (relabelTarget π (a₂, b))) :=
        Finset.sum_pos (fun b _ => hpos b) ⟨0, Finset.mem_univ 0⟩
      have hsum_zero :
          (∑ b : ZMod p, (φ (relabelTarget π (a₁, b)) - φ (relabelTarget π (a₂, b)))) = 0 := by
        rw [Finset.sum_sub_distrib]
        let e1 : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_row_bijective π a₁)
        let e2 : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_row_bijective π a₂)
        change (∑ b : ZMod p, φ (e1 b)) - (∑ b : ZMod p, φ (e2 b)) = 0
        rw [Equiv.sum_comp e1 φ, Equiv.sum_comp e2 φ, sub_self]
      linarith
    have hbad_rows : (Finset.univ \ goodRows).card ≤ bad.card := by
      have hsub : Finset.univ \ goodRows ⊆ bad.image Prod.fst := by
        intro a ha
        rw [Finset.mem_sdiff, Finset.mem_filter] at ha
        have hnot : ¬ ∀ b : ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
            u c a + v c b < u (relabelTarget π (a, b)) a + v (relabelTarget π (a, b)) b :=
          fun h => ha.2 ⟨Finset.mem_univ a, h⟩
        push Not at hnot
        obtain ⟨b, c, hc, hge⟩ := hnot
        rw [Finset.mem_image]
        refine ⟨(a, b), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun hall => not_lt_of_ge hge (hall c hc)⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hsdiff : (Finset.univ \ goodRows).card = p - goodRows.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
    change p - 1 ≤ bad.card
    omega

/-- **Task-2 4-Point Rectangle Non-Additivity Witness:** for every `2 ≤ q < p`, the alternating
rectangle sum of `oneHot (relabelFoldedTarget π_in π_out (a, b)) (π_out 0)` on the 4-point
rectangle `{π_in 0, π_in 1} × {π_in 0, π_in (-1)}` is strictly `≥ 1`, proving directly that no
additive function `u(a) + v(b)` can interpolate `relabelFoldedTarget π_in π_out` even on 4 points. -/
theorem foldedModAdd_rect_nonadditive (hq : 2 ≤ q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    (1 : ℝ) ≤
      oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
        π_in π_out (π_in 0, π_in 0)) (π_out 0) -
      oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
        π_in π_out (π_in 0, π_in (-1))) (π_out 0) -
      oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
        π_in π_out (π_in 1, π_in 0)) (π_out 0) +
      oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
        π_in π_out (π_in 1, π_in (-1))) (π_out 0) := by
  have h00 : OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
      π_in π_out (π_in 0, π_in 0) = π_out 0 := by
    simp [OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.addMod,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod]
  have h1m1 : OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
      π_in π_out (π_in 1, π_in (-1)) = π_out 0 := by
    simp [OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.addMod,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod]
  have h10 : OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
      π_in π_out (π_in 1, π_in 0) = π_out 1 := by
    simp only [OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.addMod,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod,
      Equiv.symm_apply_apply, add_zero]
    congr 1
    have h1val : (1 : ZMod p).val = 1 := by
      have hcast : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by norm_num
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [h1val, Nat.cast_one]
  have h01q : (π_out 0 : ZMod q) ≠ π_out 1 := by
    intro h
    have h01 : (0 : ZMod q) = 1 := π_out.injective h
    have hval := congrArg ZMod.val h01
    have h1q : (1 : ZMod q).val = 1 := by
      have hcast : (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by norm_num
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero, h1q] at hval
    omega
  have hf00 : oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
      π_in π_out (π_in 0, π_in 0)) (π_out 0) = 1 := by rw [h00]; simp [oneHot]
  have hf1m1 : oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
      π_in π_out (π_in 1, π_in (-1))) (π_out 0) = 1 := by rw [h1m1]; simp [oneHot]
  have hf10 : oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
      π_in π_out (π_in 1, π_in 0)) (π_out 0) = 0 := by rw [h10]; simp [oneHot, h01q]
  have hf0m1 : oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
      π_in π_out (π_in 0, π_in (-1))) (π_out 0) ≤ 1 := by
    unfold oneHot
    split_ifs <;> norm_num
  linarith

/-- **Task-2 NTK / Lazy-Init Additive Feature Failure Theorem:**
for any `2 ≤ q < p` with `¬ (q ∣ p)` (in particular EVERY pair of distinct primes `q < p`), ANY
additive separable predictor `g y (a, b) = u y a + v y b` suffers BOTH:
1. **Exact Pythagorean population squared error lower bound:**
   `∑_{a,b,y} (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y)² ≥ p * (p - 1) / 2`
   (average population squared error `≥ (p - 1) / (2 p)`), AND
2. **Exact 0-1 classification error lower bound:**
   at least `p - 1` input pairs `(a, b) ∈ ZMod p × ZMod p` fail strict argmax classification. -/
theorem ntk_additive_cannot_fit_foldedModAdd (hq : 2 ≤ q) (hqp : q < p) (hndvd : ¬ (q ∣ p))
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (u v : ZMod q → ZMod p → ℝ) :
    (p : ℝ) * ((p : ℝ) - 1) / 2 ≤
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
        (u y a + v y b -
          oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out (a, b)) y) ^ 2 ∧
    p - 1 ≤ (Finset.univ.filter fun x : ZMod p × ZMod p =>
      ¬ ∀ y : ZMod q,
        y ≠ OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out x →
        u y x.1 + v y x.2 <
          u (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out x) x.1 +
          v (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out x) x.2).card := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  let F : ZMod q → ℕ := fun y => p / q + if (π_out.symm y).val < p % q then 1 else 0
  have hrow_sum : ∀ (a : ZMod p) (y : ZMod q),
      (∑ b : ZMod p,
        oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out (a, b)) y) = (F y : ℝ) := by
    intro a y
    have hpt : ∀ b : ZMod p,
        oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out (a, b)) y =
        if OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out (a, b) = y then (1 : ℝ) else 0 := by
      intro b
      unfold oneHot
      by_cases h : y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out (a, b)
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hpt]
    rw [Finset.sum_boole,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.card_relabelFoldedTarget_row_fiber]
  have hcol_sum : ∀ (b : ZMod p) (y : ZMod q),
      (∑ a : ZMod p,
        oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out (a, b)) y) = (F y : ℝ) := by
    intro b y
    have hcomm : ∀ a : ZMod p,
        oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out (a, b)) y =
        oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out (b, a)) y := fun a => by
      rw [OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget_comm]
    simp_rw [hcomm]
    exact hrow_sum b y
  constructor
  · -- Part 1: Exact Pythagorean ANOVA decomposition per output class `y : ZMod q`
    have hswap :
        (∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
          (u y a + v y b -
            oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out (a, b)) y) ^ 2) =
        ∑ y : ZMod q, ∑ a : ZMod p, ∑ b : ZMod p,
          (u y a + v y b -
            oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out (a, b)) y) ^ 2 := by
      calc (∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
              (u y a + v y b -
                oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                  π_in π_out (a, b)) y) ^ 2)
          = ∑ a : ZMod p, ∑ y : ZMod q, ∑ b : ZMod p,
              (u y a + v y b -
                oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                  π_in π_out (a, b)) y) ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y : ZMod q, ∑ a : ZMod p, ∑ b : ZMod p,
              (u y a + v y b -
                oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                  π_in π_out (a, b)) y) ^ 2 :=
            Finset.sum_comm
    rw [hswap]
    have hclass : ∀ y : ZMod q,
        (F y : ℝ) * ((p : ℝ) - (F y : ℝ)) ≤
          ∑ a : ZMod p, ∑ b : ZMod p,
            (u y a + v y b -
              oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                π_in π_out (a, b)) y) ^ 2 := by
      intro y
      let μ : ℝ := (F y : ℝ) / (p : ℝ)
      let R : ZMod p → ZMod p → ℝ := fun a b =>
        oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out (a, b)) y - μ
      let A : ZMod p → ZMod p → ℝ := fun a b => u y a + v y b - μ
      have hR_row : ∀ a : ZMod p, ∑ b : ZMod p, R a b = 0 := by
        intro a
        dsimp only [R, μ]
        rw [Finset.sum_sub_distrib, hrow_sum a y, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
        field_simp [hp_ne]
        ring
      have hR_col : ∀ b : ZMod p, ∑ a : ZMod p, R a b = 0 := by
        intro b
        dsimp only [R, μ]
        rw [Finset.sum_sub_distrib, hcol_sum b y, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
        field_simp [hp_ne]
        ring
      have horth : ∑ a : ZMod p, ∑ b : ZMod p, A a b * R a b = 0 := by
        have hsplit : ∀ a b : ZMod p, A a b * R a b = (u y a - μ) * R a b + v y b * R a b := by
          intro a b; dsimp only [A]; ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have h1 : (∑ a : ZMod p, ∑ b : ZMod p, (u y a - μ) * R a b) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [← Finset.mul_sum, hR_row a, mul_zero]
        have h2 : (∑ a : ZMod p, ∑ b : ZMod p, v y b * R a b) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [← Finset.mul_sum, hR_col b, mul_zero]
        rw [h1, h2, add_zero]
      have hpyth :
          (∑ a : ZMod p, ∑ b : ZMod p,
            (u y a + v y b -
              oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                π_in π_out (a, b)) y) ^ 2) =
          (∑ a : ZMod p, ∑ b : ZMod p, (A a b) ^ 2) +
            (∑ a : ZMod p, ∑ b : ZMod p, (R a b) ^ 2) := by
        have hpt : ∀ a b : ZMod p,
            (u y a + v y b -
              oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                π_in π_out (a, b)) y) ^ 2 =
              (A a b) ^ 2 - 2 * (A a b * R a b) + (R a b) ^ 2 := by
          intro a b; dsimp only [A, R]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [horth]
        ring
      have hR_norm : ∑ a : ZMod p, ∑ b : ZMod p, (R a b) ^ 2 =
          (F y : ℝ) * ((p : ℝ) - (F y : ℝ)) := by
        have hpt : ∀ a b : ZMod p,
            (R a b) ^ 2 =
              oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                π_in π_out (a, b)) y -
                (2 * μ) *
                  oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                    π_in π_out (a, b)) y + μ ^ 2 := by
          intro a b
          dsimp only [R]
          have hsq1 :
              (oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                π_in π_out (a, b)) y) ^ 2 =
              oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                π_in π_out (a, b)) y := by
            unfold oneHot
            by_cases h : y =
                OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                  π_in π_out (a, b) <;> simp [h]
          nlinarith
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow_sum]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, μ]
        field_simp [hp_ne]
        ring
      have hA_nn : 0 ≤ ∑ a : ZMod p, ∑ b : ZMod p, (A a b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hsumF : (∑ y : ZMod q, (F y : ℝ)) = (p : ℝ) := by
      have h1 : (∑ y : ZMod q, (F y : ℝ)) =
          ∑ y : ZMod q, ∑ b : ZMod p,
            oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out (0, b)) y := by
        refine Finset.sum_congr rfl fun y _ => (hrow_sum 0 y).symm
      rw [h1, Finset.sum_comm]
      have hb : ∀ b : ZMod p,
          (∑ y : ZMod q,
            oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out (0, b)) y) = 1 := by
        intro b; unfold oneHot; simp
      simp_rw [hb]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hF_le : ∀ y : ZMod q, 2 * F y ≤ p + 1 := by
      intro y
      have hFy : F y ≤ p / q + 1 := by
        dsimp only [F]
        split_ifs <;> omega
      by_cases hq2 : q = 2
      · subst hq2
        have hodd : p % 2 = 1 := by omega
        omega
      · have hq3 : 3 ≤ q := by omega
        have hdiv : p / q ≤ p / 3 := Nat.div_le_div_left hq3 (by omega)
        omega
    have hsum_lb : (p : ℝ) * ((p : ℝ) - 1) / 2 ≤
        ∑ y : ZMod q, (F y : ℝ) * ((p : ℝ) - (F y : ℝ)) := by
      calc (p : ℝ) * ((p : ℝ) - 1) / 2
          = (∑ y : ZMod q, (F y : ℝ)) * (((p : ℝ) - 1) / 2) := by rw [hsumF]; ring
        _ = ∑ y : ZMod q, (F y : ℝ) * (((p : ℝ) - 1) / 2) := Finset.sum_mul _ _ _
        _ ≤ ∑ y : ZMod q, (F y : ℝ) * ((p : ℝ) - (F y : ℝ)) := by
            refine Finset.sum_le_sum fun y _ => ?_
            have hleR : 2 * (F y : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hF_le y
            have hnn : (0 : ℝ) ≤ (F y : ℝ) := Nat.cast_nonneg _
            nlinarith
    exact le_trans hsum_lb (Finset.sum_le_sum fun y _ => hclass y)
  · -- Part 2: At most one row can be error-free (via equal row histograms + distinct rows)
    let f := OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out
    let bad : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter fun x : ZMod p × ZMod p =>
        ¬ ∀ y : ZMod q, y ≠ f x → u y x.1 + v y x.2 < u (f x) x.1 + v (f x) x.2
    let goodRows : Finset (ZMod p) :=
      Finset.univ.filter fun a : ZMod p =>
        ∀ b : ZMod p, ∀ y : ZMod q, y ≠ f (a, b) →
          u y a + v y b < u (f (a, b)) a + v (f (a, b)) b
    have hgood_card : goodRows.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a₁ ha₁ a₂ ha₂
      by_contra hne
      rw [Finset.mem_filter] at ha₁ ha₂
      let φ : ZMod q → ℝ := fun y => u y a₁ - u y a₂
      have hnn : ∀ b : ZMod p, 0 ≤ φ (f (a₁, b)) - φ (f (a₂, b)) := by
        intro b
        by_cases heq : f (a₁, b) = f (a₂, b)
        · rw [heq, sub_self]
        · have h1 := ha₁.2 b (f (a₂, b)) (Ne.symm heq)
          have h2 := ha₂.2 b (f (a₁, b)) heq
          dsimp only [φ]
          linarith
      have hex_diff : ∃ b₀ : ZMod p, f (a₁, b₀) ≠ f (a₂, b₀) := by
        by_contra hall
        push Not at hall
        have hrow_eq : (fun b : ZMod p => f (a₁, b)) = (fun b : ZMod p => f (a₂, b)) :=
          funext hall
        exact hne (OpenTheory.Assumptions.Instances.FoldedModularAddition.rows_distinct_relabelFoldedTarget
          p q hndvd π_in π_out hrow_eq)
      obtain ⟨b₀, hb₀⟩ := hex_diff
      have hpos0 : 0 < φ (f (a₁, b₀)) - φ (f (a₂, b₀)) := by
        have h1 := ha₁.2 b₀ (f (a₂, b₀)) (Ne.symm hb₀)
        have h2 := ha₂.2 b₀ (f (a₁, b₀)) hb₀
        dsimp only [φ]
        linarith
      have hsum_pos : 0 < ∑ b : ZMod p, (φ (f (a₁, b)) - φ (f (a₂, b))) :=
        Finset.sum_pos' (fun b _ => hnn b) ⟨b₀, Finset.mem_univ b₀, hpos0⟩
      have hrow_hist : ∀ a : ZMod p, ∑ b : ZMod p, φ (f (a, b)) = ∑ y : ZMod q, (F y : ℝ) * φ y := by
        intro a
        have hpt : ∀ b : ZMod p, φ (f (a, b)) = ∑ y : ZMod q, oneHot (f (a, b)) y * φ y := by
          intro b
          unfold oneHot
          simp
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, hrow_sum a y]
      have hsum_zero : (∑ b : ZMod p, (φ (f (a₁, b)) - φ (f (a₂, b)))) = 0 := by
        rw [Finset.sum_sub_distrib, hrow_hist a₁, hrow_hist a₂, sub_self]
      linarith
    have hbad_rows : (Finset.univ \ goodRows).card ≤ bad.card := by
      have hsub : Finset.univ \ goodRows ⊆ bad.image Prod.fst := by
        intro a ha
        rw [Finset.mem_sdiff, Finset.mem_filter] at ha
        have hnot : ¬ ∀ b : ZMod p, ∀ y : ZMod q, y ≠ f (a, b) →
            u y a + v y b < u (f (a, b)) a + v (f (a, b)) b :=
          fun h => ha.2 ⟨Finset.mem_univ a, h⟩
        push Not at hnot
        obtain ⟨b, y, hy, hge⟩ := hnot
        rw [Finset.mem_image]
        refine ⟨(a, b), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun hall => not_lt_of_ge hge (hall y hy)⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hsdiff : (Finset.univ \ goodRows).card = p - goodRows.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
    change p - 1 ≤ bad.card
    omega

end ImplicitBiasAndNTKFailure

/-! ## Section 3: Multi-Step Training Dynamics, Convergence Time `T`, & Representation Emergence -/

/-! ### Part 3A: Unified Orthogonal-Projection Spectral GD Engine & 3-Architecture × 2-Task Instantiations -/

section SpectralGDDynamics

/-- Reusable exponential-rate helper: for `0 < r < 1`, `0 ≤ R₀`, `0 < δ`,
`t ≥ log(R₀ / δ) / r` implies `(1 - r)^t * R₀ ≤ δ`. -/
private theorem one_sub_pow_mul_le_of_log {r R₀ δ : ℝ} {t : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR : 0 ≤ R₀) (hδ : 0 < δ)
    (ht : Real.log (R₀ / δ) / r ≤ (t : ℝ)) :
    (1 - r) ^ t * R₀ ≤ δ := by
  by_cases hR0 : R₀ = 0
  · rw [hR0, mul_zero]; exact le_of_lt hδ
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
    have hrt : Real.log (R₀ / δ) ≤ r * (t : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ht (le_of_lt hr0)
      rw [mul_div_cancel₀ _ (ne_of_gt hr0)] at h1
      exact h1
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

/-- Strict version of `one_sub_pow_mul_le_of_log`: `log(R₀ / δ) / r < t` implies `(1 - r)^t * R₀ < δ`. -/
private theorem one_sub_pow_mul_lt_of_log {r R₀ δ : ℝ} {t : ℕ}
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

/-- Population `L₂`-regularized squared loss of linear readout `W` on feature map `Φ`. -/
def spectralLoss (Φ : X → J → ℝ) (T : X → Y → ℝ) (wd : ℝ) (W : Y → J → ℝ) : ℝ :=
  (1 / (2 * (Fintype.card X : ℝ))) *
    (∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2) +
    (wd / 2) * ∑ y : Y, ∑ j : J, (W y j) ^ 2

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
        (fun t : ℝ => (wd / 2) * ∑ y : Y, ∑ j : J, (W_of t y j) ^ 2)
        (wd * W y₀ j₀) (W y₀ j₀) := by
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
preserving all feature inner products `⟨P v, Φ x⟩ = ⟨v, Φ x⟩` (specializing to orthonormal
features when `P = id`). -/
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
3. For `P`-invariant initialization (`∀ y, P (W₀ y) = W₀ y`, e.g. `W₀ = 0`), the full parameter
   matrix satisfies `W(t) - W_wd* = (1 - η * (α + wd))^t • (W₀ - W_wd*)` identically.
4. For EVERY arbitrary initialization `W₀`, ALL output logits satisfy the exact one-term closed form
   `⟨W(t) y, Φ x⟩ - (α / (α + wd)) * T x y = (1 - η * (α + wd))^t * (⟨W₀ y, Φ x⟩ - (α / (α + wd)) * T x y)`. -/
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
      ((α + wd) / 2) * ∑ y : Y, ∑ j : J, (W y j - (α / (α + wd)) * W_star y j) ^ 2 := by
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
      (wd / 2) * (∑ y : Y, ∑ j : J, (W y j) ^ 2) -
      (wd / 2) * (∑ y : Y, ∑ j : J, (Wopt y j) ^ 2) =
      (wd / 2) * (∑ y : Y, ∑ j : J, (Δ y j) ^ 2) +
        (α * wd / (α + wd)) * (∑ y : Y, ∑ j : J, Δ y j * W_star y j) := by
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
        (wd / 2) * ∑ y : Y, ∑ j : J, (W y j) ^ 2) -
      ((1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2 +
        (wd / 2) * ∑ y : Y, ∑ j : J, (Wopt y j) ^ 2) =
      ((1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2 -
        (1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2) +
      ((wd / 2) * ∑ y : Y, ∑ j : J, (W y j) ^ 2 - (wd / 2) * ∑ y : Y, ∑ j : J, (Wopt y j) ^ 2) := by
    ring
  change _ = ((α + wd) / 2) * ∑ y : Y, ∑ j : J, (Δ y j) ^ 2
  rw [hcombine, hdata_diff, hreg_diff]
  ring

/-- **Exact Spectral GD Convergence Time `T(ε, η, α, wd)`:**
whenever `0 < η * (α + wd) < 1`, `wd ≥ 0`, `W₀` is `P`-aligned (e.g. `W₀ = 0`), and `ε > 0`, for
every step `t ≥ Real.log (D₀ / ε) / (2 * η * (α + wd))` (where `D₀ = ‖W₀ - W_wd*‖_F²`), BOTH:
1. Squared parameter distance `‖W(t) - W_wd*‖_F² ≤ ε`, AND
2. Excess regularized loss `L_wd(W(t)) - L_wd(W_wd*) ≤ ((α + wd) / 2) * ε`. -/
theorem spectral_gd_convergence_time {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (α + wd)) (hr1 : η * (α + wd) < 1) (hε : 0 < ε)
    (W₀ : Y → J → ℝ) (hW₀_P : ∀ y, P (W₀ y) = W₀ y) (t : ℕ)
    (ht : Real.log ((∑ y : Y, ∑ j : J, (W₀ y j - (α / (α + wd)) * W_star y j) ^ 2) / ε) /
      (2 * η * (α + wd)) ≤ (t : ℝ)) :
    (∑ y : Y, ∑ j : J,
      (spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j) ^ 2) ≤ ε ∧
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
  let D₀ : ℝ := ∑ y : Y, ∑ j : J, (W₀ y j - (α / (α + wd)) * W_star y j) ^ 2
  have hD₀_nn : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdist_eq :
      (∑ y : Y, ∑ j : J,
        (spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j) ^ 2) =
      (1 - η * (α + wd)) ^ (2 * t) * D₀ := by
    dsimp only [D₀]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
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
  have hdist : (∑ y : Y, ∑ j : J,
      (spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j) ^ 2) ≤ ε := by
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
**EXACT ZERO 0-1 CLASSIFICATION ERROR across ALL inputs `x : X`**! -/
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

/-! ### Exact `SpectralProjGram` on the `2 * p`-Dimensional Discrete Fourier Feature Map & 3-Architecture Instantiations -/

section ConcreteArchitectureConvergence

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Conjugate frequency reflection `k ↦ (-k) mod p` on `Fin p`. -/
def negFin (k : Fin p) : Fin p :=
  ⟨(p - k.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩

theorem negFin_negFin (k : Fin p) : negFin (negFin k) = k := by
  ext
  dsimp only [negFin]
  by_cases hk : k.val = 0
  · simp [hk]
  · have hlt : k.val < p := k.isLt
    have h1 : (p - k.val) % p = p - k.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : p - (p - k.val) = k.val := by omega
    rw [h2, Nat.mod_eq_of_lt hlt]

theorem negFin_eq_iff (k₁ k₂ : Fin p) :
    (((k₁.val : ℤ) + (k₂.val : ℤ) : ℤ) : ZMod p) = 0 ↔ k₁ = negFin k₂ := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  constructor
  · intro h
    ext
    dsimp only [negFin]
    have hmod : (k₁.val + k₂.val) % p = 0 := by
      have hnat : ((k₁.val + k₂.val : ℕ) : ZMod p) = 0 := by
        simpa [Nat.cast_add] using h
      have hv := congrArg ZMod.val hnat
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    have h1lt : k₁.val < p := k₁.isLt
    have h2lt : k₂.val < p := k₂.isLt
    by_cases hk2 : k₂.val = 0
    · rw [hk2, add_zero, Nat.mod_eq_of_lt h1lt] at hmod
      simp [hk2, hmod]
    · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hm0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; omega
      have hm2 : m < 2 := by nlinarith
      have hm1 : m = 1 := by omega
      have hsum_eq : k₁.val + k₂.val = p := by nlinarith
      have hmod2 : (p - k₂.val) % p = p - k₂.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod2]
      omega
  · intro h
    rw [h]
    dsimp only [negFin]
    by_cases hk2 : k₂.val = 0
    · simp [hk2]
    · have h2lt : k₂.val < p := k₂.isLt
      have hmod2 : (p - k₂.val) % p = p - k₂.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod2]
      push_cast
      have hnat : (p - k₂.val) + k₂.val = p := by omega
      calc ((p - k₂.val : ℕ) : ZMod p) + (k₂.val : ZMod p)
          = (((p - k₂.val) + k₂.val : ℕ) : ZMod p) := by push_cast; rfl
        _ = (p : ZMod p) := by rw [hnat]
        _ = 0 := ZMod.natCast_self p

theorem cos_fourierAngle_negFin (π : Equiv.Perm (ZMod p)) (k : Fin p) (s : ZMod p) :
    Real.cos (fourierAngle π (negFin k) s) = Real.cos (fourierAngle π k s) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  by_cases hk : k.val = 0
  · have hneg : negFin k = k := by ext; dsimp [negFin]; simp [hk]
    rw [hneg]
  · have hlt : k.val < p := k.isLt
    have hval : (negFin k).val = p - k.val := Nat.mod_eq_of_lt (by omega)
    have harg : fourierAngle π (negFin k) s =
        -fourierAngle π k s + (((π.symm s).val : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold fourierAngle
      rw [hval, Nat.cast_sub (le_of_lt hlt)]
      push_cast
      field_simp [hp_ne]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

theorem sin_fourierAngle_negFin (π : Equiv.Perm (ZMod p)) (k : Fin p) (s : ZMod p) :
    Real.sin (fourierAngle π (negFin k) s) = -Real.sin (fourierAngle π k s) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  by_cases hk : k.val = 0
  · have hk_eq : k = ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩ := Fin.ext hk
    have hneg : negFin k = k := by ext; dsimp [negFin]; simp [hk]
    rw [hneg, hk_eq, fourierAngle_freq_zero, Real.sin_zero, neg_zero]
  · have hlt : k.val < p := k.isLt
    have hval : (negFin k).val = p - k.val := Nat.mod_eq_of_lt (by omega)
    have harg : fourierAngle π (negFin k) s =
        -fourierAngle π k s + (((π.symm s).val : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold fourierAngle
      rw [hval, Nat.cast_sub (le_of_lt hlt)]
      push_cast
      field_simp [hp_ne]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]

/-- Canonical `2 * p`-dimensional real discrete Fourier sum-feature map shared identically by
`fourierQuadMLP` (`quadCosCoord`/`quadSinCoord`), `fourierOneLayerAttn` (`attnHidden`), and
`fourierSelectiveSSM` (`selectiveSSMState`). -/
def fourierFeatureMap (π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) (i : Fin (2 * p)) : ℝ :=
  let qr := (pairIdxEquiv p).symm i
  if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 x.1 + fourierAngle π qr.1 x.2)
  else Real.sin (fourierAngle π qr.1 x.1 + fourierAngle π qr.1 x.2)

/-- Conjugate-symmetric orthogonal projection on `ℝ^{2p}`: projects cosine coordinates onto the
even subspace `v(-k, 0) = v(k, 0)` and sine coordinates onto the odd subspace `v(-k, 1) = -v(k, 1)`. -/
def fourierSymProj (v : Fin (2 * p) → ℝ) (i : Fin (2 * p)) : ℝ :=
  let qr := (pairIdxEquiv p).symm i
  if qr.2.val = 0 then
    (v (pairIdxEquiv p (qr.1, 0)) + v (pairIdxEquiv p (negFin qr.1, 0))) / 2
  else
    (v (pairIdxEquiv p (qr.1, 1)) - v (pairIdxEquiv p (negFin qr.1, 1))) / 2

/-- **Exact Orthogonal-Projection Gram Theorem for `fourierFeatureMap π` (`α = 1`, `P = fourierSymProj`):**
holds for EVERY `p ≥ 1` and EVERY token permutation `π : Equiv.Perm (ZMod p)`. -/
theorem fourierFeatureMap_isSpectralProjGram (π : Equiv.Perm (ZMod p)) :
    SpectralProjGram (fourierFeatureMap π) (fourierSymProj (p := p)) 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hcos_cos : ∀ k₁ k₂ : Fin p,
      (∑ s : ZMod p, Real.cos (fourierAngle π k₁ s) * Real.cos (fourierAngle π k₂ s)) =
        ((p : ℝ) / 2) * ((if k₁ = k₂ then (1 : ℝ) else 0) + (if k₁ = negFin k₂ then 1 else 0)) := by
    intro k₁ k₂
    have hpt : ∀ s : ZMod p,
        Real.cos (fourierAngle π k₁ s) * Real.cos (fourierAngle π k₂ s) =
          (1 / 2 : ℝ) * (Real.cos (fourierAngle π k₁ s - fourierAngle π k₂ s) +
            Real.cos (fourierAngle π k₁ s + fourierAngle π k₂ s)) := by
      intro s
      rw [Real.cos_sub, Real.cos_add]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
    let e : Fin p ≃ ZMod p := (zmodEquivFin p).symm.trans π
    have hsub : (∑ s : ZMod p, Real.cos (fourierAngle π k₁ s - fourierAngle π k₂ s)) =
        if k₁ = k₂ then (p : ℝ) else 0 := by
      rw [← Equiv.sum_comp e]
      have harg : ∀ x : Fin p,
          fourierAngle π k₁ (e x) - fourierAngle π k₂ (e x) =
            2 * Real.pi * (x.val : ℝ) * (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
        intro x; unfold fourierAngle
        have hx : (π.symm (e x)).val = x.val := by
          dsimp only [e]; simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
        rw [hx]; push_cast; ring
      simp_rw [harg]
      rw [sum_cos_zmod_orthogonality ((k₁.val : ℤ) - (k₂.val : ℤ))]
      have hiff : (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ZMod p) = 0 ↔ k₁ = k₂ := by
        push_cast; rw [sub_eq_zero]
        constructor
        · intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.isLt,
            Nat.mod_eq_of_lt k₂.isLt] at hv
          exact Fin.ext hv
        · intro h; rw [h]
      simp only [hiff]
    have hadd : (∑ s : ZMod p, Real.cos (fourierAngle π k₁ s + fourierAngle π k₂ s)) =
        if k₁ = negFin k₂ then (p : ℝ) else 0 := by
      rw [← Equiv.sum_comp e]
      have harg : ∀ x : Fin p,
          fourierAngle π k₁ (e x) + fourierAngle π k₂ (e x) =
            2 * Real.pi * (x.val : ℝ) * (((k₁.val : ℤ) + (k₂.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
        intro x; unfold fourierAngle
        have hx : (π.symm (e x)).val = x.val := by
          dsimp only [e]; simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
        rw [hx]; push_cast; ring
      simp_rw [harg]
      rw [sum_cos_zmod_orthogonality ((k₁.val : ℤ) + (k₂.val : ℤ))]
      simp only [negFin_eq_iff]
    rw [hsub, hadd]
    split_ifs <;> ring
  have hsin_sin : ∀ k₁ k₂ : Fin p,
      (∑ s : ZMod p, Real.sin (fourierAngle π k₁ s) * Real.sin (fourierAngle π k₂ s)) =
        ((p : ℝ) / 2) * ((if k₁ = k₂ then (1 : ℝ) else 0) - (if k₁ = negFin k₂ then 1 else 0)) := by
    intro k₁ k₂
    have hpt : ∀ s : ZMod p,
        Real.sin (fourierAngle π k₁ s) * Real.sin (fourierAngle π k₂ s) =
          (1 / 2 : ℝ) * (Real.cos (fourierAngle π k₁ s - fourierAngle π k₂ s) -
            Real.cos (fourierAngle π k₁ s + fourierAngle π k₂ s)) := by
      intro s
      rw [Real.cos_sub, Real.cos_add]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
    let e : Fin p ≃ ZMod p := (zmodEquivFin p).symm.trans π
    have hsub : (∑ s : ZMod p, Real.cos (fourierAngle π k₁ s - fourierAngle π k₂ s)) =
        if k₁ = k₂ then (p : ℝ) else 0 := by
      rw [← Equiv.sum_comp e]
      have harg : ∀ x : Fin p,
          fourierAngle π k₁ (e x) - fourierAngle π k₂ (e x) =
            2 * Real.pi * (x.val : ℝ) * (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
        intro x; unfold fourierAngle
        have hx : (π.symm (e x)).val = x.val := by
          dsimp only [e]; simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
        rw [hx]; push_cast; ring
      simp_rw [harg]
      rw [sum_cos_zmod_orthogonality ((k₁.val : ℤ) - (k₂.val : ℤ))]
      have hiff : (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ZMod p) = 0 ↔ k₁ = k₂ := by
        push_cast; rw [sub_eq_zero]
        constructor
        · intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.isLt,
            Nat.mod_eq_of_lt k₂.isLt] at hv
          exact Fin.ext hv
        · intro h; rw [h]
      simp only [hiff]
    have hadd : (∑ s : ZMod p, Real.cos (fourierAngle π k₁ s + fourierAngle π k₂ s)) =
        if k₁ = negFin k₂ then (p : ℝ) else 0 := by
      rw [← Equiv.sum_comp e]
      have harg : ∀ x : Fin p,
          fourierAngle π k₁ (e x) + fourierAngle π k₂ (e x) =
            2 * Real.pi * (x.val : ℝ) * (((k₁.val : ℤ) + (k₂.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
        intro x; unfold fourierAngle
        have hx : (π.symm (e x)).val = x.val := by
          dsimp only [e]; simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
        rw [hx]; push_cast; ring
      simp_rw [harg]
      rw [sum_cos_zmod_orthogonality ((k₁.val : ℤ) + (k₂.val : ℤ))]
      simp only [negFin_eq_iff]
    rw [hsub, hadd]
    split_ifs <;> ring
  have hcos_sin : ∀ k₁ k₂ : Fin p,
      (∑ s : ZMod p, Real.cos (fourierAngle π k₁ s) * Real.sin (fourierAngle π k₂ s)) = 0 := by
    intro k₁ k₂
    have hpt : ∀ s : ZMod p,
        Real.cos (fourierAngle π k₁ s) * Real.sin (fourierAngle π k₂ s) =
          (1 / 2 : ℝ) * (Real.sin (fourierAngle π k₁ s + fourierAngle π k₂ s) -
            Real.sin (fourierAngle π k₁ s - fourierAngle π k₂ s)) := by
      intro s; rw [Real.sin_add, Real.sin_sub]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
    let e : Fin p ≃ ZMod p := (zmodEquivFin p).symm.trans π
    have h1 : (∑ s : ZMod p, Real.sin (fourierAngle π k₁ s + fourierAngle π k₂ s)) = 0 := by
      rw [← Equiv.sum_comp e]
      have harg : ∀ x : Fin p,
          fourierAngle π k₁ (e x) + fourierAngle π k₂ (e x) =
            2 * Real.pi * (x.val : ℝ) * (((k₁.val : ℤ) + (k₂.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
        intro x; unfold fourierAngle
        have hx : (π.symm (e x)).val = x.val := by
          dsimp only [e]; simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
        rw [hx]; push_cast; ring
      simp_rw [harg]
      exact sum_sin_zmod_eq_zero ((k₁.val : ℤ) + (k₂.val : ℤ))
    have h2 : (∑ s : ZMod p, Real.sin (fourierAngle π k₁ s - fourierAngle π k₂ s)) = 0 := by
      rw [← Equiv.sum_comp e]
      have harg : ∀ x : Fin p,
          fourierAngle π k₁ (e x) - fourierAngle π k₂ (e x) =
            2 * Real.pi * (x.val : ℝ) * (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
        intro x; unfold fourierAngle
        have hx : (π.symm (e x)).val = x.val := by
          dsimp only [e]; simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
        rw [hx]; push_cast; ring
      simp_rw [harg]
      exact sum_sin_zmod_eq_zero ((k₁.val : ℤ) - (k₂.val : ℤ))
    rw [h1, h2]; ring
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · -- proj_idem
    intro v
    funext i
    unfold fourierSymProj
    dsimp only
    by_cases hr : ((pairIdxEquiv p).symm i).2.val = 0
    · simp only [hr, ↓reduceIte, Equiv.symm_apply_apply, Fin.val_zero, negFin_negFin]
      ring
    · simp only [hr, ↓reduceIte, Equiv.symm_apply_apply, Fin.val_one,
        show (1 : ℕ) ≠ 0 by decide, negFin_negFin]
      ring
  · -- proj_linear
    intro a b u v
    funext i
    unfold fourierSymProj
    dsimp only
    by_cases hr : ((pairIdxEquiv p).symm i).2.val = 0 <;> simp only [hr, ↓reduceIte] <;> ring
  · -- gram_eq
    intro v j
    rw [one_mul]
    have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]; push_cast; ring
    rw [hcard]
    have hsum_pair : ∀ f : ZMod p → ℝ,
        (∑ x : ZMod p × ZMod p, f (relabelTarget π x)) = (p : ℝ) * ∑ s : ZMod p, f s := by
      intro f
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : ZMod p, (∑ b : ZMod p, f (relabelTarget π (a, b))) = ∑ s : ZMod p, f s := by
        intro a
        let eRow : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_row_bijective π a)
        exact Equiv.sum_comp eRow f
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hfeat_s : ∀ (x : ZMod p × ZMod p) (i : Fin (2 * p)),
        fourierFeatureMap π x i =
          let qr := (pairIdxEquiv p).symm i
          if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 (relabelTarget π x))
          else Real.sin (fourierAngle π qr.1 (relabelTarget π x)) := by
      intro x i
      rcases x with ⟨a, b⟩
      unfold fourierFeatureMap
      dsimp only
      rw [cos_fourierAngle_relabelTarget, sin_fourierAngle_relabelTarget]
    simp_rw [hfeat_s]
    rw [hsum_pair (fun s =>
      (∑ j' : Fin (2 * p), v j' *
        (if ((pairIdxEquiv p).symm j').2.val = 0 then
          Real.cos (fourierAngle π ((pairIdxEquiv p).symm j').1 s)
        else Real.sin (fourierAngle π ((pairIdxEquiv p).symm j').1 s))) *
      (if ((pairIdxEquiv p).symm j).2.val = 0 then
        Real.cos (fourierAngle π ((pairIdxEquiv p).symm j).1 s)
      else Real.sin (fourierAngle π ((pairIdxEquiv p).symm j).1 s)))]
    obtain ⟨⟨k, r⟩, rfl⟩ : ∃ qr, j = pairIdxEquiv p qr :=
      ⟨(pairIdxEquiv p).symm j, ((pairIdxEquiv p).apply_symm_apply j).symm⟩
    have hswap :
        (∑ s : ZMod p,
          (∑ j' : Fin (2 * p), v j' *
            (if ((pairIdxEquiv p).symm j').2.val = 0 then
              Real.cos (fourierAngle π ((pairIdxEquiv p).symm j').1 s)
            else Real.sin (fourierAngle π ((pairIdxEquiv p).symm j').1 s))) *
          (if r.val = 0 then Real.cos (fourierAngle π k s) else Real.sin (fourierAngle π k s))) =
        ∑ k' : Fin p,
          (v (pairIdxEquiv p (k', 0)) *
            (∑ s : ZMod p, Real.cos (fourierAngle π k' s) *
              (if r.val = 0 then Real.cos (fourierAngle π k s)
               else Real.sin (fourierAngle π k s))) +
           v (pairIdxEquiv p (k', 1)) *
            (∑ s : ZMod p, Real.sin (fourierAngle π k' s) *
              (if r.val = 0 then Real.cos (fourierAngle π k s)
               else Real.sin (fourierAngle π k s)))) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, ← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Fin.sum_univ_two]
      simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, mul_assoc, ← Finset.mul_sum]
    simp only [Equiv.symm_apply_apply]
    rw [hswap]
    rcases (show r = 0 ∨ r = 1 by fin_cases r <;> simp) with rfl | rfl
    · simp only [Fin.val_zero, ↓reduceIte, fourierSymProj, Equiv.symm_apply_apply]
      have hterm : ∀ k' : Fin p,
          v (pairIdxEquiv p (k', 0)) *
            (∑ s : ZMod p, Real.cos (fourierAngle π k' s) * Real.cos (fourierAngle π k s)) +
          v (pairIdxEquiv p (k', 1)) *
            (∑ s : ZMod p, Real.sin (fourierAngle π k' s) * Real.cos (fourierAngle π k s)) =
          ((p : ℝ) / 2) *
            ((if k' = k then v (pairIdxEquiv p (k, 0)) else 0) +
             (if k' = negFin k then v (pairIdxEquiv p (negFin k, 0)) else 0)) := by
        intro k'
        have hcs : (∑ s : ZMod p, Real.sin (fourierAngle π k' s) * Real.cos (fourierAngle π k s)) = 0 := by
          have hsw : ∀ s : ZMod p,
              Real.sin (fourierAngle π k' s) * Real.cos (fourierAngle π k s) =
                Real.cos (fourierAngle π k s) * Real.sin (fourierAngle π k' s) := fun _ => mul_comm _ _
          simp_rw [hsw]
          exact hcos_sin k k'
        rw [hcos_cos k' k, hcs, mul_zero, add_zero]
        split_ifs with h1 h2 h3
        · rw [← h2, ← h1]; ring
        · rw [h1]; ring
        · rw [h3]; ring
        · ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hp_ne]
    · simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, fourierSymProj,
        Equiv.symm_apply_apply]
      have hterm : ∀ k' : Fin p,
          v (pairIdxEquiv p (k', 0)) *
            (∑ s : ZMod p, Real.cos (fourierAngle π k' s) * Real.sin (fourierAngle π k s)) +
          v (pairIdxEquiv p (k', 1)) *
            (∑ s : ZMod p, Real.sin (fourierAngle π k' s) * Real.sin (fourierAngle π k s)) =
          ((p : ℝ) / 2) *
            ((if k' = k then v (pairIdxEquiv p (k, 1)) else 0) -
             (if k' = negFin k then v (pairIdxEquiv p (negFin k, 1)) else 0)) := by
        intro k'
        rw [hcos_sin k' k, hsin_sin k' k, mul_zero, zero_add]
        split_ifs with h1 h2 h3
        · rw [← h2, ← h1]; ring
        · rw [h1]; ring
        · rw [h3]; ring
        · ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hp_ne]
  · -- pred_proj
    intro v x
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    conv_rhs => rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    let eNeg : Fin p ≃ Fin p :=
      { toFun := negFin, invFun := negFin, left_inv := negFin_negFin, right_inv := negFin_negFin }
    have hcos_eq :
        (∑ k : Fin p, fourierSymProj v (pairIdxEquiv p (k, 0)) *
          fourierFeatureMap π x (pairIdxEquiv p (k, 0))) =
        ∑ k : Fin p, v (pairIdxEquiv p (k, 0)) *
          fourierFeatureMap π x (pairIdxEquiv p (k, 0)) := by
      have hpt : ∀ k : Fin p,
          fourierSymProj v (pairIdxEquiv p (k, 0)) *
            fourierFeatureMap π x (pairIdxEquiv p (k, 0)) =
          (1 / 2 : ℝ) * (v (pairIdxEquiv p (k, 0)) *
              Real.cos (fourierAngle π k (relabelTarget π x))) +
          (1 / 2 : ℝ) * (v (pairIdxEquiv p (negFin k, 0)) *
              Real.cos (fourierAngle π (negFin k) (relabelTarget π x))) := by
        intro k
        rcases x with ⟨a, b⟩
        unfold fourierSymProj fourierFeatureMap
        simp only [Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte]
        rw [← cos_fourierAngle_relabelTarget, cos_fourierAngle_negFin]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hreidx :
          (∑ k : Fin p, v (pairIdxEquiv p (negFin k, 0)) *
            Real.cos (fourierAngle π (negFin k) (relabelTarget π x))) =
          ∑ k : Fin p, v (pairIdxEquiv p (k, 0)) *
            Real.cos (fourierAngle π k (relabelTarget π x)) :=
        Equiv.sum_comp eNeg (fun k => v (pairIdxEquiv p (k, 0)) *
          Real.cos (fourierAngle π k (relabelTarget π x)))
      rw [hreidx]
      have hrhs :
          (∑ k : Fin p, v (pairIdxEquiv p (k, 0)) *
            fourierFeatureMap π x (pairIdxEquiv p (k, 0))) =
          ∑ k : Fin p, v (pairIdxEquiv p (k, 0)) *
            Real.cos (fourierAngle π k (relabelTarget π x)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases x with ⟨a, b⟩
        unfold fourierFeatureMap
        simp only [Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte]
        rw [cos_fourierAngle_relabelTarget]
      rw [hrhs]; ring
    have hsin_eq :
        (∑ k : Fin p, fourierSymProj v (pairIdxEquiv p (k, 1)) *
          fourierFeatureMap π x (pairIdxEquiv p (k, 1))) =
        ∑ k : Fin p, v (pairIdxEquiv p (k, 1)) *
          fourierFeatureMap π x (pairIdxEquiv p (k, 1)) := by
      have hpt : ∀ k : Fin p,
          fourierSymProj v (pairIdxEquiv p (k, 1)) *
            fourierFeatureMap π x (pairIdxEquiv p (k, 1)) =
          (1 / 2 : ℝ) * (v (pairIdxEquiv p (k, 1)) *
              Real.sin (fourierAngle π k (relabelTarget π x))) +
          (1 / 2 : ℝ) * (v (pairIdxEquiv p (negFin k, 1)) *
              Real.sin (fourierAngle π (negFin k) (relabelTarget π x))) := by
        intro k
        rcases x with ⟨a, b⟩
        unfold fourierSymProj fourierFeatureMap
        simp only [Equiv.symm_apply_apply, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [← sin_fourierAngle_relabelTarget, sin_fourierAngle_negFin]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hreidx :
          (∑ k : Fin p, v (pairIdxEquiv p (negFin k, 1)) *
            Real.sin (fourierAngle π (negFin k) (relabelTarget π x))) =
          ∑ k : Fin p, v (pairIdxEquiv p (k, 1)) *
            Real.sin (fourierAngle π k (relabelTarget π x)) :=
        Equiv.sum_comp eNeg (fun k => v (pairIdxEquiv p (k, 1)) *
          Real.sin (fourierAngle π k (relabelTarget π x)))
      rw [hreidx]
      have hrhs :
          (∑ k : Fin p, v (pairIdxEquiv p (k, 1)) *
            fourierFeatureMap π x (pairIdxEquiv p (k, 1))) =
          ∑ k : Fin p, v (pairIdxEquiv p (k, 1)) *
            Real.sin (fourierAngle π k (relabelTarget π x)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases x with ⟨a, b⟩
        unfold fourierFeatureMap
        simp only [Equiv.symm_apply_apply, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [sin_fourierAngle_relabelTarget]
      rw [hrhs]; ring
    rw [hcos_eq, hsin_eq]

/-- Exact Task-1 normalized Fourier readout matrix `W*_1 c (k, r) = (1/p) * (cos/sin)(θ_k c)`. -/
def fourierTask1Readout (π : Equiv.Perm (ZMod p)) (c : ZMod p) (i : Fin (2 * p)) : ℝ :=
  let qr := (pairIdxEquiv p).symm i
  if qr.2.val = 0 then (1 / (p : ℝ)) * Real.cos (fourierAngle π qr.1 c)
  else (1 / (p : ℝ)) * Real.sin (fourierAngle π qr.1 c)

/-- Exact Task-2 composed Fourier readout matrix `W*_2 = foldModMatrix * W*_1`. -/
def fourierTask2Readout (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (y : ZMod q) (i : Fin (2 * p)) : ℝ :=
  ∑ c : ZMod p, foldModMatrix p q π_in π_out y c * fourierTask1Readout π_in c i

theorem fourierTask1Readout_proj (π : Equiv.Perm (ZMod p)) (c : ZMod p) :
    fourierSymProj (fourierTask1Readout π c) = fourierTask1Readout π c := by
  funext i
  unfold fourierSymProj fourierTask1Readout
  dsimp only
  by_cases hr : ((pairIdxEquiv p).symm i).2.val = 0
  · simp only [hr, ↓reduceIte, Equiv.symm_apply_apply, Fin.val_zero, cos_fourierAngle_negFin]
    ring
  · simp only [hr, ↓reduceIte, Equiv.symm_apply_apply, Fin.val_one,
      show (1 : ℕ) ≠ 0 by decide, sin_fourierAngle_negFin]
    ring

theorem fourierTask1Readout_realizes (π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) (c : ZMod p) :
    (if c = relabelTarget π x then (1 : ℝ) else 0) =
      spectralPred (fourierFeatureMap π) (fourierTask1Readout π) x c := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rcases x with ⟨a, b⟩
  unfold spectralPred
  rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  have hpair : ∀ k : Fin p,
      (∑ r : Fin 2, fourierTask1Readout π c (pairIdxEquiv p (k, r)) *
        fourierFeatureMap π (a, b) (pairIdxEquiv p (k, r))) =
      (1 / (p : ℝ)) * Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
    intro k
    rw [Fin.sum_univ_two]
    unfold fourierTask1Readout fourierFeatureMap
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    rw [Real.cos_sub]
    ring
  simp_rw [hpair, ← Finset.mul_sum, sum_cos_fourierAngle_sub]
  by_cases h : c = relabelTarget π (a, b) <;> simp [h, hp_ne]

theorem fourierTask2Readout_proj (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (y : ZMod q) :
    fourierSymProj (fourierTask2Readout π_in π_out y) = fourierTask2Readout π_in π_out y := by
  funext i
  unfold fourierSymProj fourierTask2Readout
  dsimp only
  by_cases hr : ((pairIdxEquiv p).symm i).2.val = 0
  · simp only [hr, ↓reduceIte]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 := congrFun (fourierTask1Readout_proj π_in c) i
    unfold fourierSymProj at h1
    simp only [hr, ↓reduceIte] at h1
    rw [← h1]; ring
  · simp only [hr, ↓reduceIte]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 := congrFun (fourierTask1Readout_proj π_in c) i
    unfold fourierSymProj at h1
    simp only [hr, ↓reduceIte] at h1
    rw [← h1]; ring

theorem fourierTask2Readout_realizes (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (x : ZMod p × ZMod p) (y : ZMod q) :
    (if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
        π_in π_out x then (1 : ℝ) else 0) =
      spectralPred (fourierFeatureMap π_in) (fourierTask2Readout π_in π_out) x y := by
  rw [← relabelFoldTarget_eq_relabelFoldedTarget]
  have hcomp := compose_exact_logits_with_foldMod π_in π_out
    (fun z c => spectralPred (fourierFeatureMap π_in) (fourierTask1Readout π_in) z c) 1
    (fun a b s => (fourierTask1Readout_realizes π_in (a, b) s).symm) x.1 x.2 y
  rw [← hcomp]
  unfold foldModHead spectralPred fourierTask2Readout
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring

/-- Extracted `2 * p`-dimensional Fourier feature vector of `fourierQuadMLP π`. -/
def quadFourierFeatures (π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) (i : Fin (2 * p)) : ℝ :=
  let qr := (pairIdxEquiv p).symm i
  if qr.2.val = 0 then quadCosCoord (fourierQuadMLP π) x qr.1
  else quadSinCoord (fourierQuadMLP π) x qr.1

/-- All three architecture families' internal representations coincide identically with
`fourierFeatureMap π`! -/
theorem quadFourierFeatures_eq_fourierFeatureMap (π : Equiv.Perm (ZMod p)) :
    quadFourierFeatures π = fourierFeatureMap π := by
  have hrep := quadMLP_internal_fourier_rep π
  funext x i
  rcases x with ⟨a, b⟩
  unfold quadFourierFeatures fourierFeatureMap
  dsimp only
  by_cases hr : ((pairIdxEquiv p).symm i).2.val = 0
  · simp only [hr, ↓reduceIte, hrep.1]
  · simp only [hr, ↓reduceIte, hrep.2.1]

theorem attnHidden_eq_fourierFeatureMap (π : Equiv.Perm (ZMod p)) :
    attnHidden (fourierOneLayerAttn π) = fourierFeatureMap π := by
  have hrep := (transformer_internal_fourier_rep π).2.2.1
  funext x i
  rcases x with ⟨a, b⟩
  obtain ⟨⟨k, r⟩, rfl⟩ : ∃ qr, i = pairIdxEquiv p qr :=
    ⟨(pairIdxEquiv p).symm i, ((pairIdxEquiv p).apply_symm_apply i).symm⟩
  unfold fourierFeatureMap
  simp only [Equiv.symm_apply_apply]
  fin_cases r
  · simp only [↓reduceIte]; exact (hrep a b k).1
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact (hrep a b k).2

theorem selectiveSSMState_eq_fourierFeatureMap (π : Equiv.Perm (ZMod p)) :
    selectiveSSMState (fourierSelectiveSSM π) = fourierFeatureMap π := by
  funext x i
  rcases x with ⟨a, b⟩
  have hrep := (selectiveSSM_final_state π a b).1
  obtain ⟨⟨k, r⟩, rfl⟩ : ∃ qr, i = pairIdxEquiv p qr :=
    ⟨(pairIdxEquiv p).symm i, ((pairIdxEquiv p).apply_symm_apply i).symm⟩
  unfold fourierFeatureMap
  simp only [Equiv.symm_apply_apply]
  fin_cases r
  · simp only [↓reduceIte]; exact (hrep k).1
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact (hrep k).2

/-- **Architecture A (`QuadMLP`) × Task 1 Exact Multi-Step Spectral Head GD Convergence (`R_solved`):**
trains the linear readout head from zero init `W₀ = 0` under full-population (`p²`-input)
weight-decayed squared loss on the **frozen `π`-aligned Fourier feature backbone**
`quadFourierFeatures π`. Converges in explicit finite time to `(1 / (1 + wd)) • fourierTask1Readout π`
with `‖W(t) - W_wd*‖² ≤ ε`, excess loss `≤ ((1+wd)/2) ε`, AND exact zero 0-1 classification error
on ALL `p²` inputs once `t > log 2 / (η * (1 + wd))`. -/
theorem quadMLP_gd_exact_convergence_task1 (π : Equiv.Perm (ZMod p))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ c : ZMod p, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (quadFourierFeatures π)
        (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
        (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) ≤ ε ∧
    spectralLoss (quadFourierFeatures π)
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (spectralGDTrajectory (quadFourierFeatures π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss (quadFourierFeatures π)
        (fun x c => if c = relabelTarget π x then 1 else 0) wd
        (fun c j => (1 / (1 + wd)) * fourierTask1Readout π c j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred (quadFourierFeatures π)
        (spectralGDTrajectory (quadFourierFeatures π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (quadFourierFeatures π)
        (spectralGDTrajectory (quadFourierFeatures π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x)) := by
  rw [quadFourierFeatures_eq_fourierFeatureMap]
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

/-- **Architecture A (`QuadMLP`) × Task 2 Exact Multi-Step Spectral Head GD Convergence (`R_solved`):**
trains the linear readout head under full-population (`p²`-input) weight-decayed squared loss on
the **frozen `π_in`-aligned Fourier feature backbone** `quadFourierFeatures π_in`. Converges in
explicit finite time to `(1 / (1 + wd)) • (foldModMatrix * W*_1)` with exact zero 0-1
classification error on ALL `p²` inputs for `relabelFoldedTarget π_in π_out`. -/
theorem quadMLP_gd_exact_convergence_task2 (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (quadFourierFeatures π_in)
        (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t y j -
        (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
    spectralLoss (quadFourierFeatures π_in)
        (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out x then 1 else 0) wd
        (spectralGDTrajectory (quadFourierFeatures π_in)
          (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) -
      spectralLoss (quadFourierFeatures π_in)
        (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out x then 1 else 0) wd
        (fun y j => (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ≤
      ((1 + wd) / 2) * ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q,
      y ≠ OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x →
      spectralPred (quadFourierFeatures π_in)
        (spectralGDTrajectory (quadFourierFeatures π_in)
          (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (quadFourierFeatures π_in)
        (spectralGDTrajectory (quadFourierFeatures π_in)
          (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x)) := by
  rw [quadFourierFeatures_eq_fourierFeatureMap]
  have hG := fourierFeatureMap_isSpectralProjGram π_in
  have hzeroP : ∀ y : ZMod q, fourierSymProj (fun _ : Fin (2 * p) => (0 : ℝ)) = fun _ => 0 := by
    intro _; funext i; unfold fourierSymProj; dsimp only; split_ifs <;> ring
  have hconv := spectral_gd_convergence_time hG (fourierTask2Readout_proj π_in π_out)
    (fourierTask2Readout_realizes π_in π_out) hwd hr0 hr1 hε (fun _ _ => 0) hzeroP t ht_eps
  have hcls := spectral_gd_zero_class_error_after_T hG
    (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out)
    (fourierTask2Readout_proj π_in π_out) (fourierTask2Readout_realizes π_in π_out)
    hwd hr0 hr1 (B₀ := 1 / (1 + wd)) (by positivity) (fun _ _ => 0)
    (fun x y => by
      unfold spectralPred
      simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
      by_cases h : y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out x
      · simp only [h, ↓reduceIte, mul_one]
        rw [abs_of_nonneg (by positivity)]
      · simp only [h, ↓reduceIte, mul_zero, abs_zero]
        positivity)
    t (by
      have harg : 2 * (1 / (1 + wd)) * (1 + wd) / 1 = 2 := by
        have hne : (1 : ℝ) + wd ≠ 0 := by linarith
        field_simp [hne]
      rwa [harg])
  exact ⟨hconv.1, hconv.2, hcls⟩

/-- **Architecture B (`OneLayerAttention` bilinear attention) × Task 1 Exact Multi-Step Spectral
Head GD Convergence (`R_solved`):** trains the linear readout head under full-population (`p²`-input)
weight-decayed squared loss on the frozen `π`-aligned Fourier attention features
`attnHidden (fourierOneLayerAttn π)`. -/
theorem transformer_gd_exact_convergence_task1 (π : Equiv.Perm (ZMod p))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ c : ZMod p, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (attnHidden (fourierOneLayerAttn π))
        (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
        (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) ≤ ε ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred (attnHidden (fourierOneLayerAttn π))
        (spectralGDTrajectory (attnHidden (fourierOneLayerAttn π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (attnHidden (fourierOneLayerAttn π))
        (spectralGDTrajectory (attnHidden (fourierOneLayerAttn π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x)) := by
  rw [attnHidden_eq_fourierFeatureMap]
  have h := quadMLP_gd_exact_convergence_task1 π hwd hr0 hr1 hε t ht_eps ht_cls
  rw [quadFourierFeatures_eq_fourierFeatureMap] at h
  exact ⟨h.1, h.2.2⟩

/-- **Architecture B (`OneLayerAttention` bilinear attention) × Task 2 Exact Multi-Step Spectral
Head GD Convergence (`R_solved`):** trains the linear readout head under full-population (`p²`-input)
weight-decayed squared loss on the frozen `π_in`-aligned Fourier attention features
`attnHidden (fourierOneLayerAttn π_in)`. -/
theorem transformer_gd_exact_convergence_task2 (π_in : Equiv.Perm (ZMod p))
    (π_out : Equiv.Perm (ZMod q))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (attnHidden (fourierOneLayerAttn π_in))
        (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t y j -
        (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q,
      y ≠ OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x →
      spectralPred (attnHidden (fourierOneLayerAttn π_in))
        (spectralGDTrajectory (attnHidden (fourierOneLayerAttn π_in))
          (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (attnHidden (fourierOneLayerAttn π_in))
        (spectralGDTrajectory (attnHidden (fourierOneLayerAttn π_in))
          (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x)) := by
  rw [attnHidden_eq_fourierFeatureMap]
  have h := quadMLP_gd_exact_convergence_task2 π_in π_out hwd hr0 hr1 hε t ht_eps ht_cls
  rw [quadFourierFeatures_eq_fourierFeatureMap] at h
  exact ⟨h.1, h.2.2⟩

/-- **Architecture C (`SelectiveSSM`) × Task 1 Exact Multi-Step Spectral Head GD Convergence
(`R_solved`):** trains the linear readout head under full-population (`p²`-input) weight-decayed
squared loss on the frozen `π`-aligned Fourier SSM state `selectiveSSMState (fourierSelectiveSSM π)`. -/
theorem selectiveSSM_gd_exact_convergence_task1 (π : Equiv.Perm (ZMod p))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ c : ZMod p, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (selectiveSSMState (fourierSelectiveSSM π))
        (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
        (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) ≤ ε ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred (selectiveSSMState (fourierSelectiveSSM π))
        (spectralGDTrajectory (selectiveSSMState (fourierSelectiveSSM π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (selectiveSSMState (fourierSelectiveSSM π))
        (spectralGDTrajectory (selectiveSSMState (fourierSelectiveSSM π))
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x)) := by
  rw [selectiveSSMState_eq_fourierFeatureMap]
  have h := quadMLP_gd_exact_convergence_task1 π hwd hr0 hr1 hε t ht_eps ht_cls
  rw [quadFourierFeatures_eq_fourierFeatureMap] at h
  exact ⟨h.1, h.2.2⟩

/-- **Architecture C (`SelectiveSSM`) × Task 2 Exact Multi-Step Spectral Head GD Convergence
(`R_solved`):** trains the linear readout head under full-population (`p²`-input) weight-decayed
squared loss on the frozen `π_in`-aligned Fourier SSM state
`selectiveSSMState (fourierSelectiveSSM π_in)`. -/
theorem selectiveSSM_gd_exact_convergence_task2 (π_in : Equiv.Perm (ZMod p))
    (π_out : Equiv.Perm (ZMod q))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (selectiveSSMState (fourierSelectiveSSM π_in))
        (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t y j -
        (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q,
      y ≠ OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x →
      spectralPred (selectiveSSMState (fourierSelectiveSSM π_in))
        (spectralGDTrajectory (selectiveSSMState (fourierSelectiveSSM π_in))
          (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (selectiveSSMState (fourierSelectiveSSM π_in))
        (spectralGDTrajectory (selectiveSSMState (fourierSelectiveSSM π_in))
          (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x)) := by
  rw [selectiveSSMState_eq_fourierFeatureMap]
  have h := quadMLP_gd_exact_convergence_task2 π_in π_out hwd hr0 hr1 hε t ht_eps ht_cls
  rw [quadFourierFeatures_eq_fourierFeatureMap] at h
  exact ⟨h.1, h.2.2⟩

end ConcreteArchitectureConvergence

end SpectralGDDynamics

/-! ### Part 3B: Momentum-SGD Contraction, AdamW vs. Adam Decay Separation, & Sign-AdamW Convergence -/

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

/-- Helper: exact eigen-decomposition geometric contraction of the 2×2 overdamped Momentum-SGD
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
`0 < η * (α + wd) < (1 - β)² / 4`, starting from `P`-aligned `(W₀, V₀)` (e.g. `W₀ = 0, V₀ = 0`),
the exact 2×2 companion matrix has distinct real eigenvalues `0 ≤ λ₁ < λ₂ < 1 - η * (α + wd) / 2 < 1`,
yielding exact geometric convergence of BOTH parameter error `|w_t - W_wd*|` and velocity `|η v_t|`
at rate `(1 - η * (α + wd) / 2) ^ t`! -/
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
on ANY spurious / null-space coordinate `j : J` whose gradient is `0` (`∀ t w, grad t w j = 0`),
starting from zero moments (`st₀.m1 j = 0`, `st₀.v2 j = 0`), decoupled AdamW with `0 < η * wd < 1`
decays `|θ_j(t)| = (1 - η * wd)^t * |θ_j(0)| → 0` exponentially, reaching `|θ_j(t)| ≤ δ` for every
`t ≥ Real.log (|θ_j(0)| / δ) / (η * wd)`. -/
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
under the exact same zero-gradient spurious coordinate hypothesis (`∀ t w, grad t w j = 0`,
`st₀.m1 j = 0`, `st₀.v2 j = 0`), standard Adam (`wd = 0`) NEVER decays spurious weights:
`θ_j(t) = θ_j(0)` for ALL `t : ℕ`! -/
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

/-- One decoupled sign-AdamW coordinate step:
`θ'(j) = (1 - η * wd) * θ(j) - η * sign(θ(j) - w*(j))`. -/
def adamWSignStep {J : Type*} (η wd : ℝ) (w_star θ : J → ℝ) (j : J) : ℝ :=
  (1 - η * wd) * θ j - η * (if w_star j < θ j then (1 : ℝ) else if θ j < w_star j then -1 else 0)

/-- Multi-step decoupled sign-AdamW trajectory. -/
def adamWSignTrajectory {J : Type*} (η wd : ℝ) (w_star θ₀ : J → ℝ) : ℕ → (J → ℝ)
  | 0 => θ₀
  | t + 1 => adamWSignStep η wd w_star (adamWSignTrajectory η wd w_star θ₀ t)

/-- **Decoupled Sign-AdamW Finite-Time Entry & Permanent Trapping (`adamW_sign_finite_time_convergence`):**
whenever `0 < η`, `0 ≤ wd`, `η * wd < 1`, `0 ≤ δ < 1`, and `wd * |w_star j| ≤ δ` (in particular
`δ = 0` when `wd = 0` giving exact `η`-ball convergence in `⌈|θ₀ j - w_star j| / η⌉₊` steps, and
`δ = 1/2` giving `(3/2) * η`-ball convergence under decoupled weight decay), the trajectory enters
the `(1 + δ) * η`-ball around `w_star j` within `⌈|θ₀ j - w_star j| / ((1 - δ) * η)⌉₊` steps and
stays trapped inside it for ALL subsequent steps! -/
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
    dsimp only [adamWSignStep]
    simp only [hx, ↓reduceIte, mul_one]
    have he_pos : 0 < x - w_star j := by linarith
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
    dsimp only [adamWSignStep]
    have hnot : ¬ (w_star j < x) := not_lt.mpr (le_of_lt hx)
    simp only [hnot, hx, ↓reduceIte]
    have he_neg : x - w_star j < 0 := by linarith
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
      rw [← heq]
      simp only [lt_irrefl, ↓reduceIte, mul_zero, sub_zero]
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

/-! ### Part 3C: Nonlinear Balanced 2-Layer Feature-Learning Dynamics & Internal Representation Emergence -/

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
cubic trajectory stays strictly positive, monotonically nondecreasing, and bounded above by `√s*`
at every step `t : ℕ`. -/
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

/-- **Two-Phase Saddle-Escape Grokking Delay & Convergence Time (`balanced_twoLayer_escape_and_convergence_time`):**
under balanced small initialization `0 < a₀` with `a₀² < s* / 2`, `0 < s*`, `0 < η`, `η * s* ≤ 1 / 2`,
and target precision `0 < ε`, let
`T₁ = ⌈log(√(s*/2) / a₀) / log(1 + η s*/2)⌉₊ + 1` and `T₂ = ⌈log(s* / (2 ε)) / (η s*)⌉₊`.
Proves ALL FOUR nonlinear feature-learning phase-transition laws:
1. **Small-init plateau / grokking delay lower bound (`Ω(log(1/a₀) / (η s*))`):**
   for every `t < log(√(s*/2) / a₀) / (η s*)`, `a(t)² < s* / 2`.
2. **Saddle-escape upper bound (`O(log(1/a₀) / (η s*))`):**
   for every `t ≥ T₁`, `a(t)² ≥ s* / 2`.
3. **Post-escape Phase-2 geometric contraction:**
   for every `k : ℕ`, `0 ≤ s* - a(T₁ + k)² ≤ (1 - η s*)^k * (s* / 2)`.
4. **Total two-phase convergence (`T₁ + T₂`):**
   for every `t ≥ T₁ + T₂`, `|a(t) * b(t) - s*| ≤ ε`. -/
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
  -- Part 1: Lower-bound plateau / grokking delay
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
  -- Part 2: Saddle-escape upper bound at T₁ (and all t ≥ T₁)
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
  -- Part 3: Phase-2 geometric contraction after T₁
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
  -- Part 4: Total two-phase convergence time T₁ + T₂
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

section RepresentationEmergence

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Hidden Fourier representation of the nonlinear 2-layer balanced Fourier network `st`. -/
def balancedFourierHidden (π : Equiv.Perm (ZMod p)) (st : TwoLayerFactorState (Fin p))
    (x : ZMod p × ZMod p) (i : Fin (2 * p)) : ℝ :=
  st.a ((pairIdxEquiv p).symm i).1 * fourierFeatureMap π x i

/-- Output logits of the nonlinear 2-layer balanced Fourier network `st`. -/
def balancedFourierLogits (π : Equiv.Perm (ZMod p)) (st : TwoLayerFactorState (Fin p))
    (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ i : Fin (2 * p), st.b ((pairIdxEquiv p).symm i).1 *
    fourierTask1Readout π c i * balancedFourierHidden π st x i

omit [NeZero p] in
theorem balancedFourierLogits_eq (π : Equiv.Perm (ZMod p)) (st : TwoLayerFactorState (Fin p))
    (a b c : ZMod p) :
    balancedFourierLogits π st (a, b) c =
      (1 / (p : ℝ)) * ∑ k : Fin p,
        (st.a k * st.b k) * Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
  unfold balancedFourierLogits balancedFourierHidden
  rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  unfold fourierTask1Readout fourierFeatureMap
  simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide]
  rw [Real.cos_sub]
  ring

/-- **Exact Population Loss = Factorized Mode Loss Identity:**
for conjugate-symmetric mode amplitudes (`a (-k) = a k`, `b (-k) = b k`), the full-population
squared one-hot loss of the nonlinear 2-layer Fourier network across all `p²` inputs equals
`(1 / p) * factorModeLoss (fun _ => 1) st` identically! -/
theorem balancedFourier_popLoss_eq_factorModeLoss (π : Equiv.Perm (ZMod p))
    (st : TwoLayerFactorState (Fin p))
    (ha_sym : ∀ k : Fin p, st.a (negFin k) = st.a k)
    (hb_sym : ∀ k : Fin p, st.b (negFin k) = st.b k) :
    (1 / (2 * (p : ℝ) ^ 2)) *
      (∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        (balancedFourierLogits π st (a, b) c - oneHot (relabelTarget π (a, b)) c) ^ 2) =
    (1 / (p : ℝ)) * factorModeLoss (fun _ => 1) st := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  let d : Fin p → ℝ := fun k => st.a k * st.b k - 1
  have hd_sym : ∀ k : Fin p, d (negFin k) = d k := fun k => by
    dsimp only [d]; rw [ha_sym k, hb_sym k]
  have hinner : ∀ a b : ZMod p,
      (∑ c : ZMod p,
        (balancedFourierLogits π st (a, b) c - oneHot (relabelTarget π (a, b)) c) ^ 2) =
      (1 / (p : ℝ)) * ∑ k : Fin p, (d k) ^ 2 := by
    intro a b
    have hdiff : ∀ c : ZMod p,
        balancedFourierLogits π st (a, b) c - oneHot (relabelTarget π (a, b)) c =
          (1 / (p : ℝ)) * ∑ k : Fin p,
            d k * Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
      intro c
      rw [balancedFourierLogits_eq]
      have hoh : oneHot (relabelTarget π (a, b)) c =
          (1 / (p : ℝ)) * ∑ k : Fin p,
            Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
        rw [sum_cos_fourierAngle_sub]
        unfold oneHot
        by_cases h : c = relabelTarget π (a, b) <;> simp [h, hp_ne]
      rw [hoh, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by dsimp only [d]; ring
    simp_rw [hdiff, mul_pow, ← Finset.mul_sum]
    have hsq_expand :
        (∑ c : ZMod p,
          (∑ k : Fin p, d k * Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c)) ^ 2) =
        ∑ k₁ : Fin p, ∑ k₂ : Fin p, d k₁ * d k₂ *
          (∑ c : ZMod p,
            Real.cos (fourierAngle π k₁ a + fourierAngle π k₁ b - fourierAngle π k₁ c) *
            Real.cos (fourierAngle π k₂ a + fourierAngle π k₂ b - fourierAngle π k₂ c)) := by
      have hpt : ∀ c : ZMod p,
          (∑ k : Fin p, d k * Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c)) ^ 2 =
          ∑ k₁ : Fin p, ∑ k₂ : Fin p,
            d k₁ * d k₂ *
              (Real.cos (fourierAngle π k₁ a + fourierAngle π k₁ b - fourierAngle π k₁ c) *
               Real.cos (fourierAngle π k₂ a + fourierAngle π k₂ b - fourierAngle π k₂ c)) := by
        intro c
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => by ring
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => (Finset.mul_sum _ _ _).symm
    have hcos_pair : ∀ k₁ k₂ : Fin p,
        (∑ c : ZMod p,
          Real.cos (fourierAngle π k₁ a + fourierAngle π k₁ b - fourierAngle π k₁ c) *
          Real.cos (fourierAngle π k₂ a + fourierAngle π k₂ b - fourierAngle π k₂ c)) =
        ((p : ℝ) / 2) * ((if k₁ = k₂ then (1 : ℝ) else 0) + (if k₁ = negFin k₂ then 1 else 0)) := by
      intro k₁ k₂
      let s : ZMod p := relabelTarget π (a, b)
      have hreidx : ∀ c : ZMod p,
          Real.cos (fourierAngle π k₁ a + fourierAngle π k₁ b - fourierAngle π k₁ c) *
          Real.cos (fourierAngle π k₂ a + fourierAngle π k₂ b - fourierAngle π k₂ c) =
          Real.cos (fourierAngle π k₁ (π (π.symm s - π.symm c))) *
          Real.cos (fourierAngle π k₂ (π (π.symm s - π.symm c))) := by
        intro c
        have hstep : ∀ k : Fin p,
            Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) =
              Real.cos (fourierAngle π k (π (π.symm s - π.symm c))) := by
          intro k
          have h1 : Real.cos (fourierAngle π k s) =
              Real.cos (fourierAngle π k (π (π.symm s - π.symm c)) + fourierAngle π k c) := by
            have hadd := cos_fourierAngle_relabelTarget π k (π (π.symm s - π.symm c)) c
            have hrt : relabelTarget π (π (π.symm s - π.symm c), c) = s := by
              unfold relabelTarget
              simp
            rwa [hrt] at hadd
          have h2 : Real.sin (fourierAngle π k s) =
              Real.sin (fourierAngle π k (π (π.symm s - π.symm c)) + fourierAngle π k c) := by
            have hadd := sin_fourierAngle_relabelTarget π k (π (π.symm s - π.symm c)) c
            have hrt : relabelTarget π (π (π.symm s - π.symm c), c) = s := by
              unfold relabelTarget
              simp
            rwa [hrt] at hadd
          rw [Real.cos_sub, ← cos_fourierAngle_relabelTarget, ← sin_fourierAngle_relabelTarget]
          change Real.cos (fourierAngle π k s) * Real.cos (fourierAngle π k c) +
            Real.sin (fourierAngle π k s) * Real.sin (fourierAngle π k c) = _
          rw [h1, h2, Real.cos_add, Real.sin_add]
          have hsq := Real.cos_sq_add_sin_sq (fourierAngle π k c)
          linear_combination Real.cos (fourierAngle π k (π (π.symm s - π.symm c))) * hsq
        rw [hstep k₁, hstep k₂]
      simp_rw [hreidx]
      let eShift : ZMod p ≃ ZMod p :=
        { toFun := fun c => π (π.symm s - π.symm c)
          invFun := fun z => π (π.symm s - π.symm z)
          left_inv := fun c => by simp
          right_inv := fun z => by simp }
      change (∑ c : ZMod p, Real.cos (fourierAngle π k₁ (eShift c)) *
          Real.cos (fourierAngle π k₂ (eShift c))) = _
      rw [Equiv.sum_comp eShift (fun z => Real.cos (fourierAngle π k₁ z) * Real.cos (fourierAngle π k₂ z))]
      -- Direct evaluation via `sum_cos_zmod_orthogonality`
      have hpt : ∀ z : ZMod p,
          Real.cos (fourierAngle π k₁ z) * Real.cos (fourierAngle π k₂ z) =
            (1 / 2 : ℝ) * (Real.cos (fourierAngle π k₁ z - fourierAngle π k₂ z) +
              Real.cos (fourierAngle π k₁ z + fourierAngle π k₂ z)) := by
        intro z; rw [Real.cos_sub, Real.cos_add]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
      let e : Fin p ≃ ZMod p := (zmodEquivFin p).symm.trans π
      have hsub : (∑ z : ZMod p, Real.cos (fourierAngle π k₁ z - fourierAngle π k₂ z)) =
          if k₁ = k₂ then (p : ℝ) else 0 := by
        rw [← Equiv.sum_comp e]
        have harg : ∀ x : Fin p,
            fourierAngle π k₁ (e x) - fourierAngle π k₂ (e x) =
              2 * Real.pi * (x.val : ℝ) * (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
          intro x; unfold fourierAngle
          have hx : (π.symm (e x)).val = x.val := by
            dsimp only [e]; simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
          rw [hx]; push_cast; ring
        simp_rw [harg]
        rw [sum_cos_zmod_orthogonality ((k₁.val : ℤ) - (k₂.val : ℤ))]
        have hiff : (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ZMod p) = 0 ↔ k₁ = k₂ := by
          push_cast; rw [sub_eq_zero]
          constructor
          · intro h
            have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.isLt,
              Nat.mod_eq_of_lt k₂.isLt] at hv
            exact Fin.ext hv
          · intro h; rw [h]
        simp only [hiff]
      have hadd : (∑ z : ZMod p, Real.cos (fourierAngle π k₁ z + fourierAngle π k₂ z)) =
          if k₁ = negFin k₂ then (p : ℝ) else 0 := by
        rw [← Equiv.sum_comp e]
        have harg : ∀ x : Fin p,
            fourierAngle π k₁ (e x) + fourierAngle π k₂ (e x) =
              2 * Real.pi * (x.val : ℝ) * (((k₁.val : ℤ) + (k₂.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
          intro x; unfold fourierAngle
          have hx : (π.symm (e x)).val = x.val := by
            dsimp only [e]; simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
          rw [hx]; push_cast; ring
        simp_rw [harg]
        rw [sum_cos_zmod_orthogonality ((k₁.val : ℤ) + (k₂.val : ℤ))]
        simp only [negFin_eq_iff]
      rw [hsub, hadd]
      split_ifs <;> ring
    rw [hsq_expand]
    simp_rw [hcos_pair]
    have hdbl :
        (∑ k₁ : Fin p, ∑ k₂ : Fin p, d k₁ * d k₂ *
          ((p : ℝ) / 2 * ((if k₁ = k₂ then (1 : ℝ) else 0) + (if k₁ = negFin k₂ then 1 else 0)))) =
        (p : ℝ) * ∑ k : Fin p, (d k) ^ 2 := by
      have hk1 : ∀ k₁ : Fin p,
          (∑ k₂ : Fin p, d k₁ * d k₂ *
            ((p : ℝ) / 2 * ((if k₁ = k₂ then (1 : ℝ) else 0) + (if k₁ = negFin k₂ then 1 else 0)))) =
          (p : ℝ) * (d k₁) ^ 2 := by
        intro k₁
        have hpt : ∀ k₂ : Fin p,
            d k₁ * d k₂ *
              ((p : ℝ) / 2 * ((if k₁ = k₂ then (1 : ℝ) else 0) + (if k₁ = negFin k₂ then 1 else 0))) =
            ((p : ℝ) / 2) *
              ((if k₂ = k₁ then (d k₁) ^ 2 else 0) + (if k₂ = negFin k₁ then (d k₁) ^ 2 else 0)) := by
          intro k₂
          have hiff1 : (k₁ = k₂) ↔ (k₂ = k₁) := eq_comm
          have hiff2 : (k₁ = negFin k₂) ↔ (k₂ = negFin k₁) := by
            constructor <;> intro h <;> rw [h, negFin_negFin]
          simp only [hiff1, hiff2]
          split_ifs with h1 h2 h3
          · rw [h1]; ring
          · rw [h1]; ring
          · rw [h3, hd_sym]; ring
          · ring
        simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [hk1, ← Finset.mul_sum]
    rw [hdbl]
    field_simp [hp_ne]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  unfold factorModeLoss
  dsimp only [d]
  field_simp [hp_ne]

/-- **Task-1 Internal Discrete Fourier Representation Emergence Theorem (`internal_fourier_rep_emergence_task1`):**
on the restricted tractable slice `R_solved` of `p` decoupled 2-layer Fourier-mode amplitudes
`(a_k, b_k)` trained under full-population (`p²`-input) cubic GD (`twoLayerFactorGDTrajectory η (fun _ => 1) st₀`),
under balanced small initialization `0 < a_min ≤ a₀ k ≤ a_max` (`a_max² < 1/2`), `0 < η ≤ 1/2`,
and target precision `0 < ε < 1/2`, proves:
1. **Small-init saddle-escape plateau delay:** for every `t < log(√(1/2) / a_max) / η`, EVERY
   frequency mode `k : Fin p` remains below half-power `(a_k(t))² < 1/2`.
2. **Internal Fourier representation emergence (`t ≥ T₁ + T₂`):** at EVERY input `x ∈ ZMod p × ZMod p`,
   squared Euclidean alignment error to `fourierFeatureMap π x` is `≤ p * ε²` AND cosine similarity
   is `≥ 1 - ε`. (For genuine cosine-similarity increase starting strictly below `1` at `t = 0`, see
   `nonUniform_internal_fourier_rep_emergence_task1`.)
3. **Exact zero 0-1 classification error on ALL `p²` inputs (`t ≥ T₁ + T₂`).** -/
theorem internal_fourier_rep_emergence_task1 (π : Equiv.Perm (ZMod p))
    (st₀ : TwoLayerFactorState (Fin p)) {η a_min a_max ε : ℝ}
    (hbal : ∀ k : Fin p, st₀.a k = st₀.b k)
    (hη : 0 < η) (hη_le : η ≤ 1 / 2)
    (hamin_pos : 0 < a_min) (hamin_le : ∀ k : Fin p, a_min ≤ st₀.a k)
    (hamax_ge : ∀ k : Fin p, st₀.a k ≤ a_max) (hamax_small : a_max ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∀ t : ℕ, (t : ℝ) < Real.log (Real.sqrt (1 / 2) / a_max) / η →
      ∀ k : Fin p, ((twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ)) st₀ t).a k) ^ 2 < 1 / 2) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_min) / Real.log (1 + η / 2)) + 1 +
      Nat.ceil (Real.log (1 / (2 * ε)) / η) ≤ t →
      ∀ x : ZMod p × ZMod p,
        ∑ i : Fin (2 * p),
          (balancedFourierHidden π (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ)) st₀ t) x i -
            fourierFeatureMap π x i) ^ 2 ≤ (p : ℝ) * ε ^ 2) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_min) / Real.log (1 + η / 2)) + 1 +
      Nat.ceil (Real.log (1 / (2 * ε)) / η) ≤ t →
      ∀ x : ZMod p × ZMod p,
        1 - ε ≤
          (∑ i : Fin (2 * p),
            balancedFourierHidden π (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ)) st₀ t) x i *
              fourierFeatureMap π x i) /
          (Real.sqrt (∑ i : Fin (2 * p),
              (balancedFourierHidden π (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ)) st₀ t) x i) ^ 2) *
            Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2))) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_min) / Real.log (1 + η / 2)) + 1 +
      Nat.ceil (Real.log (1 / (2 * ε)) / η) ≤ t →
      ∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
        balancedFourierLogits π (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ)) st₀ t) x c <
        balancedFourierLogits π (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ)) st₀ t) x
          (relabelTarget π x)) := by
  set traj := twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ)) st₀
  set T₁ : ℕ := Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_min) / Real.log (1 + η / 2)) + 1
  set T₂ : ℕ := Nat.ceil (Real.log (1 / (2 * ε)) / η)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hamax_pos : 0 < a_max := lt_of_lt_of_le hamin_pos (le_trans (hamin_le 0) (hamax_ge 0))
  have hmode : ∀ k : Fin p,
      (∀ t : ℕ, (t : ℝ) < Real.log (Real.sqrt (1 / 2) / a_max) / η → ((traj t).a k) ^ 2 < 1 / 2) ∧
      (∀ t : ℕ, T₁ + T₂ ≤ t →
        0 < (traj t).a k ∧ (traj t).a k ≤ 1 ∧ 1 - ε ≤ (traj t).a k ∧
        |(traj t).a k * (traj t).b k - 1| ≤ ε) := by
    intro k
    have ha0_pos : 0 < st₀.a k := lt_of_lt_of_le hamin_pos (hamin_le k)
    have ha0_small : (st₀.a k) ^ 2 < 1 / 2 := by
      have h1 : (st₀.a k) ^ 2 ≤ a_max ^ 2 :=
        pow_le_pow_left₀ (le_of_lt ha0_pos) (hamax_ge k) 2
      linarith
    have hcore := balanced_twoLayer_escape_and_convergence_time (s_star := fun _ : Fin p => (1 : ℝ))
      st₀ k (hbal k) (by norm_num) hη (by linarith) ha0_pos (by simpa using ha0_small) hε0
    have ha0_le1 : st₀.a k ≤ Real.sqrt 1 := by
      rw [Real.sqrt_one]
      nlinarith
    have hmb := balanced_twoLayer_monotone_bounded (s_star := fun _ : Fin p => (1 : ℝ))
      st₀ k (hbal k) (by norm_num) hη (by linarith) ha0_pos ha0_le1
    constructor
    · intro t ht
      refine hcore.1 t ?_
      have hlog_le : Real.log (Real.sqrt (1 / 2) / a_max) ≤ Real.log (Real.sqrt (1 / 2) / st₀.a k) :=
        Real.log_le_log (div_pos hsqrt_pos hamax_pos)
          (div_le_div_of_nonneg_left (le_of_lt hsqrt_pos) ha0_pos (hamax_ge k))
      have hdiv_le : Real.log (Real.sqrt (1 / 2) / a_max) / η ≤
          Real.log (Real.sqrt (1 / 2) / st₀.a k) / (η * 1) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right hlog_le (le_of_lt hη)
      exact lt_of_lt_of_le ht hdiv_le
    · intro t ht
      have hT1k_le : Nat.ceil (Real.log (Real.sqrt ((1 : ℝ) / 2) / st₀.a k) /
            Real.log (1 + η * 1 / 2)) + 1 ≤ T₁ := by
        dsimp only [T₁]
        have hlog_le : Real.log (Real.sqrt (1 / 2) / st₀.a k) ≤
            Real.log (Real.sqrt (1 / 2) / a_min) :=
          Real.log_le_log (div_pos hsqrt_pos ha0_pos)
            (div_le_div_of_nonneg_left (le_of_lt hsqrt_pos) hamin_pos (hamin_le k))
        have hlog_base_pos : 0 < Real.log (1 + η / 2) := Real.log_pos (by linarith)
        have hdiv : Real.log (Real.sqrt (1 / 2) / st₀.a k) / Real.log (1 + η * 1 / 2) ≤
            Real.log (Real.sqrt (1 / 2) / a_min) / Real.log (1 + η / 2) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_base_pos)
        exact Nat.add_le_add_right (Nat.ceil_mono hdiv) 1
      have hT2k_eq : Nat.ceil (Real.log ((1 : ℝ) / (2 * ε)) / (η * 1)) = T₂ := by
        dsimp only [T₂]; rw [mul_one]
      have hab : |(traj t).a k * (traj t).b k - 1| ≤ ε :=
        hcore.2.2.2 t (by omega)
      have ha_pos : 0 < (traj t).a k := (hmb.1 t).1
      have ha_le1 : (traj t).a k ≤ 1 := by
        cases t with
        | zero => rwa [Real.sqrt_one] at ha0_le1
        | succ m => simpa [Real.sqrt_one] using (hmb.1 m).2.2
      have hbal_t : (traj t).a k = (traj t).b k :=
        (balanced_init_preserved η (fun _ => 1) st₀ k (hbal k) t).1
      have h1_sub : 1 - (traj t).a k ≤ ε := by
        rw [← hbal_t, ← sq] at hab
        have hgap : 1 - ((traj t).a k) ^ 2 ≤ ε := (abs_le.mp hab).1 |> fun h => by linarith
        nlinarith
      exact ⟨ha_pos, ha_le1, by linarith, hab⟩
  have hphi_pair : ∀ (x : ZMod p × ZMod p) (k : Fin p),
      (fourierFeatureMap π x (pairIdxEquiv p (k, 0))) ^ 2 +
      (fourierFeatureMap π x (pairIdxEquiv p (k, 1))) ^ 2 = 1 := by
    intro x k
    unfold fourierFeatureMap
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    exact Real.cos_sq_add_sin_sq _
  refine ⟨fun t ht k => (hmode k).1 t ht, ?_, ?_, ?_⟩
  · -- Squared alignment error `≤ p * ε²`
    intro t ht x
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpair : ∀ k : Fin p,
        (∑ r : Fin 2,
          (balancedFourierHidden π (traj t) x (pairIdxEquiv p (k, r)) -
            fourierFeatureMap π x (pairIdxEquiv p (k, r))) ^ 2) =
        ((traj t).a k - 1) ^ 2 := by
      intro k
      rw [Fin.sum_univ_two]
      unfold balancedFourierHidden
      simp only [Equiv.symm_apply_apply]
      have hsq := hphi_pair x k
      linear_combination ((traj t).a k - 1) ^ 2 * hsq
    simp_rw [hpair]
    calc (∑ k : Fin p, ((traj t).a k - 1) ^ 2)
        ≤ ∑ _k : Fin p, ε ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hm := (hmode k).2 t ht
          have habs : |(traj t).a k - 1| ≤ ε := by
            rw [abs_le]; constructor <;> linarith [hm.2.1, hm.2.2.1]
          nlinarith [abs_le.mp habs]
      _ = (p : ℝ) * ε ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · -- Cosine similarity `≥ 1 - ε`
    intro t ht x
    have hnum : (∑ i : Fin (2 * p), balancedFourierHidden π (traj t) x i * fourierFeatureMap π x i) =
        ∑ k : Fin p, (traj t).a k := by
      rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_two]
      unfold balancedFourierHidden
      simp only [Equiv.symm_apply_apply]
      have hsq := hphi_pair x k
      linear_combination (traj t).a k * hsq
    have hnorm_phi : (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2) = (p : ℝ) := by
      rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
      have h1 : ∀ k : Fin p,
          (∑ r : Fin 2, (fourierFeatureMap π x (pairIdxEquiv p (k, r))) ^ 2) = 1 := by
        intro k; rw [Fin.sum_univ_two]; exact hphi_pair x k
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hnorm_h : (∑ i : Fin (2 * p), (balancedFourierHidden π (traj t) x i) ^ 2) =
        ∑ k : Fin p, ((traj t).a k) ^ 2 := by
      rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_two]
      unfold balancedFourierHidden
      simp only [Equiv.symm_apply_apply]
      have hsq := hphi_pair x k
      linear_combination ((traj t).a k) ^ 2 * hsq
    have hh_pos : 0 < ∑ k : Fin p, ((traj t).a k) ^ 2 :=
      Finset.sum_pos (fun k _ => sq_pos_of_pos ((hmode k).2 t ht).1) ⟨0, Finset.mem_univ 0⟩
    have hh_le_p : ∑ k : Fin p, ((traj t).a k) ^ 2 ≤ (p : ℝ) := by
      calc (∑ k : Fin p, ((traj t).a k) ^ 2)
          ≤ ∑ _k : Fin p, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hm := (hmode k).2 t ht
            nlinarith [hm.1, hm.2.1]
        _ = (p : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hden_pos : 0 < Real.sqrt (∑ k : Fin p, ((traj t).a k) ^ 2) * Real.sqrt (p : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr hh_pos) (Real.sqrt_pos.mpr hp_pos)
    have hden_le_p : Real.sqrt (∑ k : Fin p, ((traj t).a k) ^ 2) * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      calc Real.sqrt (∑ k : Fin p, ((traj t).a k) ^ 2) * Real.sqrt (p : ℝ)
          ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hh_le_p) (Real.sqrt_nonneg _)
        _ = (p : ℝ) := Real.mul_self_sqrt (le_of_lt hp_pos)
    have hnum_ge : (1 - ε) * (p : ℝ) ≤ ∑ k : Fin p, (traj t).a k := by
      calc (1 - ε) * (p : ℝ)
          = ∑ _k : Fin p, (1 - ε) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ k : Fin p, (traj t).a k :=
            Finset.sum_le_sum fun k _ => ((hmode k).2 t ht).2.2.1
    rw [hnum, hnorm_phi, hnorm_h]
    rw [le_div_iff₀ hden_pos]
    exact le_trans (mul_le_mul_of_nonneg_left hden_le_p (by linarith)) hnum_ge
  · -- Exact zero 0-1 classification error on ALL `p²` inputs
    intro t ht x c hc
    rcases x with ⟨a, b⟩
    have herr : ∀ c' : ZMod p,
        |balancedFourierLogits π (traj t) (a, b) c' - oneHot (relabelTarget π (a, b)) c'| ≤ ε := by
      intro c'
      rw [balancedFourierLogits_eq]
      have hoh : oneHot (relabelTarget π (a, b)) c' =
          (1 / (p : ℝ)) * ∑ k : Fin p,
            Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c') := by
        rw [sum_cos_fourierAngle_sub]
        unfold oneHot
        by_cases h : c' = relabelTarget π (a, b) <;> simp [h, ne_of_gt hp_pos]
      rw [hoh, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
      have hsum_le :
          |∑ k : Fin p,
            ((traj t).a k * (traj t).b k *
                Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c') -
              Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c'))| ≤
          (p : ℝ) * ε := by
        calc |∑ k : Fin p,
              ((traj t).a k * (traj t).b k *
                  Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c') -
                Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c'))|
            ≤ ∑ k : Fin p,
              |((traj t).a k * (traj t).b k - 1) *
                Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c')| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              refine Finset.sum_le_sum fun k _ => ?_
              have heq : (traj t).a k * (traj t).b k *
                    Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c') -
                  Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c') =
                  ((traj t).a k * (traj t).b k - 1) *
                    Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c') := by ring
              rw [heq]
          _ ≤ ∑ _k : Fin p, ε := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              have h1 := ((hmode k).2 t ht).2.2.2
              have h2 := Real.abs_cos_le_one (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c')
              nlinarith [abs_nonneg ((traj t).a k * (traj t).b k - 1),
                abs_nonneg (Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c'))]
          _ = (p : ℝ) * ε := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (1 / (p : ℝ)) * _ ≤ (1 / (p : ℝ)) * ((p : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ε := by field_simp [ne_of_gt hp_pos]
    have htrue := herr (relabelTarget π (a, b))
    have hwrong := herr c
    simp only [oneHot, ↓reduceIte, hc] at htrue hwrong
    have h1 := (abs_le.mp htrue).1
    have h2 := (abs_le.mp hwrong).2
    linarith

/-- Alias for `TwoLayerFactorState (Fin p)`: `p` decoupled 2-layer Fourier-mode amplitudes
`(a_k, b_k)` across discrete frequencies `k : Fin p`. -/
abbrev BalancedFactorState (p : ℕ) : Type := TwoLayerFactorState (Fin p)

/-- **Genuinely non-uniform balanced 2-layer initialization (`nonUniformBalancedInit`):**
sets the DC mode `k = 0` to `a_lo` and all `p - 1` nonzero modes `k ≠ 0` to `a_hi` (with `b = a`).
Unlike uniform initialization (which trivially starts at `cosSim(t = 0) = 1` before training),
choosing `0 < a_lo < a_hi` induces a strict Cauchy–Schwarz alignment defect
`(p - 1) * (a_hi - a_lo)² > 0` so `cosSim(t = 0) < 1` on EVERY input `x : ZMod p × ZMod p`, while
preserving both layer balance (`a = b`) and conjugate frequency symmetry (`a (-k) = a k`). -/
def nonUniformBalancedInit (p : ℕ) [NeZero p] (a_lo a_hi : ℝ) : BalancedFactorState p where
  a k := if k = (0 : Fin p) then a_lo else a_hi
  b k := if k = (0 : Fin p) then a_lo else a_hi

/-- `nonUniformBalancedInit` preserves conjugate frequency symmetry `a (negFin k) = a k` and
`b (negFin k) = b k`, matching `balancedFourier_popLoss_eq_factorModeLoss`. -/
theorem nonUniformBalancedInit_conj_symm (a_lo a_hi : ℝ) (k : Fin p) :
    (nonUniformBalancedInit p a_lo a_hi).a (negFin k) = (nonUniformBalancedInit p a_lo a_hi).a k ∧
    (nonUniformBalancedInit p a_lo a_hi).b (negFin k) = (nonUniformBalancedInit p a_lo a_hi).b k := by
  have hneg0 : negFin k = (0 : Fin p) ↔ k = (0 : Fin p) := by
    constructor
    · intro h
      have h0 : negFin (0 : Fin p) = (0 : Fin p) := by
        ext; simp [negFin]
      calc k = negFin (negFin k) := (negFin_negFin k).symm
        _ = negFin (0 : Fin p) := by rw [h]
        _ = 0 := h0
    · intro h
      subst h
      ext; simp [negFin]
  simp only [nonUniformBalancedInit, hneg0, and_self]

/-- **Strict Initial Cosine-Similarity Misalignment (`nonUniformBalancedInit_cosSim_lt_one`):**
for `2 ≤ p` and `0 < a_lo < a_hi`, on EVERY input `x : ZMod p × ZMod p`, the hidden representation
`h = balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x` and the exact Fourier target
`v = fourierFeatureMap π x` satisfy:
1. Exact Cauchy–Schwarz defect identity: `‖h‖² * ‖v‖² - ⟨h, v⟩² = (p - 1) * (a_hi - a_lo)² > 0`.
2. Quantitative strict gap below `1`:
   `cosSim(h, v) < 1 - ((p - 1) * (a_hi - a_lo)²) / (2 * (p * a_hi)²)`.
3. Strict initial misalignment: `cosSim(h, v) < 1` at `t = 0`. -/
theorem nonUniformBalancedInit_cosSim_lt_one (hp2 : 2 ≤ p) (π : Equiv.Perm (ZMod p))
    {a_lo a_hi : ℝ} (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (x : ZMod p × ZMod p) :
    ((∑ i : Fin (2 * p),
        (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
      (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2) -
      (∑ i : Fin (2 * p),
        balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
          fourierFeatureMap π x i) ^ 2 =
      ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2) ∧
    ((∑ i : Fin (2 * p),
        balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
          fourierFeatureMap π x i) /
      (Real.sqrt (∑ i : Fin (2 * p),
          (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
        Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2)) <
      1 - ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2 / (2 * ((p : ℝ) * a_hi) ^ 2)) ∧
    ((∑ i : Fin (2 * p),
        balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
          fourierFeatureMap π x i) /
      (Real.sqrt (∑ i : Fin (2 * p),
          (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
        Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2)) < 1) := by
  set st₀ : BalancedFactorState p := nonUniformBalancedInit p a_lo a_hi
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have ha_hi : 0 < a_hi := lt_trans ha_lo ha_lt
  have hphi_pair : ∀ k : Fin p,
      (fourierFeatureMap π x (pairIdxEquiv p (k, 0))) ^ 2 +
      (fourierFeatureMap π x (pairIdxEquiv p (k, 1))) ^ 2 = 1 := by
    intro k
    unfold fourierFeatureMap
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    exact Real.cos_sq_add_sin_sq _
  have hsum_ite : ∀ (c₀ c₁ : ℝ),
      (∑ k : Fin p, if k = (0 : Fin p) then c₀ else c₁) = c₀ + ((p : ℝ) - 1) * c₁ := by
    intro c₀ c₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin p))]
    simp only [↓reduceIte]
    have herase : ∑ k ∈ Finset.univ.erase (0 : Fin p), (if k = (0 : Fin p) then c₀ else c₁) =
        ∑ _k ∈ Finset.univ.erase (0 : Fin p), c₁ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [(Finset.mem_erase.mp hk).1]
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp1 : 1 ≤ p := by omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hnum : (∑ i : Fin (2 * p), balancedFourierHidden π st₀ x i * fourierFeatureMap π x i) =
      a_lo + ((p : ℝ) - 1) * a_hi := by
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpt : ∀ k : Fin p,
        (∑ r : Fin 2, balancedFourierHidden π st₀ x (pairIdxEquiv p (k, r)) *
          fourierFeatureMap π x (pairIdxEquiv p (k, r))) = st₀.a k := by
      intro k
      rw [Fin.sum_univ_two]
      unfold balancedFourierHidden
      simp only [Equiv.symm_apply_apply]
      linear_combination st₀.a k * hphi_pair k
    simp_rw [hpt]
    exact hsum_ite a_lo a_hi
  have hnorm_h : (∑ i : Fin (2 * p), (balancedFourierHidden π st₀ x i) ^ 2) =
      a_lo ^ 2 + ((p : ℝ) - 1) * a_hi ^ 2 := by
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpt : ∀ k : Fin p,
        (∑ r : Fin 2, (balancedFourierHidden π st₀ x (pairIdxEquiv p (k, r))) ^ 2) =
          (st₀.a k) ^ 2 := by
      intro k
      rw [Fin.sum_univ_two]
      unfold balancedFourierHidden
      simp only [Equiv.symm_apply_apply]
      linear_combination (st₀.a k) ^ 2 * hphi_pair k
    simp_rw [hpt]
    have hsq : ∀ k : Fin p, (st₀.a k) ^ 2 = if k = (0 : Fin p) then a_lo ^ 2 else a_hi ^ 2 := by
      intro k; dsimp only [st₀, nonUniformBalancedInit]; split_ifs <;> rfl
    simp_rw [hsq]
    exact hsum_ite (a_lo ^ 2) (a_hi ^ 2)
  have hnorm_phi : (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2) = (p : ℝ) := by
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have h1 : ∀ k : Fin p,
        (∑ r : Fin 2, (fourierFeatureMap π x (pairIdxEquiv p (k, r))) ^ 2) = 1 := by
      intro k; rw [Fin.sum_univ_two]; exact hphi_pair k
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  set N : ℝ := a_lo + ((p : ℝ) - 1) * a_hi
  set H : ℝ := a_lo ^ 2 + ((p : ℝ) - 1) * a_hi ^ 2
  set D : ℝ := Real.sqrt H * Real.sqrt (p : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  have hH_pos : 0 < H := by dsimp only [H]; nlinarith [sq_pos_of_pos ha_lo, sq_pos_of_pos ha_hi]
  have hD_pos : 0 < D := mul_pos (Real.sqrt_pos.mpr hH_pos) (Real.sqrt_pos.mpr hp_pos)
  have hD_sq : D ^ 2 = H * (p : ℝ) := by
    dsimp only [D]
    rw [mul_pow, Real.sq_sqrt hH_pos.le, Real.sq_sqrt hp_pos.le]
  have hdiff_pos : 0 < ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  have hD_sq_sub : D ^ 2 - N ^ 2 = ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2 := by
    rw [hD_sq]; dsimp only [H, N]; ring
  have hN_lt_D : N < D := by nlinarith
  have hH_lt : H < (p : ℝ) * a_hi ^ 2 := by
    dsimp only [H]
    nlinarith [sq_pos_of_pos ha_lo, sq_pos_of_pos ha_hi]
  have hD_lt : D < (p : ℝ) * a_hi := by
    have hD2_lt : D ^ 2 < ((p : ℝ) * a_hi) ^ 2 := by
      rw [hD_sq]
      nlinarith
    have hpa_pos : 0 < (p : ℝ) * a_hi := mul_pos hp_pos ha_hi
    nlinarith
  have hden_lt : D * (D + N) < 2 * ((p : ℝ) * a_hi) ^ 2 := by
    have hpa_pos : 0 < (p : ℝ) * a_hi := mul_pos hp_pos ha_hi
    nlinarith
  have hgap_eq : 1 - N / D = (((p : ℝ) - 1) * (a_hi - a_lo) ^ 2) / (D * (D + N)) := by
    rw [← hD_sq_sub]
    have hDN_pos : 0 < D + N := add_pos hD_pos hN_pos
    field_simp [hD_pos.ne', hDN_pos.ne']
    ring
  have hgap_lt : N / D < 1 - ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2 / (2 * ((p : ℝ) * a_hi) ^ 2) := by
    have hdiv_lt :
        (((p : ℝ) - 1) * (a_hi - a_lo) ^ 2) / (2 * ((p : ℝ) * a_hi) ^ 2) <
          (((p : ℝ) - 1) * (a_hi - a_lo) ^ 2) / (D * (D + N)) :=
      div_lt_div_of_pos_left hdiff_pos (mul_pos hD_pos (add_pos hD_pos hN_pos)) hden_lt
    linarith
  have hlt1 : N / D < 1 := by
    have hpos_gap : 0 < ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2 / (2 * ((p : ℝ) * a_hi) ^ 2) :=
      div_pos hdiff_pos (by positivity)
    linarith
  rw [hnorm_h, hnorm_phi, hnum]
  refine ⟨?_, hgap_lt, hlt1⟩
  dsimp only [H, N]
  ring

/-- **Genuine Cosine-Similarity Emergence from Strictly Non-Uniform Initialization
(`nonUniform_internal_fourier_rep_emergence_task1`):**
on the restricted tractable slice `R_solved` of `p` decoupled 2-layer Fourier-mode amplitudes
`(a_k, b_k)` trained under full-population (`p²`-input) cubic GD starting from
`nonUniformBalancedInit p a_lo a_hi` (`2 ≤ p`, `0 < a_lo < a_hi`, `a_hi² < 1/2`, `0 < η ≤ 1/2`,
`0 < ε < 1/2`), proves simultaneously:
1. **Strict initial misalignment at `t = 0`:** on EVERY input `x`, exact Cauchy–Schwarz defect
   `(p - 1) * (a_hi - a_lo)² > 0`, quantitative strict gap
   `cosSim(0, x) < 1 - (p - 1) * (a_hi - a_lo)² / (2 * (p * a_hi)²)`, AND `cosSim(0, x) < 1`.
2. **Small-init saddle-escape plateau delay:** for every `t < log(√(1/2) / a_hi) / η`, EVERY mode
   remains below half-power `(a_k(t))² < 1/2`.
3. **Late-time internal Fourier emergence (`t ≥ T₁(a_lo) + T₂(ε)`):** on EVERY input `x`,
   `L₂² ≤ p * ε²`, **cosine similarity rises from strictly `< 1` at `t = 0` to `≥ 1 - ε`**, AND
   exact zero 0-1 classification error holds on all `p²` inputs. -/
theorem nonUniform_internal_fourier_rep_emergence_task1 (hp2 : 2 ≤ p) (π : Equiv.Perm (ZMod p))
    {η a_lo a_hi ε : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1 / 2)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∀ x : ZMod p × ZMod p,
      ((∑ i : Fin (2 * p),
          (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
        (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2) -
        (∑ i : Fin (2 * p),
          balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
            fourierFeatureMap π x i) ^ 2 =
        ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2) ∧
      ((∑ i : Fin (2 * p),
          balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
            fourierFeatureMap π x i) /
        (Real.sqrt (∑ i : Fin (2 * p),
            (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
          Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2)) <
        1 - ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2 / (2 * ((p : ℝ) * a_hi) ^ 2)) ∧
      ((∑ i : Fin (2 * p),
          balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
            fourierFeatureMap π x i) /
        (Real.sqrt (∑ i : Fin (2 * p),
            (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
          Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2)) < 1)) ∧
    (∀ t : ℕ, (t : ℝ) < Real.log (Real.sqrt (1 / 2) / a_hi) / η →
      ∀ k : Fin p,
        ((twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
          (nonUniformBalancedInit p a_lo a_hi) t).a k) ^ 2 < 1 / 2) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_lo) / Real.log (1 + η / 2)) + 1 +
      Nat.ceil (Real.log (1 / (2 * ε)) / η) ≤ t →
      ∀ x : ZMod p × ZMod p,
        ∑ i : Fin (2 * p),
          (balancedFourierHidden π
            (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
              (nonUniformBalancedInit p a_lo a_hi) t) x i -
            fourierFeatureMap π x i) ^ 2 ≤ (p : ℝ) * ε ^ 2) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_lo) / Real.log (1 + η / 2)) + 1 +
      Nat.ceil (Real.log (1 / (2 * ε)) / η) ≤ t →
      ∀ x : ZMod p × ZMod p,
        1 - ε ≤
          (∑ i : Fin (2 * p),
            balancedFourierHidden π
              (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
                (nonUniformBalancedInit p a_lo a_hi) t) x i *
              fourierFeatureMap π x i) /
          (Real.sqrt (∑ i : Fin (2 * p),
              (balancedFourierHidden π
                (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
                  (nonUniformBalancedInit p a_lo a_hi) t) x i) ^ 2) *
            Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2))) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_lo) / Real.log (1 + η / 2)) + 1 +
      Nat.ceil (Real.log (1 / (2 * ε)) / η) ≤ t →
      ∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
        balancedFourierLogits π
          (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
            (nonUniformBalancedInit p a_lo a_hi) t) x c <
        balancedFourierLogits π
          (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
            (nonUniformBalancedInit p a_lo a_hi) t) x (relabelTarget π x)) := by
  have hmin : ∀ k : Fin p, a_lo ≤ (nonUniformBalancedInit p a_lo a_hi).a k := by
    intro k
    dsimp only [nonUniformBalancedInit]
    split_ifs
    · exact le_rfl
    · exact le_of_lt ha_lt
  have hmax : ∀ k : Fin p, (nonUniformBalancedInit p a_lo a_hi).a k ≤ a_hi := by
    intro k
    dsimp only [nonUniformBalancedInit]
    split_ifs
    · exact le_of_lt ha_lt
    · exact le_rfl
  have hemerge := internal_fourier_rep_emergence_task1 π (nonUniformBalancedInit p a_lo a_hi)
    (fun _ => rfl) hη hη_le ha_lo hmin hmax ha_hi_sq hε0 hε1
  exact ⟨fun x => nonUniformBalancedInit_cosSim_lt_one hp2 π ha_lo ha_lt x,
    hemerge.1, hemerge.2.1, hemerge.2.2.1, hemerge.2.2.2⟩

/-- Composed 2-stage logits pairing a Stage-1 nonlinear 2-layer Fourier network `st` with a
Stage-2 linear folding matrix `M₂ : ZMod q → ZMod p → ℝ`. -/
def twoStageFoldedLogits (π_in : Equiv.Perm (ZMod p)) (st : TwoLayerFactorState (Fin p))
    (M₂ : ZMod q → ZMod p → ℝ) (x : ZMod p × ZMod p) (y : ZMod q) : ℝ :=
  ∑ s : ZMod p, M₂ y s * balancedFourierLogits π_in st x s

/-- **Task-2 Compositional 2-Stage Oracle-Supervised Representation Emergence Theorem
(`internal_twoStage_folded_rep_emergence_task2`):**
on the restricted decoupled 2-stage slice `R_solved`, trains Stage 1 (`balancedFourierLogits π_in`,
`p` decoupled 2-layer Fourier-mode amplitudes) on **oracle `ZMod p` full-population squared loss**
via `twoLayerFactorGDTrajectory`, and trains Stage 2 (`M₂`) **independently on oracle
`oneHot → foldModMatrix` targets** via exact GD (`spectralGDTrajectory oneHot ...`) from arbitrary
init `M₀`, then combines them with a post-hoc composition accuracy bound. After finite time
`t₁ ≥ T₁ + T₂(ε₁)` and `t₂ ≥ log(B₂ / ε₂) / (η₂ / p)` (with `ε₁, ε₂ ≤ 1 / (6 p)`), proves:
1. **Stage-1 discrete Fourier emergence:** squared alignment error `≤ p * ε₁²` and cosine similarity
   `≥ 1 - ε₁` across all inputs `x ∈ ZMod p × ZMod p`.
2. **Stage-1 latent `ZMod p` sum emergence:** `|z₁(t₁, x, s) - oneHot (relabelTarget π_in x) s| ≤ ε₁`.
3. **Stage-2 modular folding head emergence:** `|M₂(t₂) y s - foldModMatrix p q π_in π_out y s| ≤ ε₂`.
4. **Post-hoc composed Task-2 exact zero 0-1 classification error on ALL `p²` inputs.** -/
theorem internal_twoStage_folded_rep_emergence_task2
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (st₀ : TwoLayerFactorState (Fin p)) (M₀ : ZMod q → ZMod p → ℝ)
    {η₁ a_min a_max ε₁ η₂ B₂ ε₂ : ℝ}
    (hbal : ∀ k : Fin p, st₀.a k = st₀.b k)
    (hη₁ : 0 < η₁) (hη₁_le : η₁ ≤ 1 / 2)
    (hamin_pos : 0 < a_min) (hamin_le : ∀ k : Fin p, a_min ≤ st₀.a k)
    (hamax_ge : ∀ k : Fin p, st₀.a k ≤ a_max) (hamax_small : a_max ^ 2 < 1 / 2)
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / (6 * (p : ℝ)))
    (hη₂_pos : 0 < η₂ / (p : ℝ)) (hη₂_lt : η₂ / (p : ℝ) < 1)
    (hB₂_nn : 0 ≤ B₂)
    (hM₀ : ∀ y s, |M₀ y s - foldModMatrix p q π_in π_out y s| ≤ B₂)
    (hε₂_pos : 0 < ε₂) (hε₂_le : ε₂ ≤ 1 / (6 * (p : ℝ)))
    (t₁ t₂ : ℕ)
    (ht₁ : Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_min) / Real.log (1 + η₁ / 2)) + 1 +
      Nat.ceil (Real.log (1 / (2 * ε₁)) / η₁) ≤ t₁)
    (ht₂ : Real.log (B₂ / ε₂) / (η₂ / (p : ℝ)) ≤ (t₂ : ℝ)) :
    (∀ x : ZMod p × ZMod p,
      ∑ i : Fin (2 * p),
        (balancedFourierHidden π_in (twoLayerFactorGDTrajectory η₁ (fun _ => (1 : ℝ)) st₀ t₁) x i -
          fourierFeatureMap π_in x i) ^ 2 ≤ (p : ℝ) * ε₁ ^ 2) ∧
    (∀ x : ZMod p × ZMod p,
      1 - ε₁ ≤
        (∑ i : Fin (2 * p),
          balancedFourierHidden π_in (twoLayerFactorGDTrajectory η₁ (fun _ => (1 : ℝ)) st₀ t₁) x i *
            fourierFeatureMap π_in x i) /
        (Real.sqrt (∑ i : Fin (2 * p),
            (balancedFourierHidden π_in
              (twoLayerFactorGDTrajectory η₁ (fun _ => (1 : ℝ)) st₀ t₁) x i) ^ 2) *
          Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π_in x i) ^ 2))) ∧
    (∀ x : ZMod p × ZMod p, ∀ s : ZMod p,
      |balancedFourierLogits π_in (twoLayerFactorGDTrajectory η₁ (fun _ => (1 : ℝ)) st₀ t₁) x s -
        oneHot (relabelTarget π_in x) s| ≤ ε₁) ∧
    (∀ y : ZMod q, ∀ s : ZMod p,
      |spectralGDTrajectory (oneHot (p := p))
        (fun s y => foldModMatrix p q π_in π_out y s) η₂ 0 M₀ t₂ y s -
        foldModMatrix p q π_in π_out y s| ≤ ε₂) ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q,
      y ≠ OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x →
      twoStageFoldedLogits π_in
        (twoLayerFactorGDTrajectory η₁ (fun _ => (1 : ℝ)) st₀ t₁)
        (spectralGDTrajectory (oneHot (p := p))
          (fun s y => foldModMatrix p q π_in π_out y s) η₂ 0 M₀ t₂) x y <
      twoStageFoldedLogits π_in
        (twoLayerFactorGDTrajectory η₁ (fun _ => (1 : ℝ)) st₀ t₁)
        (spectralGDTrajectory (oneHot (p := p))
          (fun s y => foldModMatrix p q π_in π_out y s) η₂ 0 M₀ t₂) x
        (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x)) := by
  set st₁ := twoLayerFactorGDTrajectory η₁ (fun _ => (1 : ℝ)) st₀ t₁
  set M₂ := spectralGDTrajectory (oneHot (p := p))
    (fun s y => foldModMatrix p q π_in π_out y s) η₂ 0 M₀ t₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hε₁_lt : ε₁ < 1 / 2 := by
    have h1 : 1 / (6 * (p : ℝ)) ≤ 1 / 6 := by
      have h6 : (6 : ℝ) ≤ 6 * (p : ℝ) := by linarith
      exact one_div_le_one_div_of_le (by norm_num) h6
    linarith
  -- Stage-1 Fourier emergence
  have hS1 := internal_fourier_rep_emergence_task1 π_in st₀ hbal hη₁ hη₁_le
    hamin_pos hamin_le hamax_ge hamax_small hε₁_pos hε₁_lt
  have hS1_latent : ∀ x : ZMod p × ZMod p, ∀ s : ZMod p,
      |balancedFourierLogits π_in st₁ x s - oneHot (relabelTarget π_in x) s| ≤ ε₁ := by
    intro x s
    rcases x with ⟨a, b⟩
    rw [balancedFourierLogits_eq]
    have hoh : oneHot (relabelTarget π_in (a, b)) s =
        (1 / (p : ℝ)) * ∑ k : Fin p,
          Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s) := by
      rw [sum_cos_fourierAngle_sub]
      unfold oneHot
      by_cases h : s = relabelTarget π_in (a, b) <;> simp [h, ne_of_gt hp_pos]
    rw [hoh, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    have hmode_err : ∀ k : Fin p, |st₁.a k * st₁.b k - 1| ≤ ε₁ := by
      intro k
      have ha0_pos : 0 < st₀.a k := lt_of_lt_of_le hamin_pos (hamin_le k)
      have ha0_small : (st₀.a k) ^ 2 < 1 / 2 := by
        have h1 : (st₀.a k) ^ 2 ≤ a_max ^ 2 :=
          pow_le_pow_left₀ (le_of_lt ha0_pos) (hamax_ge k) 2
        linarith
      have hcore := balanced_twoLayer_escape_and_convergence_time
        (s_star := fun _ : Fin p => (1 : ℝ)) st₀ k (hbal k) (by norm_num) hη₁
        (by linarith) ha0_pos (by simpa using ha0_small) hε₁_pos
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
      have hT1k_le : Nat.ceil (Real.log (Real.sqrt ((1 : ℝ) / 2) / st₀.a k) /
            Real.log (1 + η₁ * 1 / 2)) + 1 ≤
          Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_min) / Real.log (1 + η₁ / 2)) + 1 := by
        have hlog_le : Real.log (Real.sqrt (1 / 2) / st₀.a k) ≤
            Real.log (Real.sqrt (1 / 2) / a_min) :=
          Real.log_le_log (div_pos hsqrt_pos ha0_pos)
            (div_le_div_of_nonneg_left (le_of_lt hsqrt_pos) hamin_pos (hamin_le k))
        have hlog_base_pos : 0 < Real.log (1 + η₁ / 2) := Real.log_pos (by linarith)
        have hdiv : Real.log (Real.sqrt (1 / 2) / st₀.a k) / Real.log (1 + η₁ * 1 / 2) ≤
            Real.log (Real.sqrt (1 / 2) / a_min) / Real.log (1 + η₁ / 2) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_base_pos)
        exact Nat.add_le_add_right (Nat.ceil_mono hdiv) 1
      have hT2k_eq : Nat.ceil (Real.log ((1 : ℝ) / (2 * ε₁)) / (η₁ * 1)) =
          Nat.ceil (Real.log (1 / (2 * ε₁)) / η₁) := by rw [mul_one]
      exact hcore.2.2.2 t₁ (by omega)
    have hsum_le :
        |∑ k : Fin p,
          (st₁.a k * st₁.b k *
              Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s) -
            Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s))| ≤
        (p : ℝ) * ε₁ := by
      calc |∑ k : Fin p,
            (st₁.a k * st₁.b k *
                Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s) -
              Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s))|
          ≤ ∑ k : Fin p,
            |(st₁.a k * st₁.b k - 1) *
              Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            refine Finset.sum_le_sum fun k _ => ?_
            have heq : st₁.a k * st₁.b k *
                  Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s) -
                Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s) =
                (st₁.a k * st₁.b k - 1) *
                  Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s) := by
              ring
            rw [heq]
        _ ≤ ∑ _k : Fin p, ε₁ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            have h1 := hmode_err k
            have h2 := Real.abs_cos_le_one (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s)
            nlinarith [abs_nonneg (st₁.a k * st₁.b k - 1),
              abs_nonneg (Real.cos (fourierAngle π_in k a + fourierAngle π_in k b - fourierAngle π_in k s))]
        _ = (p : ℝ) * ε₁ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (1 / (p : ℝ)) * _ ≤ (1 / (p : ℝ)) * ((p : ℝ) * ε₁) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ε₁ := by field_simp [ne_of_gt hp_pos]
  -- Stage-2 orthonormal `oneHot` Gram operator (`α = 1 / p`, `P = id`)
  have hG2 : SpectralProjGram (oneHot (p := p)) id (1 / (p : ℝ)) := by
    refine ⟨by positivity, fun _ => rfl, fun _ _ _ _ => rfl, ?_, fun _ _ => rfl⟩
    intro v j
    rw [ZMod.card]
    have hinner : ∀ x : ZMod p, (∑ j' : ZMod p, v j' * oneHot x j') = v x := by
      intro x; unfold oneHot; simp
    simp_rw [hinner]
    have hpt : ∀ x : ZMod p, v x * oneHot x j = if x = j then v j else 0 := by
      intro x; unfold oneHot
      by_cases h : x = j
      · subst h; simp
      · have hne : j ≠ x := Ne.symm h; simp [h, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, id_eq]
  have hreal2 : ∀ s y, foldModMatrix p q π_in π_out y s =
      spectralPred (oneHot (p := p)) (foldModMatrix p q π_in π_out) s y := by
    intro s y; unfold spectralPred oneHot; simp
  have hS2_traj := (spectral_gd_exact_trajectory hG2 (W_star := foldModMatrix p q π_in π_out)
    (fun _ => rfl) hreal2 (η := η₂) (le_refl 0) M₀ t₂).2.2.1 (fun _ => rfl)
  have hS2_err : ∀ y : ZMod q, ∀ s : ZMod p, |M₂ y s - foldModMatrix p q π_in π_out y s| ≤ ε₂ := by
    intro y s
    have ht := hS2_traj y s
    have hcoeff : (1 / (p : ℝ)) / (1 / (p : ℝ) + 0) = 1 := by
      rw [add_zero]; exact div_self (by positivity)
    have hrate : η₂ * (1 / (p : ℝ) + 0) = η₂ / (p : ℝ) := by ring
    rw [hcoeff, one_mul, hrate] at ht
    have hbase_nn : 0 ≤ 1 - η₂ / (p : ℝ) := by linarith
    dsimp only [M₂]
    rw [ht, abs_mul, abs_of_nonneg (pow_nonneg hbase_nn t₂)]
    have hle := mul_le_mul_of_nonneg_left (hM₀ y s) (pow_nonneg hbase_nn t₂)
    exact le_trans hle (one_sub_pow_mul_le_of_log hη₂_pos hη₂_lt hB₂_nn hε₂_pos ht₂)
  -- End-to-end 2-stage classification accuracy
  refine ⟨hS1.2.1 t₁ ht₁, hS1.2.2.1 t₁ ht₁, hS1_latent, hS2_err, ?_⟩
  intro x y hy
  have hfold_err : ∀ y' : ZMod q,
      |twoStageFoldedLogits π_in st₁ M₂ x y' -
        oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out x) y'| < 1 / 2 := by
    intro y'
    have hexact : oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
        π_in π_out x) y' =
        ∑ s : ZMod p, foldModMatrix p q π_in π_out y' s * oneHot (relabelTarget π_in x) s := by
      rw [← relabelFoldTarget_eq_relabelFoldedTarget]
      have hcomp := compose_exact_logits_with_foldMod π_in π_out
        (fun z s => oneHot (relabelTarget π_in z) s) 1
        (fun a b s => rfl) x.1 x.2 y'
      unfold oneHot
      exact hcomp.symm
    unfold twoStageFoldedLogits
    rw [hexact, ← Finset.sum_sub_distrib]
    have hbound_sum :
        |∑ s : ZMod p,
          (M₂ y' s * balancedFourierLogits π_in st₁ x s -
            foldModMatrix p q π_in π_out y' s * oneHot (relabelTarget π_in x) s)| ≤
        (p : ℝ) * (ε₂ * (1 + ε₁) + ε₁) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc (∑ s : ZMod p,
            |M₂ y' s * balancedFourierLogits π_in st₁ x s -
              foldModMatrix p q π_in π_out y' s * oneHot (relabelTarget π_in x) s|)
          ≤ ∑ _s : ZMod p, (ε₂ * (1 + ε₁) + ε₁) := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hdecomp :
                M₂ y' s * balancedFourierLogits π_in st₁ x s -
                  foldModMatrix p q π_in π_out y' s * oneHot (relabelTarget π_in x) s =
                (M₂ y' s - foldModMatrix p q π_in π_out y' s) * balancedFourierLogits π_in st₁ x s +
                  foldModMatrix p q π_in π_out y' s *
                    (balancedFourierLogits π_in st₁ x s - oneHot (relabelTarget π_in x) s) := by
              ring
            rw [hdecomp]
            have h1 := hS2_err y' s
            have h2 := hS1_latent x s
            have hoh_le : |oneHot (relabelTarget π_in x) s| ≤ 1 := by
              unfold oneHot; split_ifs <;> norm_num
            have hz1_le : |balancedFourierLogits π_in st₁ x s| ≤ 1 + ε₁ := by
              calc |balancedFourierLogits π_in st₁ x s|
                  = |(balancedFourierLogits π_in st₁ x s - oneHot (relabelTarget π_in x) s) +
                      oneHot (relabelTarget π_in x) s| := by ring_nf
                _ ≤ |balancedFourierLogits π_in st₁ x s - oneHot (relabelTarget π_in x) s| +
                      |oneHot (relabelTarget π_in x) s| := abs_add_le _ _
                _ ≤ ε₁ + 1 := by linarith
                _ = 1 + ε₁ := by ring
            have hfm_le : |foldModMatrix p q π_in π_out y' s| ≤ 1 := by
              unfold foldModMatrix; split_ifs <;> norm_num
            calc |(M₂ y' s - foldModMatrix p q π_in π_out y' s) *
                    balancedFourierLogits π_in st₁ x s +
                  foldModMatrix p q π_in π_out y' s *
                    (balancedFourierLogits π_in st₁ x s - oneHot (relabelTarget π_in x) s)|
                ≤ |(M₂ y' s - foldModMatrix p q π_in π_out y' s) *
                    balancedFourierLogits π_in st₁ x s| +
                  |foldModMatrix p q π_in π_out y' s *
                    (balancedFourierLogits π_in st₁ x s - oneHot (relabelTarget π_in x) s)| :=
                  abs_add_le _ _
              _ = |M₂ y' s - foldModMatrix p q π_in π_out y' s| *
                    |balancedFourierLogits π_in st₁ x s| +
                  |foldModMatrix p q π_in π_out y' s| *
                    |balancedFourierLogits π_in st₁ x s - oneHot (relabelTarget π_in x) s| := by
                  rw [abs_mul, abs_mul]
              _ ≤ ε₂ * (1 + ε₁) + 1 * ε₁ := by
                  have ha := mul_le_mul h1 hz1_le (abs_nonneg _) (le_of_lt hε₂_pos)
                  have hb := mul_le_mul hfm_le h2 (abs_nonneg _) (by norm_num)
                  linarith
              _ = ε₂ * (1 + ε₁) + ε₁ := by ring
        _ = (p : ℝ) * (ε₂ * (1 + ε₁) + ε₁) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hpε₁ : (p : ℝ) * ε₁ ≤ 1 / 6 := by
      calc (p : ℝ) * ε₁ ≤ (p : ℝ) * (1 / (6 * (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hε₁_le (le_of_lt hp_pos)
        _ = 1 / 6 := by field_simp [ne_of_gt hp_pos]
    have hpε₂ : (p : ℝ) * ε₂ ≤ 1 / 6 := by
      calc (p : ℝ) * ε₂ ≤ (p : ℝ) * (1 / (6 * (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hε₂_le (le_of_lt hp_pos)
        _ = 1 / 6 := by field_simp [ne_of_gt hp_pos]
    have hε₁_6 : ε₁ ≤ 1 / 6 := by nlinarith
    have hlt_half : (p : ℝ) * (ε₂ * (1 + ε₁) + ε₁) < 1 / 2 := by
      have h1 : (p : ℝ) * (ε₂ * (1 + ε₁) + ε₁) = ((p : ℝ) * ε₂) * (1 + ε₁) + (p : ℝ) * ε₁ := by
        ring
      rw [h1]
      nlinarith
    exact lt_of_le_of_lt hbound_sum hlt_half
  have htrue := hfold_err
    (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x)
  have hwrong := hfold_err y
  simp only [oneHot, ↓reduceIte, hy] at htrue hwrong
  have h1 := (abs_lt.mp htrue).1
  have h2 := (abs_lt.mp hwrong).2
  linarith

end RepresentationEmergence

end NonlinearTwoLayerEmergence

end OpenTheory.Generative.ModArithDynamics
