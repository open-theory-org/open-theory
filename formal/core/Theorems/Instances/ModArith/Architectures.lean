import Assumptions.Instances.ModArith
import Objects.Architecture.Cut
import Objects.Architecture.Feedforward
import Objects.Architecture.Properties
import Objects.Architecture.Sequence
import Objects.Architecture.StateSpace
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Problems.Taxonomy
import Theorems.Approximation.LinearReadoutRank
import Theorems.Instances.ModArith.RelabelledModAddNeural
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-! # Architectures, Compute, Capacity Lower Bounds & Internal Representations for Modular Arithmetic

Formalizes exact expressivity, computational `CostVector` profiles, linear-algebraic capacity lower
bounds, white-box `RepMixin` internal representations, and compositional Stage-2 modular folding
across all three neural architecture families on relabelled modular addition
`relabelTarget π (a, b) = π (π.symm a + π.symm b)` and Task-2 composed modular folding
`relabelFoldTarget p q π_in π_out (a, b) = π_out (((π_in.symm a + π_in.symm b) mod p) mod q)`:

1. **Universal Fourier algebra & linear-readout rank lower bound:**
   * Discrete Fourier character orthogonality over `ZMod p` and `ZMod p × ZMod p`.
   * Any linear readout `f(a, b)_c = ∑ j : Fin m, U c j * h (a, b) j` producing exact constant-off-target
     indicator logits `if c = relabelTarget π (a, b) then α else β` satisfies `p - 1 ≤ m` whenever
     `α ≠ β`, and `p ≤ m` whenever `α ≠ β` and `α + ((p : ℝ) - 1) * β ≠ 0` (in particular for
     scaled one-hot logits `β = 0, α ≠ 0` and zero squared one-hot loss).
2. **Architecture Family A — MLP (`QuadMLP` & `DeepReLUMLP`):**
   * `QuadMLP`: 2-layer bias-free quadratic MLP (`x ↦ x²`, width `4 * p`, `12 p²` params) achieving
     exact indicator logits `p * 1_{c = relabelTarget π (a, b)}` for every `p ≥ 1` and `π`, with
     exact `RepMixin` internal Fourier coordinates, unit-circle spectral norm, and cross-frequency
     orthogonality, plus width lower bound `p ≤ m`.
   * `DeepReLUMLP`: arbitrary-depth (`L ≥ 2`, width `m ≥ 2 * p`) ReLU MLP built directly on
     `Models.Grammar.Properties.deepReluMlpHead`, achieving exact one-hot indicator logits via
     piecewise-linear hat-basis readouts and nonnegative identity pass-through layers, inheriting
     `Continuous` and `Grammar.Properties.IsPiecewiseAffine` and exact `Grammar.Arch.numParams`.
3. **Architecture Family B — Transformer / Attention (`OneLayerAttention` & `DepthLTransformer`):**
   * Multi-head bilinear self-attention over the 2-token embedded sequence `(E a + P 0, E b + P 1)`.
   * `fourierOneLayerAttn` (`d = 2 * p`, `H = 2 * p`, `d_k = 2`, `d_v = 1`) computes exact logits
     `p * 1_{c = relabelTarget π (a, b)}` whose head scores match the discrete Fourier characters
     `cos(2π k (π⁻¹ a + π⁻¹ b)/p)` and `sin(2π k (π⁻¹ a + π⁻¹ b)/p)` identically.
   * `fourierDepthLTransformer` extends to arbitrary depth `L ≥ 1` and width `d ≥ 2 * p` via
     residual skip connections `X + Attn(X)`, with readout-dimension lower bounds `p ≤ d` and
     `p ≤ H * d_v`.
4. **Architecture Family C — State-Space Models (`ModularSSM`, `SelectiveSSM`, `LTISSM`):**
   * General 2-step recurrent `ssmScan` proved identical to TorchLean's `Spec.Sequence.mapAccum 2`
     (the recurrence engine behind `Grammar.Arch.scan`).
   * `fourierSelectiveSSM` (state dim `d_s = 2 * p`, purely linear readout, zero nonlinearities):
     block-diagonal `SO(2)^p` transition matrices form an exact orthogonal group representation of
     `(ZMod p, +)` conjugated by `π` (`blockRotMat π (π (x + y)) = blockRotMat π (π x) * blockRotMat π (π y)`),
     conserving Euclidean state norm `p` and producing exact logits `p * 1_{c = relabelTarget π (a, b)}`,
     with linear-readout state-dimension lower bound `p ≤ d_s`.
   * `fourierLTISSM` (diagonal LTI `A = I`, `s_2 = B a + B b`, state dim `d_s = 2 * p`, factored
     quadratic + linear readout of width `3 * p`, `O(p²)` params) computing exact indicator logits via
     the harmonic doubling identity `x_k² - y_k² - x_{2k mod p} = 2 cos(α_k + β_k)`.
5. **Compositional Stage-2 Folding Head (`foldModHead`) & Cross-Architecture Task-2 Bounds:**
   * Exact 1-hot sparse linear folding matrix `foldModMatrix` (`p` nonzero entries, `p * q` params)
     lifting EVERY exact `ZMod p` backbone (MLP, ReLU MLP via `Grammar.Arch.seq`, Transformer,
     Selective SSM, LTI SSM) to exact zero-error classification on `relabelFoldTarget p q π_in π_out`,
     strictly beating flat `p² * q` lookup tables in parameter complexity. -/

noncomputable section

open Finset Matrix
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.Architectures

open OpenTheory.Objects
open OpenTheory.Objects.Architecture
open OpenTheory.Objects.Architecture.Properties
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Problems
open OpenTheory.Theorems.Approximation
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddNeural

/-! ## Section 0: Discrete Fourier Algebra & Universal Linear-Readout Capacity Lower Bounds -/

section SharedFoundations

variable {p : ℕ} [NeZero p]

/-- Canonical equivalence between `ZMod p` and `Fin p` via `ZMod.val`. -/
def zmodEquivFin (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun a := ⟨a.val, ZMod.val_lt a⟩
  invFun i := (i.val : ZMod p)
  left_inv a := ZMod.natCast_zmod_val a
  right_inv i := Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])

@[simp]
theorem zmodEquivFin_apply_val (a : ZMod p) : (zmodEquivFin p a).val = a.val := rfl

@[simp]
theorem zmodEquivFin_symm_apply (i : Fin p) : (zmodEquivFin p).symm i = (i.val : ZMod p) := rfl

/-- Discrete Fourier angular phase `2π k (π.symm a).val / p`. -/
def fourierAngle (π : Equiv.Perm (ZMod p)) (k : Fin p) (a : ZMod p) : ℝ :=
  2 * Real.pi * (k.val : ℝ) * ((π.symm a).val : ℝ) / (p : ℝ)

theorem fourierAngle_freq_zero (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    fourierAngle π ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩ a = 0 := by
  simp [fourierAngle]

theorem fourierAngle_zero_fin (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    fourierAngle π 0 a = 0 := by
  simp [fourierAngle]

omit [NeZero p] in
theorem fourierAngle_token_zero (π : Equiv.Perm (ZMod p)) (k : Fin p) :
    fourierAngle π k (π 0) = 0 := by
  simp [fourierAngle]

/-- Modular reduction of the frequency index preserves `cos` of `fourierAngle`. -/
theorem cos_two_mul_fourierAngle (π : Equiv.Perm (ZMod p)) (k : Fin p) (a : ZMod p) :
    Real.cos (2 * fourierAngle π k a) =
      Real.cos (fourierAngle π ⟨(2 * k.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩ a) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hdiv : 2 * k.val = (2 * k.val) % p + p * ((2 * k.val) / p) := by
    have := Nat.div_add_mod (2 * k.val) p
    omega
  have harg : 2 * fourierAngle π k a =
      fourierAngle π ⟨(2 * k.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩ a +
        ((((2 * k.val) / p * (π.symm a).val : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold fourierAngle
    have hdivR : (2 : ℝ) * (k.val : ℝ) =
        (((2 * k.val) % p : ℕ) : ℝ) + (p : ℝ) * (((2 * k.val) / p : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    push_cast
    calc 2 * (2 * Real.pi * (k.val : ℝ) * ((π.symm a).val : ℝ) / (p : ℝ))
        = 2 * Real.pi * ((2 : ℝ) * (k.val : ℝ)) * ((π.symm a).val : ℝ) / (p : ℝ) := by ring
      _ = 2 * Real.pi * ((((2 * k.val) % p : ℕ) : ℝ) + (p : ℝ) * (((2 * k.val) / p : ℕ) : ℝ)) *
            ((π.symm a).val : ℝ) / (p : ℝ) := by rw [hdivR]
      _ = 2 * Real.pi * (((2 * k.val) % p : ℕ) : ℝ) * ((π.symm a).val : ℝ) / (p : ℝ) +
            (((2 * k.val) / p : ℕ) : ℝ) * ((π.symm a).val : ℝ) * (2 * Real.pi) := by
          field_simp [hp_ne]
  rw [harg]
  exact Real.cos_add_int_mul_two_pi _ _

/-- Modular reduction of the frequency index preserves `sin` of `fourierAngle`. -/
theorem sin_two_mul_fourierAngle (π : Equiv.Perm (ZMod p)) (k : Fin p) (a : ZMod p) :
    Real.sin (2 * fourierAngle π k a) =
      Real.sin (fourierAngle π ⟨(2 * k.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩ a) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hdiv : 2 * k.val = (2 * k.val) % p + p * ((2 * k.val) / p) := by
    have := Nat.div_add_mod (2 * k.val) p
    omega
  have harg : 2 * fourierAngle π k a =
      fourierAngle π ⟨(2 * k.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩ a +
        ((((2 * k.val) / p * (π.symm a).val : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold fourierAngle
    have hdivR : (2 : ℝ) * (k.val : ℝ) =
        (((2 * k.val) % p : ℕ) : ℝ) + (p : ℝ) * (((2 * k.val) / p : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    push_cast
    calc 2 * (2 * Real.pi * (k.val : ℝ) * ((π.symm a).val : ℝ) / (p : ℝ))
        = 2 * Real.pi * ((2 : ℝ) * (k.val : ℝ)) * ((π.symm a).val : ℝ) / (p : ℝ) := by ring
      _ = 2 * Real.pi * ((((2 * k.val) % p : ℕ) : ℝ) + (p : ℝ) * (((2 * k.val) / p : ℕ) : ℝ)) *
            ((π.symm a).val : ℝ) / (p : ℝ) := by rw [hdivR]
      _ = 2 * Real.pi * (((2 * k.val) % p : ℕ) : ℝ) * ((π.symm a).val : ℝ) / (p : ℝ) +
            (((2 * k.val) / p : ℕ) : ℝ) * ((π.symm a).val : ℝ) * (2 * Real.pi) := by
          field_simp [hp_ne]
  rw [harg]
  exact Real.sin_add_int_mul_two_pi _ _

/-- Adding two elements in `ZMod p` adds their `fourierAngle`s modulo an integer multiple of `2π`. -/
theorem fourierAngle_add_mod_two_pi (π : Equiv.Perm (ZMod p)) (k : Fin p) (x y : ZMod p) :
    ∃ q : ℤ, fourierAngle π k (π x) + fourierAngle π k (π y) =
      fourierAngle π k (π (x + y)) + (q : ℝ) * (2 * Real.pi) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
  have hdiv : x.val + y.val = (x + y).val + p * ((x.val + y.val) / p) := by
    rw [hval]
    have := Nat.div_add_mod (x.val + y.val) p
    omega
  refine ⟨(k.val * ((x.val + y.val) / p) : ℕ), ?_⟩
  unfold fourierAngle
  simp only [Equiv.symm_apply_apply]
  have hdivR : (x.val : ℝ) + (y.val : ℝ) =
      ((x + y).val : ℝ) + (p : ℝ) * (((x.val + y.val) / p : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  push_cast
  calc 2 * Real.pi * (k.val : ℝ) * (x.val : ℝ) / (p : ℝ) +
        2 * Real.pi * (k.val : ℝ) * (y.val : ℝ) / (p : ℝ)
      = 2 * Real.pi * (k.val : ℝ) * ((x.val : ℝ) + (y.val : ℝ)) / (p : ℝ) := by ring
    _ = 2 * Real.pi * (k.val : ℝ) *
          (((x + y).val : ℝ) + (p : ℝ) * (((x.val + y.val) / p : ℕ) : ℝ)) / (p : ℝ) := by
        rw [hdivR]
    _ = 2 * Real.pi * (k.val : ℝ) * ((x + y).val : ℝ) / (p : ℝ) +
          (k.val : ℝ) * (((x.val + y.val) / p : ℕ) : ℝ) * (2 * Real.pi) := by
        field_simp [hp_ne]

theorem cos_fourierAngle_relabelTarget (π : Equiv.Perm (ZMod p)) (k : Fin p) (a b : ZMod p) :
    Real.cos (fourierAngle π k (relabelTarget π (a, b))) =
      Real.cos (fourierAngle π k a + fourierAngle π k b) := by
  obtain ⟨q, hq⟩ := fourierAngle_add_mod_two_pi π k (π.symm a) (π.symm b)
  simp only [Equiv.apply_symm_apply] at hq
  change Real.cos (fourierAngle π k (π (π.symm a + π.symm b))) = _
  rw [hq, Real.cos_add_int_mul_two_pi]

theorem sin_fourierAngle_relabelTarget (π : Equiv.Perm (ZMod p)) (k : Fin p) (a b : ZMod p) :
    Real.sin (fourierAngle π k (relabelTarget π (a, b))) =
      Real.sin (fourierAngle π k a + fourierAngle π k b) := by
  obtain ⟨q, hq⟩ := fourierAngle_add_mod_two_pi π k (π.symm a) (π.symm b)
  simp only [Equiv.apply_symm_apply] at hq
  change Real.sin (fourierAngle π k (π (π.symm a + π.symm b))) = _
  rw [hq, Real.sin_add_int_mul_two_pi]

/-- Core character orthogonality identity in `fourierAngle` coordinates:
`∑ k : Fin p, cos (α_k + β_k - γ_k) = if c = relabelTarget π (a, b) then p else 0`. -/
theorem sum_cos_fourierAngle_sub (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    ∑ k : Fin p, Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  let m : ℤ := ((π.symm a).val : ℤ) + ((π.symm b).val : ℤ) - ((π.symm c).val : ℤ)
  have harg : ∀ k : Fin p,
      fourierAngle π k a + fourierAngle π k b - fourierAngle π k c =
        2 * Real.pi * (k.val : ℝ) * (m : ℝ) / (p : ℝ) := by
    intro k
    unfold fourierAngle
    dsimp only [m]
    push_cast
    ring
  simp_rw [harg]
  rw [sum_cos_zmod_orthogonality m]
  have hiff : (m : ZMod p) = 0 ↔ c = relabelTarget π (a, b) := by
    dsimp only [m]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero]
    unfold relabelTarget
    constructor
    · intro h
      calc c = π (π.symm c) := (π.apply_symm_apply c).symm
        _ = π (π.symm a + π.symm b) := by rw [← h]
    · intro h
      rw [h, π.symm_apply_apply]
  simp only [hiff]

/-- Single-token Fourier character orthogonality across frequencies `k₁, k₂ : Fin p`. -/
theorem sum_fourier_char_orthogonality (π : Equiv.Perm (ZMod p)) (k₁ k₂ : Fin p) :
    ∑ a : ZMod p,
      (Real.cos (fourierAngle π k₁ a) * Real.cos (fourierAngle π k₂ a) +
        Real.sin (fourierAngle π k₁ a) * Real.sin (fourierAngle π k₂ a)) =
      if k₁ = k₂ then (p : ℝ) else 0 := by
  have htrig : ∀ a : ZMod p,
      Real.cos (fourierAngle π k₁ a) * Real.cos (fourierAngle π k₂ a) +
        Real.sin (fourierAngle π k₁ a) * Real.sin (fourierAngle π k₂ a) =
        Real.cos (fourierAngle π k₁ a - fourierAngle π k₂ a) :=
    fun a => (Real.cos_sub _ _).symm
  simp_rw [htrig]
  let e : Fin p ≃ ZMod p := (zmodEquivFin p).symm.trans π
  rw [← Equiv.sum_comp e]
  have hstep : ∀ x : Fin p,
      fourierAngle π k₁ (e x) - fourierAngle π k₂ (e x) =
        2 * Real.pi * (x.val : ℝ) * (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
    intro x
    unfold fourierAngle
    have hx : (π.symm (e x)).val = x.val := by
      dsimp only [e]
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
    rw [hx]
    push_cast
    ring
  simp_rw [hstep]
  rw [sum_cos_zmod_orthogonality ((k₁.val : ℤ) - (k₂.val : ℤ))]
  have hiff : (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ZMod p) = 0 ↔ k₁ = k₂ := by
    push_cast
    rw [sub_eq_zero]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.isLt,
        Nat.mod_eq_of_lt k₂.isLt] at hv
      exact Fin.ext hv
    · intro h
      rw [h]
  simp only [hiff]

/-- Pairwise sum-character orthogonality across frequencies `k₁, k₂ : Fin p` over `ZMod p × ZMod p`. -/
theorem sum_fourier_pair_orthogonality (π : Equiv.Perm (ZMod p)) (k₁ k₂ : Fin p) :
    ∑ a : ZMod p, ∑ b : ZMod p,
      (Real.cos (fourierAngle π k₁ a + fourierAngle π k₁ b) *
          Real.cos (fourierAngle π k₂ a + fourierAngle π k₂ b) +
        Real.sin (fourierAngle π k₁ a + fourierAngle π k₁ b) *
          Real.sin (fourierAngle π k₂ a + fourierAngle π k₂ b)) =
      if k₁ = k₂ then (p : ℝ) ^ 2 else 0 := by
  have hinner : ∀ a : ZMod p,
      (∑ b : ZMod p,
        (Real.cos (fourierAngle π k₁ a + fourierAngle π k₁ b) *
            Real.cos (fourierAngle π k₂ a + fourierAngle π k₂ b) +
          Real.sin (fourierAngle π k₁ a + fourierAngle π k₁ b) *
            Real.sin (fourierAngle π k₂ a + fourierAngle π k₂ b))) =
        if k₁ = k₂ then (p : ℝ) else 0 := by
    intro a
    have hpt : ∀ b : ZMod p,
        Real.cos (fourierAngle π k₁ a + fourierAngle π k₁ b) *
            Real.cos (fourierAngle π k₂ a + fourierAngle π k₂ b) +
          Real.sin (fourierAngle π k₁ a + fourierAngle π k₁ b) *
            Real.sin (fourierAngle π k₂ a + fourierAngle π k₂ b) =
        Real.cos (fourierAngle π k₁ (relabelTarget π (a, b))) *
            Real.cos (fourierAngle π k₂ (relabelTarget π (a, b))) +
          Real.sin (fourierAngle π k₁ (relabelTarget π (a, b))) *
            Real.sin (fourierAngle π k₂ (relabelTarget π (a, b))) := by
      intro b
      rw [cos_fourierAngle_relabelTarget, cos_fourierAngle_relabelTarget,
        sin_fourierAngle_relabelTarget, sin_fourierAngle_relabelTarget]
    simp_rw [hpt]
    let eRow : ZMod p ≃ ZMod p := Equiv.ofBijective _ (relabelTarget_row_bijective π a)
    change ∑ b : ZMod p,
      (Real.cos (fourierAngle π k₁ (eRow b)) * Real.cos (fourierAngle π k₂ (eRow b)) +
        Real.sin (fourierAngle π k₁ (eRow b)) * Real.sin (fourierAngle π k₂ (eRow b))) = _
    rw [Equiv.sum_comp eRow (fun z =>
      Real.cos (fourierAngle π k₁ z) * Real.cos (fourierAngle π k₂ z) +
        Real.sin (fourierAngle π k₁ z) * Real.sin (fourierAngle π k₂ z))]
    exact sum_fourier_char_orthogonality π k₁ k₂
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  by_cases h : k₁ = k₂
  · simp [h, sq]
  · simp [h]

/-! ### Universal Linear-Readout Capacity Lower Bounds (Instantiating `Theorems.Approximation.LinearReadoutRank`) -/

omit [NeZero p] in
/-- `relabelTarget π` is surjective onto `ZMod p` (via `(c, π 0) ↦ c`). -/
theorem relabelTarget_surjective (π : Equiv.Perm (ZMod p)) :
    Function.Surjective (relabelTarget π) := fun c =>
  ⟨(c, π 0), relabelTarget_zero_right π c⟩

/-- Exact linear independence of the `p` indicator rows `c ↦ if c = a then α else β` in `ZMod p → ℝ`,
instantiated directly from `Theorems.Approximation.linearIndep_constantOffTarget_rows`. -/
theorem linearIndep_indicator_rows (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((p : ℝ) - 1) * β ≠ 0) :
    LinearIndependent ℝ (fun a : ZMod p => fun c : ZMod p => if c = a then α else β) :=
  linearIndep_constantOffTarget_rows (Y := ZMod p) α β hne (by simpa [ZMod.card] using hsum)

/-- **Universal Linear-Readout Capacity Lower Bound (`p ≤ m`):** instantiated directly from
`Theorems.Approximation.linear_readout_rank_lower_bound` on `relabelTarget π`. -/
theorem linear_readout_width_lower_bound {m : ℕ} (π : Equiv.Perm (ZMod p))
    (U : ZMod p → Fin m → ℝ) (h : ZMod p × ZMod p → Fin m → ℝ) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((p : ℝ) - 1) * β ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      (∑ j : Fin m, U c j * h (a, b) j) = if c = relabelTarget π (a, b) then α else β) :
    p ≤ m := by
  have hbound := linear_readout_rank_lower_bound
    (target := relabelTarget π) (relabelTarget_surjective π)
    U h α β hne (by simpa [ZMod.card] using hsum) (fun x c => hexact x.1 x.2 c)
  simpa [ZMod.card] using hbound

/-- Scaled one-hot specialization (`β = 0, α ≠ 0`), instantiated from
`Theorems.Approximation.linear_readout_rank_lower_bound_oneHot`. -/
theorem linear_readout_width_lower_bound_oneHot {m : ℕ} (π : Equiv.Perm (ZMod p))
    (U : ZMod p → Fin m → ℝ) (h : ZMod p × ZMod p → Fin m → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      (∑ j : Fin m, U c j * h (a, b) j) = if c = relabelTarget π (a, b) then α else 0) :
    p ≤ m := by
  have hbound := linear_readout_rank_lower_bound_oneHot
    (target := relabelTarget π) (relabelTarget_surjective π)
    U h α hα (fun x c => hexact x.1 x.2 c)
  simpa [ZMod.card] using hbound

/-- Unconditional centered-margin lower bound (`p - 1 ≤ m`), instantiated from
`Theorems.Approximation.linear_readout_rank_lower_bound_centered`. -/
theorem linear_readout_width_lower_bound_centered {m : ℕ} (π : Equiv.Perm (ZMod p))
    (U : ZMod p → Fin m → ℝ) (h : ZMod p × ZMod p → Fin m → ℝ) (α β : ℝ) (hne : α ≠ β)
    (hexact : ∀ a b c : ZMod p,
      (∑ j : Fin m, U c j * h (a, b) j) = if c = relabelTarget π (a, b) then α else β) :
    p - 1 ≤ m := by
  have hbound := linear_readout_rank_lower_bound_centered
    (target := relabelTarget π) (relabelTarget_surjective π)
    U h α β hne (fun x c => hexact x.1 x.2 c)
  simpa [ZMod.card] using hbound

/-- Zero squared one-hot loss across `ZMod p × ZMod p` forces readout width `p ≤ m`,
instantiated directly from `Theorems.Approximation.linear_readout_rank_lower_bound_zero_sqLoss`. -/
theorem mlp_width_lower_bound_zero_sqLoss {m : ℕ} (π : Equiv.Perm (ZMod p))
    (U : ZMod p → Fin m → ℝ) (h : ZMod p × ZMod p → Fin m → ℝ)
    (hzero : ∀ a b : ZMod p,
      sqOneHotLoss (fun c => ∑ j : Fin m, U c j * h (a, b) j) (relabelTarget π (a, b)) = 0) :
    p ≤ m := by
  have hbound := linear_readout_rank_lower_bound_zero_sqLoss
    (target := relabelTarget π) (relabelTarget_surjective π) U h (fun x => by
      simpa [sqOneHotScoreLoss, sqOneHotLoss, oneHot] using hzero x.1 x.2)
  simpa [ZMod.card] using hbound

end SharedFoundations

/-! ## Section 1: Architecture Family A — MLP (`QuadMLP` & `DeepReLUMLP`) -/

section QuadMLPSection

variable {p m : ℕ} [NeZero p]

/-- 2-layer bias-free one-hot quadratic MLP (Gromov 2023 / Morwani et al. 2024):
`f_θ(a, b)_c = ∑ j : Fin m, U c j * (W1 j a + W2 j b)^2`. -/
structure QuadMLP (p m : ℕ) [NeZero p] where
  W1 : Fin m → ZMod p → ℝ
  W2 : Fin m → ZMod p → ℝ
  U : ZMod p → Fin m → ℝ

/-- Hidden post-activation of unit `j` in a `QuadMLP`: `(W1 j a + W2 j b)^2`. -/
def quadHidden (θ : QuadMLP p m) (x : ZMod p × ZMod p) (j : Fin m) : ℝ :=
  (θ.W1 j x.1 + θ.W2 j x.2) ^ 2

/-- Output logits of a `QuadMLP`. -/
def quadLogits (θ : QuadMLP p m) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ j : Fin m, θ.U c j * quadHidden θ x j

/-- `quadHidden` coincides identically with applying `W1, W2` to the one-hot pair `oneHotPair x`. -/
theorem quadHidden_eq_oneHot (θ : QuadMLP p m) (a b : ZMod p) (j : Fin m) :
    quadHidden θ (a, b) j =
      ((∑ i : ZMod p, θ.W1 j i * oneHot a i) + (∑ i : ZMod p, θ.W2 j i * oneHot b i)) ^ 2 := by
  unfold quadHidden oneHot
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- White-box `Objects.Architecture.RepFactorization` of `QuadMLP` into hidden features
`Fin m → ℝ` and linear head. -/
def quadRepFactorization (p m : ℕ) [NeZero p] :
    RepFactorization (QuadMLP p m) (ZMod p × ZMod p) (Fin m → ℝ) (ZMod p → ℝ) quadLogits where
  featureMap θ x := quadHidden θ x
  head θ h c := ∑ j : Fin m, θ.U c j * h j
  factor_eq _ _ := rfl

theorem quadRepFactorization_intervene_id (θ : QuadMLP p m) (x : ZMod p × ZMod p) :
    (quadRepFactorization p m).intervene id θ x = quadLogits θ x := rfl

theorem quadLogits_hasLinearReadoutFactorization (p m : ℕ) [NeZero p] :
    HasLinearReadoutFactorization m (quadLogits (p := p) (m := m)) :=
  ⟨quadRepFactorization p m, fun θ => ⟨θ.U, fun _ _ => rfl⟩⟩

/-- Indexing equivalence `Fin p × Fin 4 ≃ Fin (4 * p)` for the 4 quadratic neurons per frequency. -/
def quadIdxEquiv (p : ℕ) : Fin p × Fin 4 ≃ Fin (4 * p) where
  toFun q := ⟨4 * q.1.val + q.2.val, by omega⟩
  invFun j := (⟨j.val / 4, by omega⟩, ⟨j.val % 4, by omega⟩)
  left_inv q := by
    rcases q with ⟨⟨k, hk⟩, ⟨r, hr⟩⟩
    ext <;> dsimp only <;> omega
  right_inv j := by
    rcases j with ⟨j, hj⟩
    ext
    dsimp only
    omega

/-- Explicit width-`4 * p` pure quadratic MLP (zero trigonometric activations, zero biases)
computing exact indicator logits `if c = relabelTarget π (a, b) then p else 0` via the
trigonometric polarization identities
`(cos α + cos β)² + (sin α - sin β)² = 2 + 2 cos(α + β)` and
`(cos α + sin β)² + (sin α + cos β)² = 2 + 2 sin(α + β)`. -/
def fourierQuadMLP (π : Equiv.Perm (ZMod p)) : QuadMLP p (4 * p) where
  W1 j a :=
    let k : Fin p := ((quadIdxEquiv p).symm j).1
    let r : Fin 4 := ((quadIdxEquiv p).symm j).2
    let α := fourierAngle π k a
    if r.val = 0 ∨ r.val = 2 then Real.cos α else Real.sin α
  W2 j b :=
    let k : Fin p := ((quadIdxEquiv p).symm j).1
    let r : Fin 4 := ((quadIdxEquiv p).symm j).2
    let β := fourierAngle π k b
    match r.val with
    | 0 => Real.cos β
    | 1 => -Real.sin β
    | 2 => Real.sin β
    | _ => Real.cos β
  U c j :=
    let k : Fin p := ((quadIdxEquiv p).symm j).1
    let r : Fin 4 := ((quadIdxEquiv p).symm j).2
    let γ := fourierAngle π k c
    let base : ℝ := if r.val < 2 then (1 / 2 : ℝ) * Real.cos γ else (1 / 2 : ℝ) * Real.sin γ
    let corr : ℝ :=
      if k.val = 0 ∧ r.val = 0 then
        (1 / 4 : ℝ) * ∑ k' : Fin p,
          (Real.cos (fourierAngle π k' c) + Real.sin (fourierAngle π k' c))
      else 0
    base - corr

/-- Extracted internal cosine coordinate of frequency `k` from `quadHidden`. -/
def quadCosCoord (θ : QuadMLP p (4 * p)) (x : ZMod p × ZMod p) (k : Fin p) : ℝ :=
  (1 / 2 : ℝ) *
    (quadHidden θ x (quadIdxEquiv p (k, 0)) + quadHidden θ x (quadIdxEquiv p (k, 1))) - 1

/-- Extracted internal sine coordinate of frequency `k` from `quadHidden`. -/
def quadSinCoord (θ : QuadMLP p (4 * p)) (x : ZMod p × ZMod p) (k : Fin p) : ℝ :=
  (1 / 2 : ℝ) *
    (quadHidden θ x (quadIdxEquiv p (k, 2)) + quadHidden θ x (quadIdxEquiv p (k, 3))) - 1

private theorem fourierQuadMLP_hidden_pair01 (π : Equiv.Perm (ZMod p)) (a b : ZMod p) (k : Fin p) :
    quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 0)) +
      quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 1)) =
      2 + 2 * Real.cos (fourierAngle π k a + fourierAngle π k b) := by
  unfold quadHidden fourierQuadMLP
  simp only [Equiv.symm_apply_apply]
  change (Real.cos (fourierAngle π k a) + Real.cos (fourierAngle π k b)) ^ 2 +
      (Real.sin (fourierAngle π k a) + -Real.sin (fourierAngle π k b)) ^ 2 = _
  have h1 := Real.cos_sq_add_sin_sq (fourierAngle π k a)
  have h2 := Real.cos_sq_add_sin_sq (fourierAngle π k b)
  rw [Real.cos_add]
  nlinarith

private theorem fourierQuadMLP_hidden_pair23 (π : Equiv.Perm (ZMod p)) (a b : ZMod p) (k : Fin p) :
    quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 2)) +
      quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 3)) =
      2 + 2 * Real.sin (fourierAngle π k a + fourierAngle π k b) := by
  unfold quadHidden fourierQuadMLP
  simp only [Equiv.symm_apply_apply]
  change (Real.cos (fourierAngle π k a) + Real.sin (fourierAngle π k b)) ^ 2 +
      (Real.sin (fourierAngle π k a) + Real.cos (fourierAngle π k b)) ^ 2 = _
  have h1 := Real.cos_sq_add_sin_sq (fourierAngle π k a)
  have h2 := Real.cos_sq_add_sin_sq (fourierAngle π k b)
  rw [Real.sin_add]
  nlinarith

private theorem fourierQuadMLP_hidden_zero0 (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    quadHidden (fourierQuadMLP π) (a, b)
      (quadIdxEquiv p (⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩, 0)) = 4 := by
  unfold quadHidden fourierQuadMLP
  simp only [Equiv.symm_apply_apply, fourierAngle_freq_zero, Real.cos_zero]
  norm_num

/-- **Exact Internal Fourier Representation Theorem for `QuadMLP`:** the hidden representation of
`fourierQuadMLP π` encodes the exact discrete Fourier character `(cos(α_k + β_k), sin(α_k + β_k))`
at every frequency `k : Fin p`, with unit-circle norm per frequency, total spectral energy `p`, and
exact orthogonality across distinct frequencies over `ZMod p × ZMod p`. -/
theorem quadMLP_internal_fourier_rep (π : Equiv.Perm (ZMod p)) :
    (∀ a b : ZMod p, ∀ k : Fin p,
      quadCosCoord (fourierQuadMLP π) (a, b) k =
        Real.cos (fourierAngle π k a + fourierAngle π k b)) ∧
    (∀ a b : ZMod p, ∀ k : Fin p,
      quadSinCoord (fourierQuadMLP π) (a, b) k =
        Real.sin (fourierAngle π k a + fourierAngle π k b)) ∧
    (∀ a b : ZMod p, ∀ k : Fin p,
      (quadCosCoord (fourierQuadMLP π) (a, b) k) ^ 2 +
        (quadSinCoord (fourierQuadMLP π) (a, b) k) ^ 2 = 1) ∧
    (∀ a b : ZMod p,
      ∑ k : Fin p, ((quadCosCoord (fourierQuadMLP π) (a, b) k) ^ 2 +
        (quadSinCoord (fourierQuadMLP π) (a, b) k) ^ 2) = (p : ℝ)) ∧
    (∀ k₁ k₂ : Fin p,
      ∑ a : ZMod p, ∑ b : ZMod p,
        (quadCosCoord (fourierQuadMLP π) (a, b) k₁ * quadCosCoord (fourierQuadMLP π) (a, b) k₂ +
          quadSinCoord (fourierQuadMLP π) (a, b) k₁ * quadSinCoord (fourierQuadMLP π) (a, b) k₂) =
        if k₁ = k₂ then (p : ℝ) ^ 2 else 0) := by
  have hcos : ∀ a b : ZMod p, ∀ k : Fin p,
      quadCosCoord (fourierQuadMLP π) (a, b) k =
        Real.cos (fourierAngle π k a + fourierAngle π k b) := by
    intro a b k
    unfold quadCosCoord
    rw [fourierQuadMLP_hidden_pair01]
    ring
  have hsin : ∀ a b : ZMod p, ∀ k : Fin p,
      quadSinCoord (fourierQuadMLP π) (a, b) k =
        Real.sin (fourierAngle π k a + fourierAngle π k b) := by
    intro a b k
    unfold quadSinCoord
    rw [fourierQuadMLP_hidden_pair23]
    ring
  refine ⟨hcos, hsin, ?_, ?_, ?_⟩
  · intro a b k
    rw [hcos, hsin, Real.cos_sq_add_sin_sq]
  · intro a b
    have h1 : ∀ k : Fin p, (quadCosCoord (fourierQuadMLP π) (a, b) k) ^ 2 +
        (quadSinCoord (fourierQuadMLP π) (a, b) k) ^ 2 = 1 :=
      fun k => by rw [hcos, hsin, Real.cos_sq_add_sin_sq]
    simp_rw [h1]
    simp
  · intro k₁ k₂
    simp_rw [hcos, hsin]
    exact sum_fourier_pair_orthogonality π k₁ k₂

/-- **Exact Expressivity of `QuadMLP` (logits):** for every `p ≥ 1` and every permutation `π`,
the pure-quadratic width-`4 * p` MLP `fourierQuadMLP π` computes exact indicator logits
`if c = relabelTarget π (a, b) then p else 0` across all `p²` inputs. -/
theorem quadMLP_exact_logits (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    quadLogits (fourierQuadMLP π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  unfold quadLogits
  rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
  let S : ℝ := ∑ k' : Fin p,
    (Real.cos (fourierAngle π k' c) + Real.sin (fourierAngle π k' c))
  have hterm : ∀ k : Fin p,
      (∑ r : Fin 4, (fourierQuadMLP π).U c (quadIdxEquiv p (k, r)) *
        quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, r))) =
      (Real.cos (fourierAngle π k c) + Real.sin (fourierAngle π k c) +
        Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c)) -
      (if k.val = 0 then S else 0) := by
    intro k
    rw [Fin.sum_univ_four]
    have h01 := fourierQuadMLP_hidden_pair01 π a b k
    have h23 := fourierQuadMLP_hidden_pair23 π a b k
    have hU : ∀ r : Fin 4, (fourierQuadMLP π).U c (quadIdxEquiv p (k, r)) =
        (if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
          else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)) -
        (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * S else 0) := by
      intro r
      simp [fourierQuadMLP, S]
    rw [hU 0, hU 1, hU 2, hU 3]
    have h01' :
        ((1 / 2 : ℝ) * Real.cos (fourierAngle π k c)) *
          quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 0)) +
        ((1 / 2 : ℝ) * Real.cos (fourierAngle π k c)) *
          quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 1)) =
        Real.cos (fourierAngle π k c) +
          Real.cos (fourierAngle π k c) *
            Real.cos (fourierAngle π k a + fourierAngle π k b) := by
      rw [← mul_add, h01]; ring
    have h23' :
        ((1 / 2 : ℝ) * Real.sin (fourierAngle π k c)) *
          quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 2)) +
        ((1 / 2 : ℝ) * Real.sin (fourierAngle π k c)) *
          quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 3)) =
        Real.sin (fourierAngle π k c) +
          Real.sin (fourierAngle π k c) *
            Real.sin (fourierAngle π k a + fourierAngle π k b) := by
      rw [← mul_add, h23]; ring
    have hcos_sub := Real.cos_sub (fourierAngle π k a + fourierAngle π k b) (fourierAngle π k c)
    have hv3 : (3 : Fin 4).val = 3 := rfl
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩ := Fin.ext hk0
      have hh0 : quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 0)) = 4 := by
        rw [hk_eq]
        exact fourierQuadMLP_hidden_zero0 π a b
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hk0, and_self,
        and_false, ↓reduceIte, sub_zero, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
        show ¬((2 : ℕ) < 2) by decide, show ¬((3 : ℕ) < 2) by decide,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide]
      have hsub0 : ((1 / 2 : ℝ) * Real.cos (fourierAngle π k c) - (1 / 4 : ℝ) * S) *
          quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 0)) =
          ((1 / 2 : ℝ) * Real.cos (fourierAngle π k c)) *
          quadHidden (fourierQuadMLP π) (a, b) (quadIdxEquiv p (k, 0)) - S := by
        rw [hh0]; ring
      linarith
    · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hk0, false_and,
        ↓reduceIte, sub_zero, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
        show ¬((2 : ℕ) < 2) by decide, show ¬((3 : ℕ) < 2) by decide]
      linarith
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hS_cancel : (∑ k : Fin p, if k.val = 0 then S else 0) = S := by
    let k0 : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
    have hpt : ∀ k : Fin p, (if k.val = 0 then S else 0) = if k = k0 then S else 0 := by
      intro k
      by_cases h : k = k0
      · subst h; simp [k0]
      · have hne : k.val ≠ 0 := fun hv => h (Fin.ext hv)
        simp [h, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hS_cancel]
  have hS_def : (∑ k : Fin p, Real.cos (fourierAngle π k c)) +
      (∑ k : Fin p, Real.sin (fourierAngle π k c)) = S := by
    dsimp only [S]
    rw [Finset.sum_add_distrib]
  rw [hS_def, add_sub_cancel_left]
  exact sum_cos_fourierAngle_sub π a b c

/-- **Exact Classification of `QuadMLP`:** margin `p` and unique argmax equal to `relabelTarget π`
globally across all `(a, b) ∈ ZMod p × ZMod p`. -/
theorem quadMLP_exact_relabelTarget (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    quadLogits (fourierQuadMLP π) (a, b) (relabelTarget π (a, b)) = (p : ℝ) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      quadLogits (fourierQuadMLP π) (a, b) c = 0) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      quadLogits (fourierQuadMLP π) (a, b) c <
        quadLogits (fourierQuadMLP π) (a, b) (relabelTarget π (a, b))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  refine ⟨?_, ?_, ?_⟩
  · rw [quadMLP_exact_logits]; simp
  · intro c hc; rw [quadMLP_exact_logits]; simp [hc]
  · intro c hc; rw [quadMLP_exact_logits, quadMLP_exact_logits]; simp [hc, hp_pos]

/-- Multi-resource `CostVector` of a `QuadMLP p m`:
`3 * p * m` scalar weights (`W1`, `W2`, `U`), `2 * m * (p + 1)` forward FLOPs (sparse one-hot
lookup + add + square = `2 * m`, dense readout `U h` = `2 * p * m`), memory `3 * p * m + m`,
depth/latency `2`. -/
def quadMLPCost (p m : ℕ) : CostVector :=
  CostVector.dense (3 * p * m : ℕ) (2 * m * (p + 1) : ℕ) (3 * p * m + m : ℕ) (2 : ℕ) 0

/-- Exact quadratic parameter and FLOP scaling `O(p²)` of `fourierQuadMLP π` (width `4 * p`). -/
theorem quadMLP_cost (π : Equiv.Perm (ZMod p)) :
    (quadMLPCost p (4 * p)).params = ((12 * p * p : ℕ) : ℝ≥0∞) ∧
    (quadMLPCost p (4 * p)).totalFlops = ((8 * p * (p + 1) : ℕ) : ℝ≥0∞) ∧
    (quadMLPCost p (4 * p)).latency = (2 : ℝ≥0∞) ∧
    quadLogits (fourierQuadMLP π) (π 0, π 0) (π 0) = (p : ℝ) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · unfold quadMLPCost CostVector.dense
    dsimp only
    congr 1
    ring
  · unfold quadMLPCost CostVector.dense
    dsimp only
    congr 1
    ring
  · rw [quadMLP_exact_logits, relabelTarget_zero_left]
    simp

/-- **MLP Width Capacity Lower Bound (`p ≤ m`):** any 2-layer architecture `f(a, b)_c = ∑ j, U c j * h (a, b) j`
producing exact indicator logits `if c = relabelTarget π (a, b) then α else β` with `α ≠ β` and
`α + ((p : ℝ) - 1) * β ≠ 0` must have hidden width `m ≥ p`. -/
theorem mlp_width_lower_bound (π : Equiv.Perm (ZMod p))
    (U : ZMod p → Fin m → ℝ) (h : ZMod p × ZMod p → Fin m → ℝ) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((p : ℝ) - 1) * β ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      (∑ j : Fin m, U c j * h (a, b) j) = if c = relabelTarget π (a, b) then α else β) :
    p ≤ m :=
  linear_readout_width_lower_bound π U h α β hne hsum hexact

/-- Width capacity lower bound specialized to `QuadMLP p m` with exact scaled one-hot logits. -/
theorem quadMLP_width_lower_bound (π : Equiv.Perm (ZMod p)) (θ : QuadMLP p m)
    (α : ℝ) (hα : α ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      quadLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else 0) :
    p ≤ m :=
  linear_readout_width_lower_bound_oneHot π θ.U (quadHidden θ) α hα hexact

end QuadMLPSection

/-! ### 1B. Depth-`L` ReLU / Piecewise-Affine MLP & `Models.Grammar.Arch` Integration -/

section DeepReLUMLPSection

open Spec TorchLean OpenTheory.Objects.Architecture OpenTheory.Objects.Architecture.Arch OpenTheory.Objects.Architecture.Properties

variable {p : ℕ} [NeZero p]

/-- Exact piecewise-linear hat-basis identity for integers `s, t ∈ {0, …, 2p - 2}` using only
`2 * p` ReLU basis units `r ↦ max (s + 1 - r) 0`. -/
private theorem sum_hat_relu_eq_indicator {m : ℕ} (hm : 2 * p ≤ m)
    (s t : ℕ) (hs : s ≤ 2 * p - 2) (ht : t ≤ 2 * p - 2) :
    (∑ r : Fin m,
      ((if r.val < 2 * p then
          (if r.val = t then (1 : ℝ) else 0) -
          (if r.val = t + 1 then (2 : ℝ) else 0) +
          (if r.val = t + 2 then (1 : ℝ) else 0)
        else 0) *
      (if r.val < 2 * p then max ((s : ℝ) + 1 - (r.val : ℝ)) 0 else 0))) =
    if s = t then (1 : ℝ) else 0 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have ht0 : t < m := by omega
  have ht1 : t + 1 < m := by omega
  have hpt : ∀ r : Fin m,
      ((if r.val < 2 * p then
          (if r.val = t then (1 : ℝ) else 0) -
          (if r.val = t + 1 then (2 : ℝ) else 0) +
          (if r.val = t + 2 then (1 : ℝ) else 0)
        else 0) *
      (if r.val < 2 * p then max ((s : ℝ) + 1 - (r.val : ℝ)) 0 else 0)) =
      (if r = ⟨t, ht0⟩ then max ((s : ℝ) + 1 - (t : ℝ)) 0 else 0) -
      (if r = ⟨t + 1, ht1⟩ then 2 * max ((s : ℝ) - (t : ℝ)) 0 else 0) +
      (if r.val = t + 2 ∧ r.val < 2 * p then max ((s : ℝ) - (t : ℝ) - 1) 0 else 0) := by
    intro r
    by_cases hr : r.val < 2 * p
    · have h0 : r.val = t ↔ r = ⟨t, ht0⟩ := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have h1 : r.val = t + 1 ↔ r = ⟨t + 1, ht1⟩ :=
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp only [hr, ↓reduceIte, h0, h1, and_true]
      by_cases he0 : r = ⟨t, ht0⟩
      · subst he0
        have hn1 : (⟨t, ht0⟩ : Fin m) ≠ ⟨t + 1, ht1⟩ := by
          intro h; exact absurd (congrArg Fin.val h) (by omega)
        simp [hn1]
      · by_cases he1 : r = ⟨t + 1, ht1⟩
        · subst he1
          simp [he0]
        · by_cases he2 : r.val = t + 2
          · simp [he0, he1, he2]
            congr 1
            ring
          · simp [he0, he1, he2]
    · have hn0 : r ≠ ⟨t, ht0⟩ := fun h => hr (by rw [h]; dsimp only; omega)
      have hn1 : r ≠ ⟨t + 1, ht1⟩ := fun h => hr (by rw [h]; dsimp only; omega)
      simp [hr, hn0, hn1]
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hterm2 :
      (∑ r : Fin m, if r.val = t + 2 ∧ r.val < 2 * p then max ((s : ℝ) - (t : ℝ) - 1) 0 else 0) =
      max ((s : ℝ) - (t : ℝ) - 1) 0 := by
    by_cases ht2 : t + 2 < 2 * p
    · have ht2m : t + 2 < m := by omega
      have hiff : ∀ r : Fin m, (r.val = t + 2 ∧ r.val < 2 * p) ↔ r = ⟨t + 2, ht2m⟩ := by
        intro r
        constructor
        · intro h; exact Fin.ext h.1
        · intro h; rw [h]; exact ⟨rfl, ht2⟩
      simp_rw [hiff]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · have hzero : ∀ r : Fin m, ¬ (r.val = t + 2 ∧ r.val < 2 * p) := by
        intro r h; omega
      simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
      have hst : s ≤ t := by omega
      have hle : (s : ℝ) - (t : ℝ) - 1 ≤ 0 := by
        have : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
        linarith
      rw [max_eq_right hle]
  rw [hterm2]
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have h1 : (s : ℝ) + 1 - (t : ℝ) ≤ 0 := by
      have : s + 1 ≤ t := hlt
      have : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (s : ℝ) - (t : ℝ) ≤ 0 := by linarith
    have h3 : (s : ℝ) - (t : ℝ) - 1 ≤ 0 := by linarith
    rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    simp [Nat.ne_of_lt hlt]
  · have h1 : max ((s : ℝ) + 1 - (s : ℝ)) 0 = 1 := by
      have : (s : ℝ) + 1 - (s : ℝ) = 1 := by ring
      rw [this, max_eq_left (by norm_num)]
    have h2 : max ((s : ℝ) - (s : ℝ)) 0 = 0 := by simp
    have h3 : max ((s : ℝ) - (s : ℝ) - 1) 0 = 0 := by
      have : (s : ℝ) - (s : ℝ) - 1 = -1 := by ring
      rw [this, max_eq_right (by norm_num)]
    rw [h1, h2, h3]
    simp
  · have hs1 : t + 1 ≤ s := hgt
    have hs1R : (t : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs1
    have h1 : 0 ≤ (s : ℝ) + 1 - (t : ℝ) := by linarith
    have h2 : 0 ≤ (s : ℝ) - (t : ℝ) := by linarith
    have h3 : 0 ≤ (s : ℝ) - (t : ℝ) - 1 := by linarith
    rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
    simp [Nat.ne_of_gt hgt]
    ring

/-- Encode a token pair `(a, b) : ZMod p × ZMod p` into a zero-padded `Tensor ℝ [m]`
storing `oneHot a` in indices `0 .. p - 1` and `oneHot b` in indices `p .. 2 * p - 1`. -/
def oneHotPairTensor (m : ℕ) (x : ZMod p × ZMod p) : Tensor ℝ [m] :=
  OpenTheory.Objects.Architecture.Torch.vector fun i : Fin m =>
    if i.val < p then
      oneHot x.1 (i.val : ZMod p)
    else if i.val < 2 * p then
      oneHot x.2 ((i.val - p : ℕ) : ZMod p)
    else 0

private theorem getScalar_torchVector {m : ℕ} (f : Fin m → ℝ) (i : Fin m) :
    Tensor.getScalar (OpenTheory.Objects.Architecture.Torch.vector f) i = f i := by
  simp [OpenTheory.Objects.Architecture.Torch.vector, Tensor.getScalar_eq_apply]

private theorem get2_torchMatrix {d o : ℕ} (W : Matrix (Fin o) (Fin d) ℝ) (i : Fin o) (j : Fin d) :
    Tensor.get2 (OpenTheory.Objects.Architecture.Torch.matrix W) i j = W i j := by
  simp [OpenTheory.Objects.Architecture.Torch.matrix, Spec.get2_eq]

private theorem getScalar_reluSpec {m : ℕ} (x : Tensor ℝ [m]) (i : Fin m) :
    Tensor.getScalar (Activation.reluSpec x) i = max (Tensor.getScalar x i) 0 := by
  simp [Activation.reluSpec, Tensor.getScalar_eq_apply, Tensor.map, Activation.Math.reluSpec_eq_max]

/-- First hidden ReLU layer computing `r ↦ max (v(a) + v(b) + 1 - r) 0` for `r < 2 * p`. -/
def reluModFirstLayer (m : ℕ) (π : Equiv.Perm (ZMod p)) :
    LinearSpec ℝ m m where
  weights := OpenTheory.Objects.Architecture.Torch.matrix (Matrix.of fun r j : Fin m =>
    if r.val < 2 * p then
      if j.val < p then
        ((π.symm (j.val : ZMod p)).val : ℝ)
      else if j.val < 2 * p then
        ((π.symm ((j.val - p : ℕ) : ZMod p)).val : ℝ)
      else 0
    else 0)
  bias := OpenTheory.Objects.Architecture.Torch.vector fun r : Fin m =>
    if r.val < 2 * p then 1 - (r.val : ℝ) else 0

/-- Identity pass-through hidden ReLU layer (`W = I_m`, `b = 0`) preserving every nonnegative
hidden representation across arbitrary depth `L ≥ 2`. -/
def reluIdLayer (m : ℕ) : LinearSpec ℝ m m where
  weights := OpenTheory.Objects.Architecture.Torch.matrix (1 : Matrix (Fin m) (Fin m) ℝ)
  bias := OpenTheory.Objects.Architecture.Torch.vector (fun _ => 0)

/-- Final linear readout layer mapping the `2 * p` ReLU basis units to exact one-hot logits on
`ZMod p` via the piecewise-linear hat-basis identity. -/
def reluModHeadLayer (m : ℕ) (π : Equiv.Perm (ZMod p)) :
    LinearSpec ℝ m p where
  weights := OpenTheory.Objects.Architecture.Torch.matrix (Matrix.of fun (c : Fin p) (r : Fin m) =>
    if r.val < 2 * p then
      let t0 : ℕ := (π.symm ((zmodEquivFin p).symm c)).val
      let w0 : ℝ :=
        (if r.val = t0 then 1 else 0) - (if r.val = t0 + 1 then 2 else 0) +
          (if r.val = t0 + 2 then 1 else 0)
      let w1 : ℝ :=
        if t0 + p ≤ 2 * p - 2 then
          (if r.val = t0 + p then 1 else 0) - (if r.val = t0 + p + 1 then 2 else 0) +
            (if r.val = t0 + p + 2 then 1 else 0)
        else 0
      w0 + w1
    else 0)
  bias := OpenTheory.Objects.Architecture.Torch.vector (fun _ => 0)

private theorem reluModFirstLayer_eval {m : ℕ} (hm : 2 * p ≤ m) (π : Equiv.Perm (ZMod p))
    (a b : ZMod p) (r : Fin m) :
    Tensor.getScalar (Activation.reluSpec (linearSpec (reluModFirstLayer m π)
      (oneHotPairTensor m (a, b)))) r =
      if r.val < 2 * p then
        max ((((π.symm a).val + (π.symm b).val : ℕ) : ℝ) + 1 - (r.val : ℝ)) 0
      else 0 := by
  rw [getScalar_reluSpec, OpenTheory.Objects.Architecture.Torch.affine_coordinate]
  simp only [reluModFirstLayer, get2_torchMatrix, getScalar_torchVector, Matrix.of_apply]
  by_cases hr : r.val < 2 * p
  · simp only [hr, ↓reduceIte]
    have hsum :
        (∑ j : Fin m,
          (if j.val < p then ((π.symm (j.val : ZMod p)).val : ℝ)
           else if j.val < 2 * p then ((π.symm ((j.val - p : ℕ) : ZMod p)).val : ℝ)
           else 0) *
          Tensor.getScalar (oneHotPairTensor m (a, b)) j) =
        ((π.symm a).val : ℝ) + ((π.symm b).val : ℝ) := by
      let ja : Fin m := ⟨a.val, lt_of_lt_of_le (ZMod.val_lt a) (by omega)⟩
      let jb : Fin m := ⟨p + b.val, lt_of_lt_of_le (by have := ZMod.val_lt b; omega) hm⟩
      have hpt : ∀ j : Fin m,
          (if j.val < p then ((π.symm (j.val : ZMod p)).val : ℝ)
           else if j.val < 2 * p then ((π.symm ((j.val - p : ℕ) : ZMod p)).val : ℝ)
           else 0) *
          Tensor.getScalar (oneHotPairTensor m (a, b)) j =
          (if j = ja then ((π.symm a).val : ℝ) else 0) +
          (if j = jb then ((π.symm b).val : ℝ) else 0) := by
        intro j
        rw [oneHotPairTensor, getScalar_torchVector]
        by_cases hj1 : j.val < p
        · have hjnb : j ≠ jb := by
            intro h; have := congrArg Fin.val h; dsimp [jb] at this; omega
          simp only [hj1, ↓reduceIte, hjnb, add_zero]
          have hiff : ((j.val : ZMod p) = a) ↔ j = ja := by
            constructor
            · intro h
              apply Fin.ext
              have hv := congrArg ZMod.val h
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj1] at hv
              exact hv
            · intro h
              rw [h]
              exact ZMod.natCast_zmod_val a
          by_cases heq : j = ja
          · subst heq
            simp [oneHot, ja]
          · have hcast : (j.val : ZMod p) ≠ a := fun h => heq (hiff.mp h)
            simp [heq, hcast, oneHot]
        · by_cases hj2 : j.val < 2 * p
          · have hjna : j ≠ ja := by
              intro h; have := congrArg Fin.val h; dsimp [ja] at this
              have := ZMod.val_lt a; omega
            simp only [hj1, hj2, ↓reduceIte, hjna, zero_add]
            have hiff : (((j.val - p : ℕ) : ZMod p) = b) ↔ j = jb := by
              constructor
              · intro h
                apply Fin.ext
                have hv := congrArg ZMod.val h
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
                dsimp [jb]
                omega
              · intro h
                rw [h]
                dsimp [jb]
                rw [Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]
            by_cases heq : j = jb
            · subst heq
              simp [oneHot, jb]
            · have hcast : ((j.val - p : ℕ) : ZMod p) ≠ b := fun h => heq (hiff.mp h)
              simp [heq, hcast, oneHot]
          · have hjna : j ≠ ja := by
              intro h; have := congrArg Fin.val h; dsimp [ja] at this
              have := ZMod.val_lt a; omega
            have hjnb : j ≠ jb := by
              intro h; have := congrArg Fin.val h; dsimp [jb] at this
              have := ZMod.val_lt b; omega
            simp [hj1, hj2, hjna, hjnb]
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    push_cast
    congr 1
    ring
  · simp [hr]

private theorem reluIdLayer_apply_nonneg {m : ℕ} (x : Tensor ℝ [m])
    (hnn : ∀ i : Fin m, 0 ≤ Tensor.getScalar x i) :
    (reluLayer m).apply (linearPack (reluIdLayer m)) x = x := by
  rw [reluLayer_apply]
  apply Tensor.Internal.Rep.ext
  rintro ⟨i, ⟨⟩⟩
  change Tensor.getScalar (Activation.reluSpec (linearSpec (reluIdLayer m) x)) i =
    Tensor.getScalar x i
  rw [getScalar_reluSpec, OpenTheory.Objects.Architecture.Torch.affine_coordinate]
  simp only [reluIdLayer, get2_torchMatrix, getScalar_torchVector, add_zero, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact max_eq_left (hnn i)

private theorem deepReluMlp_id_apply_nonneg (k m : ℕ) (x : Tensor ℝ [m])
    (hnn : ∀ i : Fin m, 0 ≤ Tensor.getScalar x i) :
    (deepReluMlp k m).apply (stackPack fun _ : Fin k => linearPack (reluIdLayer m)) x = x := by
  induction k generalizing x with
  | zero => rfl
  | succ n ih =>
    have hstep : (deepReluMlp (n + 1) m).apply
        (stackPack fun _ : Fin (n + 1) => linearPack (reluIdLayer m)) x =
        (deepReluMlp n m).apply (stackPack fun _ : Fin n => linearPack (reluIdLayer m))
          ((reluLayer m).apply (linearPack (reluIdLayer m)) x) :=
      apply_seq_append (reluLayer m) (deepReluMlp n m)
        (linearPack (reluIdLayer m)) (stackPack fun _ : Fin n => linearPack (reluIdLayer m)) x
    rw [hstep, reluIdLayer_apply_nonneg x hnn]
    exact ih x hnn

/-- Arbitrary-depth (`L ≥ 2`, width `m`) ReLU MLP wrapping `Models.Grammar.Properties.deepReluMlpHead`
(`L - 1` hidden ReLU layers + 1 linear readout layer, total depth `L`). -/
structure DeepReLUMLP (p L m : ℕ) [NeZero p] where
  hiddenLayers : Fin (L - 1) → LinearSpec ℝ m m
  head : LinearSpec ℝ m p

/-- Parameter pack matching the `Models.Grammar.Arch` ABI of `deepReluMlpHead (L - 1) m p`. -/
def DeepReLUMLP.toPack {L m : ℕ} (θ : DeepReLUMLP p L m) :
    TensorPack ℝ (repPs [[m, m], [m]] (L - 1) ++ [[p, m], [p]]) :=
  (stackPack fun i => linearPack (θ.hiddenLayers i)).append (linearPack θ.head)

/-- Forward evaluation of `DeepReLUMLP` as a `Models.Grammar.Properties.deepReluMlpHead` term. -/
def DeepReLUMLP.evalTensor {L m : ℕ} (θ : DeepReLUMLP p L m) (x : Tensor ℝ [m]) : Tensor ℝ [p] :=
  (deepReluMlpHead (L - 1) m p).apply θ.toPack x

/-- Output logits of `DeepReLUMLP` on one-hot token pair `(a, b) : ZMod p × ZMod p`. -/
def deepReLULogits {L m : ℕ} (θ : DeepReLUMLP p L m)
    (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  Tensor.getScalar (θ.evalTensor (oneHotPairTensor m x)) (zmodEquivFin p c)

/-- Explicit depth-`L` (`L ≥ 2`), width-`m` (`m ≥ 2 * p`) ReLU MLP computing `relabelTarget π`
exactly with `L - 2` nonnegative identity pass-through ReLU layers. -/
def constructDeepReLUMLP (L m : ℕ) (π : Equiv.Perm (ZMod p)) : DeepReLUMLP p L m where
  hiddenLayers i :=
    if i.val = 0 then reluModFirstLayer m π else reluIdLayer m
  head := reluModHeadLayer m π

/-- **Exact Expressivity of Arbitrary-Depth ReLU MLP (`L ≥ 2`, `m ≥ 2 * p`):** computes exact
one-hot indicator logits `oneHot (relabelTarget π (a, b)) c` globally across `ZMod p × ZMod p`. -/
theorem deepReLUMLP_exact_logits {L m : ℕ} (hL : 2 ≤ L) (hm : 2 * p ≤ m)
    (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    deepReLULogits (constructDeepReLUMLP L m π) (a, b) c =
      oneHot (relabelTarget π (a, b)) c := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 2 := ⟨L - 2, by omega⟩
  let θ := constructDeepReLUMLP (k + 2) m π
  let x0 := oneHotPairTensor m (a, b)
  let h1 : Tensor ℝ [m] := Activation.reluSpec (linearSpec (reluModFirstLayer m π) x0)
  have h1_nn : ∀ i : Fin m, 0 ≤ Tensor.getScalar h1 i := by
    intro i
    rw [getScalar_reluSpec]
    exact le_max_right _ _
  have hstack :
      (deepReluMlp (k + 1) m).apply (stackPack fun i => linearPack (θ.hiddenLayers i)) x0 = h1 := by
    let layers : Fin (k + 1) → LinearSpec ℝ m m := θ.hiddenLayers
    have hstep : (deepReluMlp (k + 1) m).apply (stackPack fun i => linearPack (layers i)) x0 =
        (deepReluMlp k m).apply (stackPack fun i : Fin k => linearPack (layers i.succ))
          ((reluLayer m).apply (linearPack (layers 0)) x0) :=
      apply_seq_append (reluLayer m) (deepReluMlp k m)
        (linearPack (layers 0)) (stackPack fun i : Fin k => linearPack (layers i.succ)) x0
    change (deepReluMlp (k + 1) m).apply (stackPack fun i => linearPack (layers i)) x0 = h1
    rw [hstep, reluLayer_apply]
    have hfirst : layers 0 = reluModFirstLayer m π := by
      simp [layers, θ, constructDeepReLUMLP]
    have htail : (fun i : Fin k => linearPack (layers i.succ)) =
        (fun _ : Fin k => linearPack (reluIdLayer m)) := by
      funext i
      simp [layers, θ, constructDeepReLUMLP]
    rw [hfirst, htail]
    exact deepReluMlp_id_apply_nonneg k m h1 h1_nn
  unfold deepReLULogits DeepReLUMLP.evalTensor DeepReLUMLP.toPack
  rw [deepReluMlpHead, apply_seq_append]
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  change Tensor.getScalar (linearSpec (reluModHeadLayer m π)
    ((deepReluMlp (k + 1) m).apply (stackPack fun i => linearPack (θ.hiddenLayers i)) x0))
    (zmodEquivFin p c) = _
  rw [hstack, OpenTheory.Objects.Architecture.Torch.affine_coordinate]
  simp only [reluModHeadLayer, get2_torchMatrix, getScalar_torchVector, Matrix.of_apply, add_zero,
    Equiv.symm_apply_apply]
  have h1_val : ∀ r : Fin m,
      Tensor.getScalar h1 r =
        if r.val < 2 * p then
          max ((((π.symm a).val + (π.symm b).val : ℕ) : ℝ) + 1 - (r.val : ℝ)) 0
        else 0 :=
    fun r => reluModFirstLayer_eval hm π a b r
  simp_rw [h1_val]
  let s : ℕ := (π.symm a).val + (π.symm b).val
  let t0 : ℕ := (π.symm c).val
  have hs_le : s ≤ 2 * p - 2 := by
    have ha := ZMod.val_lt (π.symm a)
    have hb := ZMod.val_lt (π.symm b)
    omega
  have ht0_lt : t0 < p := ZMod.val_lt (π.symm c)
  have ht0_le : t0 ≤ 2 * p - 2 := by omega
  have hsplit_sum :
      (∑ r : Fin m,
        (if r.val < 2 * p then
          ((if r.val = t0 then (1 : ℝ) else 0) - (if r.val = t0 + 1 then 2 else 0) +
            (if r.val = t0 + 2 then 1 else 0)) +
          (if t0 + p ≤ 2 * p - 2 then
            (if r.val = t0 + p then 1 else 0) - (if r.val = t0 + p + 1 then 2 else 0) +
              (if r.val = t0 + p + 2 then 1 else 0)
          else 0)
        else 0) *
        (if r.val < 2 * p then max ((s : ℝ) + 1 - (r.val : ℝ)) 0 else 0)) =
      (if s = t0 then (1 : ℝ) else 0) +
      (if t0 + p ≤ 2 * p - 2 then (if s = t0 + p then (1 : ℝ) else 0) else 0) := by
    have hpt : ∀ r : Fin m,
        (if r.val < 2 * p then
          ((if r.val = t0 then (1 : ℝ) else 0) - (if r.val = t0 + 1 then 2 else 0) +
            (if r.val = t0 + 2 then 1 else 0)) +
          (if t0 + p ≤ 2 * p - 2 then
            (if r.val = t0 + p then 1 else 0) - (if r.val = t0 + p + 1 then 2 else 0) +
              (if r.val = t0 + p + 2 then 1 else 0)
          else 0)
        else 0) *
        (if r.val < 2 * p then max ((s : ℝ) + 1 - (r.val : ℝ)) 0 else 0) =
        ((if r.val < 2 * p then
            (if r.val = t0 then (1 : ℝ) else 0) - (if r.val = t0 + 1 then 2 else 0) +
              (if r.val = t0 + 2 then 1 else 0)
          else 0) *
          (if r.val < 2 * p then max ((s : ℝ) + 1 - (r.val : ℝ)) 0 else 0)) +
        (if t0 + p ≤ 2 * p - 2 then
          (if r.val < 2 * p then
              (if r.val = t0 + p then (1 : ℝ) else 0) - (if r.val = t0 + p + 1 then 2 else 0) +
                (if r.val = t0 + p + 2 then 1 else 0)
            else 0) *
            (if r.val < 2 * p then max ((s : ℝ) + 1 - (r.val : ℝ)) 0 else 0)
        else 0) := by
      intro r
      by_cases hr : r.val < 2 * p
      · by_cases hp2 : t0 + p ≤ 2 * p - 2 <;> simp [hr, hp2, add_mul]
      · by_cases hp2 : t0 + p ≤ 2 * p - 2 <;> simp [hr, hp2]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [sum_hat_relu_eq_indicator hm s t0 hs_le ht0_le]
    congr 1
    by_cases hp2 : t0 + p ≤ 2 * p - 2
    · simp only [hp2, ↓reduceIte]
      exact sum_hat_relu_eq_indicator hm s (t0 + p) hs_le hp2
    · simp [hp2]
  rw [hsplit_sum]
  have hmod_iff : c = relabelTarget π (a, b) ↔ s = t0 ∨ (t0 + p ≤ 2 * p - 2 ∧ s = t0 + p) := by
    unfold relabelTarget
    have hc_iff : c = π (π.symm a + π.symm b) ↔ t0 = s % p := by
      constructor
      · intro h
        have h1 : π.symm c = π.symm a + π.symm b := by rw [h, π.symm_apply_apply]
        dsimp only [t0, s]
        rw [h1, ZMod.val_add]
      · intro h
        apply π.symm.injective
        rw [π.symm_apply_apply]
        apply ZMod.val_injective
        rw [ZMod.val_add]
        exact h
    rw [hc_iff]
    constructor
    · intro h
      by_cases hsp : s < p
      · left; rw [Nat.mod_eq_of_lt hsp] at h; exact h.symm
      · right
        have hsp2 : s - p < p := by omega
        have hmod : s % p = s - p := by
          have : s = (s - p) + p := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsp2]
        rw [hmod] at h
        omega
    · rintro (h | ⟨_, h⟩)
      · rw [h, Nat.mod_eq_of_lt ht0_lt]
      · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ht0_lt]
  unfold oneHot
  by_cases hc : c = relabelTarget π (a, b)
  · simp only [hc, ↓reduceIte]
    rcases hmod_iff.mp hc with h1 | ⟨hp2, h2⟩
    · by_cases hp2 : t0 + p ≤ 2 * p - 2 <;> simp [h1, hp2, NeZero.ne p]
    · simp [hp2, h2, NeZero.ne p]
  · simp only [hc, ↓reduceIte]
    have hnot := mt hmod_iff.mpr hc
    push Not at hnot
    by_cases hp2 : t0 + p ≤ 2 * p - 2
    · simp [hnot.1, hp2, hnot.2 hp2]
    · simp [hnot.1, hp2]

/-- **Exact Classification of Arbitrary-Depth ReLU MLP (`L ≥ 2`, `m ≥ 2 * p`).** -/
theorem deepReLUMLP_exact_relabelTarget {L m : ℕ} (hL : 2 ≤ L) (hm : 2 * p ≤ m)
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    deepReLULogits (constructDeepReLUMLP L m π) (a, b) (relabelTarget π (a, b)) = 1 ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      deepReLULogits (constructDeepReLUMLP L m π) (a, b) c = 0) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      deepReLULogits (constructDeepReLUMLP L m π) (a, b) c <
        deepReLULogits (constructDeepReLUMLP L m π) (a, b) (relabelTarget π (a, b))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deepReLUMLP_exact_logits hL hm]; simp [oneHot]
  · intro c hc; rw [deepReLUMLP_exact_logits hL hm]; simp [oneHot, hc]
  · intro c hc; rw [deepReLUMLP_exact_logits hL hm, deepReLUMLP_exact_logits hL hm]; simp [oneHot, hc]

/-- **Grammar `PiecewiseAffine` & Continuity Preservation:** every `DeepReLUMLP` is continuous and
piecewise affine (`Models.Grammar.Properties.IsPiecewiseAffine`), inherited directly from
`deepReluMlpHead`. -/
theorem deepReLUMLP_piecewiseAffine_and_continuous {L m : ℕ} (θ : DeepReLUMLP p L m) :
    Continuous θ.evalTensor ∧ IsPiecewiseAffine θ.evalTensor :=
  ⟨deepReluMlpHead_continuous (L - 1) m p θ.toPack,
    deepReluMlpHead_isPiecewiseAffine (L - 1) m p θ.toPack⟩

omit [NeZero p] in
/-- Exact parameter count of `deepReluMlpHead (L - 1) m p` computed directly by
`Models.Grammar.Arch.numParams`. -/
theorem deepReLUMLP_grammar_numParams (L m : ℕ) :
    Arch.numParams (repPs [[m, m], [m]] (L - 1) ++ [[p, m], [p]]) =
      (L - 1) * (m * m + m) + (p * m + p) := by
  rw [Arch.numParams_append, Arch.numParams_repPs]
  simp [Arch.numParams, ParamMap.numParams, Shape.size]

/-- Multi-resource `CostVector` of `DeepReLUMLP p L m`, matching exact `Arch.numParams`. -/
def deepReLUMLPCost (p L m : ℕ) : CostVector :=
  CostVector.dense
    ((L - 1) * (m * m + m) + (p * m + p) : ℕ)
    (2 * (L - 1) * (m * m + m) + 2 * (p * m + p) : ℕ)
    ((L - 1) * (m * m + m) + (p * m + p) + m : ℕ)
    (L : ℕ) 0

/-- Exact `O(p² + (L - 2) * m²)` parameter decomposition of `deepReLUMLPCost` for every `L ≥ 2`. -/
theorem deepReLUMLP_cost {L m : ℕ} (hL : 2 ≤ L) (hm : 2 * p ≤ m) (π : Equiv.Perm (ZMod p)) :
    (deepReLUMLPCost p L m).params =
      (((m * m + m + p * m + p) + (L - 2) * (m * m + m) : ℕ) : ℝ≥0∞) ∧
    (deepReLUMLPCost p L m).params =
      (Arch.numParams (repPs [[m, m], [m]] (L - 1) ++ [[p, m], [p]]) : ℝ≥0∞) ∧
    (deepReLUMLPCost p L m).latency = (L : ℝ≥0∞) ∧
    deepReLULogits (constructDeepReLUMLP L m π) (π 0, π 0) (π 0) = 1 := by
  have hsub : L - 1 = (L - 2) + 1 := by omega
  refine ⟨?_, ?_, rfl, ?_⟩
  · unfold deepReLUMLPCost CostVector.dense
    dsimp only
    congr 1
    rw [hsub]
    ring
  · rw [deepReLUMLP_grammar_numParams]
    rfl
  · rw [deepReLUMLP_exact_logits hL hm, relabelTarget_zero_left]
    simp [oneHot]

end DeepReLUMLPSection

/-! ## Section 2: Architecture Family B — Transformer / Attention -/

section TransformerSection

variable {p : ℕ} [NeZero p]

/-- Single bilinear attention head with model dimension `d`, query/key dimension `d_k`, and value
dimension `d_v`. -/
structure AttnHead (d d_k d_v : ℕ) where
  WQ : Fin d_k → Fin d → ℝ
  WK : Fin d_k → Fin d → ℝ
  WV : Fin d_v → Fin d → ℝ
  WO : Fin d → Fin d_v → ℝ

/-- Query projection `Q x`. -/
def headQuery {d d_k d_v : ℕ} (h : AttnHead d d_k d_v) (x : Fin d → ℝ) (r : Fin d_k) : ℝ :=
  ∑ t : Fin d, h.WQ r t * x t

/-- Key projection `K x`. -/
def headKey {d d_k d_v : ℕ} (h : AttnHead d d_k d_v) (x : Fin d → ℝ) (r : Fin d_k) : ℝ :=
  ∑ t : Fin d, h.WK r t * x t

/-- Value projection `V x`. -/
def headValue {d d_k d_v : ℕ} (h : AttnHead d d_k d_v) (x : Fin d → ℝ) (u : Fin d_v) : ℝ :=
  ∑ t : Fin d, h.WV u t * x t

/-- Dot-product attention score `⟨Q X_i, K X_j⟩` between query position `i` and key position `j`. -/
def headAttnScore {d d_k d_v : ℕ} (h : AttnHead d d_k d_v)
    (X : Fin 2 → Fin d → ℝ) (i j : Fin 2) : ℝ :=
  ∑ r : Fin d_k, headQuery h (X i) r * headKey h (X j) r

/-- Output vector of attention head `h` at position `i` over the 2-token sequence `X`. -/
def headOut {d d_k d_v : ℕ} (h : AttnHead d d_k d_v)
    (X : Fin 2 → Fin d → ℝ) (i : Fin 2) (t : Fin d) : ℝ :=
  ∑ u : Fin d_v, h.WO t u * (∑ j : Fin 2, headAttnScore h X i j * headValue h (X j) u)

/-- Multi-head self-attention output summing all `H` heads at position `i`. -/
def mhaOut {d H d_k d_v : ℕ} (heads : Fin H → AttnHead d d_k d_v)
    (X : Fin 2 → Fin d → ℝ) (i : Fin 2) (t : Fin d) : ℝ :=
  ∑ h : Fin H, headOut (heads h) X i t

/-- 1-layer multi-head bilinear self-attention Transformer over 2-token sequences `(a, b)`. -/
structure OneLayerAttention (p d H d_k d_v : ℕ) [NeZero p] where
  E : ZMod p → Fin d → ℝ
  P : Fin 2 → Fin d → ℝ
  heads : Fin H → AttnHead d d_k d_v
  U : ZMod p → Fin d → ℝ

/-- Embedded 2-token input sequence `X 0 = E a + P 0`, `X 1 = E b + P 1`. -/
def attnEmbedSeq {d H d_k d_v : ℕ} (θ : OneLayerAttention p d H d_k d_v)
    (x : ZMod p × ZMod p) (pos : Fin 2) (t : Fin d) : ℝ :=
  (if pos = 0 then θ.E x.1 t else θ.E x.2 t) + θ.P pos t

/-- Hidden attention output at query position `0`. -/
def attnHidden {d H d_k d_v : ℕ} (θ : OneLayerAttention p d H d_k d_v)
    (x : ZMod p × ZMod p) (t : Fin d) : ℝ :=
  mhaOut θ.heads (attnEmbedSeq θ x) 0 t

/-- Output logits of `OneLayerAttention`. -/
def attnLogits {d H d_k d_v : ℕ} (θ : OneLayerAttention p d H d_k d_v)
    (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ t : Fin d, θ.U c t * attnHidden θ x t

/-- White-box `Objects.Architecture.RepFactorization` factoring `OneLayerAttention` through its
attention hidden state. -/
def attnRepFactorization (p d H d_k d_v : ℕ) [NeZero p] :
    RepFactorization (OneLayerAttention p d H d_k d_v) (ZMod p × ZMod p) (Fin d → ℝ) (ZMod p → ℝ)
      attnLogits where
  featureMap θ x := attnHidden θ x
  head θ h c := ∑ t : Fin d, θ.U c t * h t
  factor_eq _ _ := rfl

theorem attnLogits_hasLinearReadoutFactorization (p d H d_k d_v : ℕ) [NeZero p] :
    HasLinearReadoutFactorization d (attnLogits (p := p) (d := d) (H := H) (d_k := d_k) (d_v := d_v)) :=
  ⟨attnRepFactorization p d H d_k d_v, fun θ => ⟨θ.U, fun _ _ => rfl⟩⟩

/-- Pair-index equivalence `Fin p × Fin 2 ≃ Fin (2 * p)` for cosine/sine Fourier dimensions. -/
def pairIdxEquiv (p : ℕ) : Fin p × Fin 2 ≃ Fin (2 * p) where
  toFun q := ⟨2 * q.1.val + q.2.val, by omega⟩
  invFun j := (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
  left_inv q := by
    rcases q with ⟨⟨k, hk⟩, ⟨r, hr⟩⟩
    ext <;> dsimp only <;> omega
  right_inv j := by
    rcases j with ⟨j, hj⟩
    ext
    dsimp only
    omega

/-- Fourier token embedding on `Fin d` (`2 * p ≤ d`): coord `0` holds `cos 0 = 1`, coord `1` holds
`0` (reserving slot `1` for the positional flag), and for `1 ≤ k < p`, slots `(2k, 2k+1)` hold
`(cos(fourierAngle π k a), sin(fourierAngle π k a))`. -/
def fourierTokEmbed {d : ℕ} (π : Equiv.Perm (ZMod p))
    (a : ZMod p) (t : Fin d) : ℝ :=
  if ht : t.val < 2 * p then
    let k : Fin p := ⟨t.val / 2, by omega⟩
    if t.val % 2 = 0 then Real.cos (fourierAngle π k a)
    else Real.sin (fourierAngle π k a)
  else 0

/-- Positional indicator embedding: `P 0 = 0`, `P 1 = e_1` (slot `1` is unused by `sin(0) = 0`). -/
def fourierPosEmbed {d : ℕ} (pos : Fin 2) (t : Fin d) : ℝ :=
  if pos = 1 ∧ t.val = 1 then 1 else 0

/-- Single Fourier cross-attention head for frequency `k : Fin p` and parity `r : Fin 2` (`0` = cos,
`1` = sin) inside ambient width `d ≥ 2 * p`. -/
def fourierCrossHead (d : ℕ) (k : Fin p) (r : Fin 2) (includeZero : Bool) :
    AttnHead d 2 1 where
  WQ q t :=
    if k.val = 0 then
      if r.val = 0 ∧ q.val = 0 ∧ t.val = 0 then 1 else 0
    else if r.val = 0 then
      if (q.val = 0 ∧ t.val = 2 * k.val) ∨ (q.val = 1 ∧ t.val = 2 * k.val + 1) then 1 else 0
    else
      if (q.val = 0 ∧ t.val = 2 * k.val + 1) ∨ (q.val = 1 ∧ t.val = 2 * k.val) then 1 else 0
  WK q t :=
    if k.val = 0 then
      if r.val = 0 ∧ q.val = 0 ∧ t.val = 0 then 1 else 0
    else if r.val = 0 then
      if q.val = 0 ∧ t.val = 2 * k.val then 1
      else if q.val = 1 ∧ t.val = 2 * k.val + 1 then -1
      else 0
    else
      if (q.val = 0 ∧ t.val = 2 * k.val) ∨ (q.val = 1 ∧ t.val = 2 * k.val + 1) then 1 else 0
  WV _ t := if t.val = 1 then 1 else 0
  WO t _ :=
    if k.val = 0 ∧ !includeZero then 0
    else if t.val = 2 * k.val + r.val then 1 else 0

/-- Explicit width-`2 * p`, `2 * p`-head 1-layer Fourier Attention model computing
`relabelTarget π` exactly. -/
def fourierOneLayerAttn (π : Equiv.Perm (ZMod p)) :
    OneLayerAttention p (2 * p) (2 * p) 2 1 where
  E := fourierTokEmbed π
  P := fourierPosEmbed
  heads h :=
    let qr := (pairIdxEquiv p).symm h
    fourierCrossHead (2 * p) qr.1 qr.2 true
  U c t :=
    let qr := (pairIdxEquiv p).symm t
    if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
    else Real.sin (fourierAngle π qr.1 c)

private theorem fourierEmbed_coord {d : ℕ} (π : Equiv.Perm (ZMod p))
    (a b : ZMod p) (pos : Fin 2) (t : Fin d) :
    (if pos = 0 then fourierTokEmbed π a t else fourierTokEmbed π b t) +
      fourierPosEmbed pos t =
    if ht : t.val < 2 * p then
      let k : Fin p := ⟨t.val / 2, by omega⟩
      let tok : ZMod p := if pos = 0 then a else b
      (if t.val % 2 = 0 then Real.cos (fourierAngle π k tok)
       else Real.sin (fourierAngle π k tok)) +
      (if pos = 1 ∧ t.val = 1 then 1 else 0)
    else 0 := by
  unfold fourierTokEmbed fourierPosEmbed
  by_cases ht : t.val < 2 * p
  · simp only [ht, ↓reduceDIte]
    fin_cases pos <;> simp
  · have hne1 : t.val ≠ 1 := by
      have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
      omega
    fin_cases pos <;> simp [ht, hne1]

private theorem fourierCrossHead_value {d : ℕ} (hd : 2 * p ≤ d) (π : Equiv.Perm (ZMod p))
    (a b : ZMod p) (k : Fin p) (r : Fin 2) (inc : Bool) (pos : Fin 2) :
    headValue (fourierCrossHead d k r inc)
      (fun t => (if pos = 0 then fourierTokEmbed π a t else fourierTokEmbed π b t) +
        fourierPosEmbed pos t) 0 =
      if pos = 1 then 1 else 0 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h1lt : 1 < d := by omega
  unfold headValue fourierCrossHead
  dsimp only
  have hpt : ∀ t : Fin d,
      (if t.val = 1 then (1 : ℝ) else 0) *
        ((if pos = 0 then fourierTokEmbed π a t else fourierTokEmbed π b t) +
          fourierPosEmbed pos t) =
      if t = ⟨1, h1lt⟩ then
        ((if pos = 0 then fourierTokEmbed π a ⟨1, h1lt⟩ else fourierTokEmbed π b ⟨1, h1lt⟩) +
          fourierPosEmbed pos ⟨1, h1lt⟩)
      else 0 := by
    intro t
    by_cases ht : t = ⟨1, h1lt⟩
    · subst ht; simp
    · have hne : t.val ≠ 1 := fun h => ht (Fin.ext h)
      simp [ht, hne]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [fourierEmbed_coord π a b pos ⟨1, h1lt⟩]
  have h12p : 1 < 2 * p := by omega
  simp only [h12p, ↓reduceDIte]
  have hmod : (1 : ℕ) % 2 = 1 := by decide
  fin_cases pos <;> simp [hmod, fourierAngle_zero_fin]

private theorem fourierCrossHead_score_01 {d : ℕ} (hd : 2 * p ≤ d) (π : Equiv.Perm (ZMod p))
    (a b : ZMod p) (k : Fin p) (r : Fin 2) (inc : Bool) :
    headAttnScore (fourierCrossHead d k r inc)
      (fun pos t => (if pos = 0 then fourierTokEmbed π a t else fourierTokEmbed π b t) +
        fourierPosEmbed pos t) 0 1 =
      if r.val = 0 then Real.cos (fourierAngle π k a + fourierAngle π k b)
      else Real.sin (fourierAngle π k a + fourierAngle π k b) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let X : Fin 2 → Fin d → ℝ :=
    fun pos t => (if pos = 0 then fourierTokEmbed π a t else fourierTokEmbed π b t) +
      fourierPosEmbed pos t
  have hX0 : ∀ (idx : Fin d), idx.val = 0 → X 0 idx = 1 ∧ X 1 idx = 1 := by
    intro idx h0
    dsimp only [X]
    rw [fourierEmbed_coord π a b 0 idx, fourierEmbed_coord π a b 1 idx]
    have hne0 : p ≠ 0 := NeZero.ne p
    simp [h0, hne0, fourierAngle_zero_fin]
  have hpick : ∀ (v : Fin d → ℝ) (idx : Fin d),
      (∑ t : Fin d, (if t.val = idx.val then (1 : ℝ) else 0) * v t) = v idx := by
    intro v idx
    have hpt : ∀ t : Fin d, (if t.val = idx.val then (1 : ℝ) else 0) * v t =
        if t = idx then v idx else 0 := by
      intro t
      by_cases ht : t = idx
      · subst ht; simp
      · have hne : t.val ≠ idx.val := fun h => ht (Fin.ext h)
        simp [ht, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpickNeg : ∀ (v : Fin d → ℝ) (idx : Fin d),
      (∑ t : Fin d, (if t.val = idx.val then (-1 : ℝ) else 0) * v t) = -v idx := by
    intro v idx
    have hpt : ∀ t : Fin d, (if t.val = idx.val then (-1 : ℝ) else 0) * v t =
        if t = idx then -v idx else 0 := by
      intro t
      by_cases ht : t = idx
      · subst ht; simp
      · have hne : t.val ≠ idx.val := fun h => ht (Fin.ext h)
        simp [ht, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change headAttnScore (fourierCrossHead d k r inc) X 0 1 = _
  unfold headAttnScore
  rw [Fin.sum_univ_two]
  by_cases hk0 : k.val = 0
  · have hk_eq : k = ⟨0, hp_pos⟩ := Fin.ext hk0
    rw [hk_eq]
    simp only [fourierAngle_freq_zero, add_zero, Real.cos_zero, Real.sin_zero]
    fin_cases r
    · change headQuery (fourierCrossHead d ⟨0, hp_pos⟩ 0 inc) (X 0) 0 *
          headKey (fourierCrossHead d ⟨0, hp_pos⟩ 0 inc) (X 1) 0 +
        headQuery (fourierCrossHead d ⟨0, hp_pos⟩ 0 inc) (X 0) 1 *
          headKey (fourierCrossHead d ⟨0, hp_pos⟩ 0 inc) (X 1) 1 = 1
      have h0lt : 0 < d := by omega
      have hq0 : headQuery (fourierCrossHead d ⟨0, hp_pos⟩ 0 inc) (X 0) 0 = 1 := by
        unfold headQuery fourierCrossHead
        dsimp only
        have h1 := hpick (X 0) ⟨0, h0lt⟩
        have h2 := (hX0 ⟨0, h0lt⟩ rfl).1
        simpa using h1.trans h2
      have hk0' : headKey (fourierCrossHead d ⟨0, hp_pos⟩ 0 inc) (X 1) 0 = 1 := by
        unfold headKey fourierCrossHead
        dsimp only
        have h1 := hpick (X 1) ⟨0, h0lt⟩
        have h2 := (hX0 ⟨0, h0lt⟩ rfl).2
        simpa using h1.trans h2
      have hq1 : headQuery (fourierCrossHead d ⟨0, hp_pos⟩ 0 inc) (X 0) 1 = 0 := by
        simp [headQuery, fourierCrossHead]
      rw [hq0, hk0', hq1]; ring
    · change headQuery (fourierCrossHead d ⟨0, hp_pos⟩ 1 inc) (X 0) 0 *
          headKey (fourierCrossHead d ⟨0, hp_pos⟩ 1 inc) (X 1) 0 +
        headQuery (fourierCrossHead d ⟨0, hp_pos⟩ 1 inc) (X 0) 1 *
          headKey (fourierCrossHead d ⟨0, hp_pos⟩ 1 inc) (X 1) 1 = 0
      have hq0 : headQuery (fourierCrossHead d ⟨0, hp_pos⟩ 1 inc) (X 0) 0 = 0 := by
        simp [headQuery, fourierCrossHead]
      have hq1 : headQuery (fourierCrossHead d ⟨0, hp_pos⟩ 1 inc) (X 0) 1 = 0 := by
        simp [headQuery, fourierCrossHead]
      rw [hq0, hq1]; ring
  · have h2k_lt : 2 * k.val < d := by omega
    have h2k1_lt : 2 * k.val + 1 < d := by omega
    let i0 : Fin d := ⟨2 * k.val, h2k_lt⟩
    let i1 : Fin d := ⟨2 * k.val + 1, h2k1_lt⟩
    have hXi0 : X 0 i0 = Real.cos (fourierAngle π k a) ∧ X 1 i0 = Real.cos (fourierAngle π k b) := by
      dsimp only [X]
      rw [fourierEmbed_coord π a b 0 i0, fourierEmbed_coord π a b 1 i0]
      have hlt : i0.val < 2 * p := by dsimp [i0]; omega
      have hdiv : (⟨i0.val / 2, by omega⟩ : Fin p) = k := Fin.ext (by dsimp [i0]; omega)
      have hmod : i0.val % 2 = 0 := by dsimp [i0]; omega
      have hne1 : i0.val ≠ 1 := by dsimp [i0]; omega
      simp [hlt, hdiv, hmod, hne1]
    have hXi1 : X 0 i1 = Real.sin (fourierAngle π k a) ∧ X 1 i1 = Real.sin (fourierAngle π k b) := by
      dsimp only [X]
      rw [fourierEmbed_coord π a b 0 i1, fourierEmbed_coord π a b 1 i1]
      have hlt : i1.val < 2 * p := by dsimp [i1]; omega
      have hdiv : (⟨i1.val / 2, by omega⟩ : Fin p) = k := Fin.ext (by dsimp [i1]; omega)
      have hmod : i1.val % 2 = 1 := by dsimp [i1]; omega
      have hne1 : i1.val ≠ 1 := by dsimp [i1]; omega
      simp [hlt, hdiv, hmod, hne1]
    fin_cases r
    · change headQuery (fourierCrossHead d k 0 inc) (X 0) 0 *
          headKey (fourierCrossHead d k 0 inc) (X 1) 0 +
        headQuery (fourierCrossHead d k 0 inc) (X 0) 1 *
          headKey (fourierCrossHead d k 0 inc) (X 1) 1 =
        Real.cos (fourierAngle π k a + fourierAngle π k b)
      have hq0 : headQuery (fourierCrossHead d k 0 inc) (X 0) 0 = X 0 i0 := by
        simpa [headQuery, fourierCrossHead, hk0, i0] using hpick (X 0) i0
      have hq1 : headQuery (fourierCrossHead d k 0 inc) (X 0) 1 = X 0 i1 := by
        simpa [headQuery, fourierCrossHead, hk0, i1] using hpick (X 0) i1
      have hk0' : headKey (fourierCrossHead d k 0 inc) (X 1) 0 = X 1 i0 := by
        simpa [headKey, fourierCrossHead, hk0, i0] using hpick (X 1) i0
      have hk1' : headKey (fourierCrossHead d k 0 inc) (X 1) 1 = -X 1 i1 := by
        simpa [headKey, fourierCrossHead, hk0, i1] using hpickNeg (X 1) i1
      rw [hq0, hq1, hk0', hk1', hXi0.1, hXi0.2, hXi1.1, hXi1.2, Real.cos_add]
      ring
    · change headQuery (fourierCrossHead d k 1 inc) (X 0) 0 *
          headKey (fourierCrossHead d k 1 inc) (X 1) 0 +
        headQuery (fourierCrossHead d k 1 inc) (X 0) 1 *
          headKey (fourierCrossHead d k 1 inc) (X 1) 1 =
        Real.sin (fourierAngle π k a + fourierAngle π k b)
      have hq0 : headQuery (fourierCrossHead d k 1 inc) (X 0) 0 = X 0 i1 := by
        simpa [headQuery, fourierCrossHead, hk0, i1] using hpick (X 0) i1
      have hq1 : headQuery (fourierCrossHead d k 1 inc) (X 0) 1 = X 0 i0 := by
        simpa [headQuery, fourierCrossHead, hk0, i0] using hpick (X 0) i0
      have hk0' : headKey (fourierCrossHead d k 1 inc) (X 1) 0 = X 1 i0 := by
        simpa [headKey, fourierCrossHead, hk0, i0] using hpick (X 1) i0
      have hk1' : headKey (fourierCrossHead d k 1 inc) (X 1) 1 = X 1 i1 := by
        simpa [headKey, fourierCrossHead, hk0, i1] using hpick (X 1) i1
      rw [hq0, hq1, hk0', hk1', hXi0.1, hXi0.2, hXi1.1, hXi1.2, Real.sin_add]

private theorem fourierCrossHead_out {d : ℕ} (hd : 2 * p ≤ d) (π : Equiv.Perm (ZMod p))
    (a b : ZMod p) (k : Fin p) (r : Fin 2) (inc : Bool) (t : Fin d) :
    headOut (fourierCrossHead d k r inc)
      (fun pos s => (if pos = 0 then fourierTokEmbed π a s else fourierTokEmbed π b s) +
        fourierPosEmbed pos s) 0 t =
      if k.val = 0 ∧ !inc then 0
      else if t.val = 2 * k.val + r.val then
        (if r.val = 0 then Real.cos (fourierAngle π k a + fourierAngle π k b)
         else Real.sin (fourierAngle π k a + fourierAngle π k b))
      else 0 := by
  unfold headOut
  rw [Fin.sum_univ_one, Fin.sum_univ_two, fourierCrossHead_value hd π a b k r inc 0,
    fourierCrossHead_value hd π a b k r inc 1]
  simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_add, mul_one]
  rw [fourierCrossHead_score_01 hd π a b k r inc]
  unfold fourierCrossHead
  dsimp only
  by_cases h0 : k.val = 0 ∧ !inc
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases ht : t.val = 2 * k.val + r.val <;> simp [ht]

/-- **Internal Attention-Fourier Representation Theorem:** for `fourierOneLayerAttn π`, every
attention head `(k, 0)` has cross-token attention score identically equal to
`cos(fourierAngle π k a + fourierAngle π k b)`, every head `(k, 1)` has score equal to
`sin(fourierAngle π k a + fourierAngle π k b)`, the hidden attention state recovers those exact
Fourier characters, and distinct frequency pairs are orthogonal over `ZMod p × ZMod p`. -/
theorem transformer_internal_fourier_rep (π : Equiv.Perm (ZMod p)) :
    (∀ a b : ZMod p, ∀ k : Fin p,
      headAttnScore ((fourierOneLayerAttn π).heads (pairIdxEquiv p (k, 0)))
        (attnEmbedSeq (fourierOneLayerAttn π) (a, b)) 0 1 =
        Real.cos (fourierAngle π k a + fourierAngle π k b)) ∧
    (∀ a b : ZMod p, ∀ k : Fin p,
      headAttnScore ((fourierOneLayerAttn π).heads (pairIdxEquiv p (k, 1)))
        (attnEmbedSeq (fourierOneLayerAttn π) (a, b)) 0 1 =
        Real.sin (fourierAngle π k a + fourierAngle π k b)) ∧
    (∀ a b : ZMod p, ∀ k : Fin p,
      attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k, 0)) =
        Real.cos (fourierAngle π k a + fourierAngle π k b) ∧
      attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k, 1)) =
        Real.sin (fourierAngle π k a + fourierAngle π k b)) ∧
    (∀ k₁ k₂ : Fin p,
      ∑ a : ZMod p, ∑ b : ZMod p,
        (attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k₁, 0)) *
            attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k₂, 0)) +
          attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k₁, 1)) *
            attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k₂, 1))) =
        if k₁ = k₂ then (p : ℝ) ^ 2 else 0) := by
  have hemb : ∀ a b : ZMod p,
      attnEmbedSeq (fourierOneLayerAttn π) (a, b) =
        fun pos t => (if pos = 0 then fourierTokEmbed π a t else fourierTokEmbed π b t) +
          fourierPosEmbed pos t :=
    fun _ _ => rfl
  have hscore0 : ∀ a b : ZMod p, ∀ k : Fin p,
      headAttnScore ((fourierOneLayerAttn π).heads (pairIdxEquiv p (k, 0)))
        (attnEmbedSeq (fourierOneLayerAttn π) (a, b)) 0 1 =
        Real.cos (fourierAngle π k a + fourierAngle π k b) := by
    intro a b k
    rw [hemb]
    have hhead : (fourierOneLayerAttn π).heads (pairIdxEquiv p (k, 0)) =
        fourierCrossHead (2 * p) k 0 true := by
      simp [fourierOneLayerAttn]
    rw [hhead, fourierCrossHead_score_01 (le_refl (2 * p)) π a b k 0 true]
    simp
  have hscore1 : ∀ a b : ZMod p, ∀ k : Fin p,
      headAttnScore ((fourierOneLayerAttn π).heads (pairIdxEquiv p (k, 1)))
        (attnEmbedSeq (fourierOneLayerAttn π) (a, b)) 0 1 =
        Real.sin (fourierAngle π k a + fourierAngle π k b) := by
    intro a b k
    rw [hemb]
    have hhead : (fourierOneLayerAttn π).heads (pairIdxEquiv p (k, 1)) =
        fourierCrossHead (2 * p) k 1 true := by
      simp [fourierOneLayerAttn]
    rw [hhead, fourierCrossHead_score_01 (le_refl (2 * p)) π a b k 1 true]
    simp
  have hhid : ∀ a b : ZMod p, ∀ k : Fin p,
      attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k, 0)) =
        Real.cos (fourierAngle π k a + fourierAngle π k b) ∧
      attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k, 1)) =
        Real.sin (fourierAngle π k a + fourierAngle π k b) := by
    intro a b k
    constructor
    · unfold attnHidden mhaOut
      rw [← Equiv.sum_comp (pairIdxEquiv p)]
      have hpt : ∀ qr : Fin p × Fin 2,
          headOut ((fourierOneLayerAttn π).heads (pairIdxEquiv p qr))
            (attnEmbedSeq (fourierOneLayerAttn π) (a, b)) 0 (pairIdxEquiv p (k, 0)) =
          if qr = (k, 0) then Real.cos (fourierAngle π k a + fourierAngle π k b) else 0 := by
        intro qr
        rw [hemb]
        have hhead : (fourierOneLayerAttn π).heads (pairIdxEquiv p qr) =
            fourierCrossHead (2 * p) qr.1 qr.2 true := by
          simp [fourierOneLayerAttn]
        rw [hhead, fourierCrossHead_out (le_refl (2 * p)) π a b qr.1 qr.2 true
          (pairIdxEquiv p (k, 0))]
        simp only [Bool.not_true, pairIdxEquiv, Equiv.coe_fn_mk, Fin.val_zero, add_zero]
        by_cases hEq : qr = (k, 0)
        · subst hEq; simp
        · have hne : 2 * k.val ≠ 2 * qr.1.val + qr.2.val := by
            intro hv
            apply hEq
            ext
            · dsimp only; omega
            · dsimp only; omega
          simp [hEq, hne]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · unfold attnHidden mhaOut
      rw [← Equiv.sum_comp (pairIdxEquiv p)]
      have hpt : ∀ qr : Fin p × Fin 2,
          headOut ((fourierOneLayerAttn π).heads (pairIdxEquiv p qr))
            (attnEmbedSeq (fourierOneLayerAttn π) (a, b)) 0 (pairIdxEquiv p (k, 1)) =
          if qr = (k, 1) then Real.sin (fourierAngle π k a + fourierAngle π k b) else 0 := by
        intro qr
        rw [hemb]
        have hhead : (fourierOneLayerAttn π).heads (pairIdxEquiv p qr) =
            fourierCrossHead (2 * p) qr.1 qr.2 true := by
          simp [fourierOneLayerAttn]
        rw [hhead, fourierCrossHead_out (le_refl (2 * p)) π a b qr.1 qr.2 true
          (pairIdxEquiv p (k, 1))]
        simp only [Bool.not_true, pairIdxEquiv, Equiv.coe_fn_mk, Fin.val_one]
        by_cases hEq : qr = (k, 1)
        · subst hEq; simp
        · have hne : 2 * k.val + 1 ≠ 2 * qr.1.val + qr.2.val := by
            intro hv
            apply hEq
            ext
            · dsimp only; omega
            · dsimp only; omega
          simp [hEq, hne]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨hscore0, hscore1, hhid, ?_⟩
  intro k₁ k₂
  have hrew : ∀ a b : ZMod p,
      attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k₁, 0)) *
          attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k₂, 0)) +
        attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k₁, 1)) *
          attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k₂, 1)) =
      Real.cos (fourierAngle π k₁ a + fourierAngle π k₁ b) *
          Real.cos (fourierAngle π k₂ a + fourierAngle π k₂ b) +
        Real.sin (fourierAngle π k₁ a + fourierAngle π k₁ b) *
          Real.sin (fourierAngle π k₂ a + fourierAngle π k₂ b) := by
    intro a b
    rw [(hhid a b k₁).1, (hhid a b k₂).1, (hhid a b k₁).2, (hhid a b k₂).2]
  simp_rw [hrew]
  exact sum_fourier_pair_orthogonality π k₁ k₂

/-- **Exact Expressivity of 1-Layer Attention (`d = 2 * p`, `H = 2 * p`):** computes exact
indicator logits `if c = relabelTarget π (a, b) then p else 0`. -/
theorem transformer_exact_logits (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    attnLogits (fourierOneLayerAttn π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  have hrep := (transformer_internal_fourier_rep π).2.2.1
  unfold attnLogits
  rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  have hpair : ∀ k : Fin p,
      (∑ r : Fin 2, (fourierOneLayerAttn π).U c (pairIdxEquiv p (k, r)) *
        attnHidden (fourierOneLayerAttn π) (a, b) (pairIdxEquiv p (k, r))) =
        Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
    intro k
    rw [Fin.sum_univ_two, (hrep a b k).1, (hrep a b k).2]
    simp only [fourierOneLayerAttn, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    rw [Real.cos_sub]
    ring
  simp_rw [hpair]
  exact sum_cos_fourierAngle_sub π a b c

/-- **Exact Classification of 1-Layer Attention.** -/
theorem transformer_exact_relabelTarget (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    attnLogits (fourierOneLayerAttn π) (a, b) (relabelTarget π (a, b)) = (p : ℝ) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      attnLogits (fourierOneLayerAttn π) (a, b) c = 0) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      attnLogits (fourierOneLayerAttn π) (a, b) c <
        attnLogits (fourierOneLayerAttn π) (a, b) (relabelTarget π (a, b))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  refine ⟨?_, ?_, ?_⟩
  · rw [transformer_exact_logits]; simp
  · intro c hc; rw [transformer_exact_logits]; simp [hc]
  · intro c hc; rw [transformer_exact_logits, transformer_exact_logits]; simp [hc, hp_pos]

/-! ### Depth-`L` Residual Transformer (`X^{(l+1)} = X^{(l)} + Attn^{(l)}(X^{(l)})`) -/

/-- Residual multi-head self-attention block `X ↦ X + MHA(X)`. -/
def residualAttnBlock {d H d_k d_v : ℕ} (heads : Fin H → AttnHead d d_k d_v)
    (X : Fin 2 → Fin d → ℝ) : Fin 2 → Fin d → ℝ :=
  fun pos t => X pos t + mhaOut heads X pos t

/-- Depth-`L` residual multi-head self-attention Transformer over 2-token sequences. -/
structure DepthLTransformer (p L d H d_k d_v : ℕ) [NeZero p] where
  E : ZMod p → Fin d → ℝ
  P : Fin 2 → Fin d → ℝ
  layers : Fin L → Fin H → AttnHead d d_k d_v
  U : ZMod p → Fin d → ℝ

/-- Initial embedded residual stream `X^{(0)}`. -/
def transformerInitStream {L d H d_k d_v : ℕ} (θ : DepthLTransformer p L d H d_k d_v)
    (x : ZMod p × ZMod p) : Fin 2 → Fin d → ℝ :=
  fun pos t => (if pos = 0 then θ.E x.1 t else θ.E x.2 t) + θ.P pos t

/-- Residual stream after sequentially applying all `L` residual attention layers. -/
def transformerFinalStream {L d H d_k d_v : ℕ} (θ : DepthLTransformer p L d H d_k d_v)
    (x : ZMod p × ZMod p) : Fin 2 → Fin d → ℝ :=
  (List.ofFn θ.layers).foldl (fun X heads => residualAttnBlock heads X) (transformerInitStream θ x)

/-- Output logits of `DepthLTransformer` read out at position `0`. -/
def depthLTransformerLogits {L d H d_k d_v : ℕ} (θ : DepthLTransformer p L d H d_k d_v)
    (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ t : Fin d, θ.U c t * transformerFinalStream θ x 0 t

/-- Zero attention head (`WO = 0`), acting as an exact residual identity skip connection. -/
def zeroAttnHead (d d_k d_v : ℕ) : AttnHead d d_k d_v where
  WQ _ _ := 0
  WK _ _ := 0
  WV _ _ := 0
  WO _ _ := 0

private theorem residualAttnBlock_zero {d H d_k d_v : ℕ} (X : Fin 2 → Fin d → ℝ) :
    residualAttnBlock (fun _ : Fin H => zeroAttnHead d d_k d_v) X = X := by
  funext pos t
  simp [residualAttnBlock, mhaOut, headOut, zeroAttnHead]

/-- Self-cancellation head for coordinate `r` (`2 ≤ r < 2 * p`): attends strictly to position `0`
(`Q = e_0`, `K = e_0 - e_1` → score `(0, 0) = 1`, score `(0, 1) = 0`) and subtracts `X 0 r` so the
residual connection `X 0 + Attn(X) 0` cleanly replaces `E a` by the Fourier sum state. -/
def residualCancelHead (d : ℕ) (r : Fin (2 * p)) : AttnHead d 2 1 where
  WQ q t := if 2 ≤ r.val ∧ q.val = 0 ∧ t.val = 0 then 1 else 0
  WK q t :=
    if 2 ≤ r.val ∧ q.val = 0 then
      if t.val = 0 then 1 else if t.val = 1 then -1 else 0
    else 0
  WV _ t := if 2 ≤ r.val ∧ t.val = r.val then -1 else 0
  WO t _ := if 2 ≤ r.val ∧ t.val = r.val then 1 else 0

private theorem residualCancelHead_out {d : ℕ} (hd : 2 * p ≤ d) (π : Equiv.Perm (ZMod p))
    (a b : ZMod p) (r : Fin (2 * p)) (t : Fin d) :
    headOut (residualCancelHead d r)
      (fun pos s => (if pos = 0 then fourierTokEmbed π a s else fourierTokEmbed π b s) +
        fourierPosEmbed pos s) 0 t =
      if 2 ≤ r.val ∧ t.val = r.val then
        -(fourierTokEmbed π a t)
      else 0 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h0lt : 0 < d := by omega
  have h1lt : 1 < d := by omega
  let X : Fin 2 → Fin d → ℝ :=
    fun pos s => (if pos = 0 then fourierTokEmbed π a s else fourierTokEmbed π b s) +
      fourierPosEmbed pos s
  by_cases hr2 : 2 ≤ r.val
  · have hX0_0 : X 0 ⟨0, h0lt⟩ = 1 := by
      dsimp only [X]
      rw [fourierEmbed_coord π a b 0 ⟨0, h0lt⟩]
      have h02p : 0 < 2 * p := by omega
      simp [h02p, fourierAngle_zero_fin]
    have hX0_1 : X 0 ⟨1, h1lt⟩ = 0 := by
      dsimp only [X]
      rw [fourierEmbed_coord π a b 0 ⟨1, h1lt⟩]
      have h12p : 1 < 2 * p := by omega
      have hdiv : (⟨(1 : ℕ) / 2, by omega⟩ : Fin p) = 0 := Fin.ext rfl
      simp [h12p, hdiv, fourierAngle_zero_fin]
    have hX1_0 : X 1 ⟨0, h0lt⟩ = 1 := by
      dsimp only [X]
      rw [fourierEmbed_coord π a b 1 ⟨0, h0lt⟩]
      have h02p : 0 < 2 * p := by omega
      simp [h02p, fourierAngle_zero_fin]
    have hX1_1 : X 1 ⟨1, h1lt⟩ = 1 := by
      dsimp only [X]
      rw [fourierEmbed_coord π a b 1 ⟨1, h1lt⟩]
      have h12p : 1 < 2 * p := by omega
      have hdiv : (⟨(1 : ℕ) / 2, by omega⟩ : Fin p) = 0 := Fin.ext rfl
      simp [h12p, hdiv, fourierAngle_zero_fin]
    have hq0 : headQuery (residualCancelHead d r) (X 0) 0 = 1 := by
      unfold headQuery residualCancelHead
      dsimp only
      have hpt : ∀ s : Fin d,
          (if 2 ≤ r.val ∧ (0 : Fin 2).val = 0 ∧ s.val = 0 then (1 : ℝ) else 0) * X 0 s =
          if s = ⟨0, h0lt⟩ then X 0 ⟨0, h0lt⟩ else 0 := by
        intro s
        by_cases hs : s = ⟨0, h0lt⟩
        · subst hs; simp [hr2]
        · have hne : s.val ≠ 0 := fun h => hs (Fin.ext h); simp [hr2, hs, hne]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hX0_0]
    have hq1 : headQuery (residualCancelHead d r) (X 0) 1 = 0 := by
      simp [headQuery, residualCancelHead]
    have hk0 : ∀ pos : Fin 2, headKey (residualCancelHead d r) (X pos) 0 =
        X pos ⟨0, h0lt⟩ - X pos ⟨1, h1lt⟩ := by
      intro pos
      unfold headKey residualCancelHead
      dsimp only
      have h01 : (⟨0, h0lt⟩ : Fin d) ≠ ⟨1, h1lt⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hpt : ∀ s : Fin d,
          (if 2 ≤ r.val ∧ (0 : Fin 2).val = 0 then
            if s.val = 0 then (1 : ℝ) else if s.val = 1 then -1 else 0
          else 0) * X pos s =
          (if s = ⟨0, h0lt⟩ then X pos ⟨0, h0lt⟩ else 0) -
          (if s = ⟨1, h1lt⟩ then X pos ⟨1, h1lt⟩ else 0) := by
        intro s
        by_cases hs0 : s = ⟨0, h0lt⟩
        · subst hs0; simp [hr2, h01]
        · by_cases hs1 : s = ⟨1, h1lt⟩
          · subst hs1; simp [hr2, hs0]
          · have hne0 : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
            have hne1 : s.val ≠ 1 := fun h => hs1 (Fin.ext h)
            simp [hr2, hs0, hs1, hne0, hne1]
      simp_rw [hpt]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsc0 : headAttnScore (residualCancelHead d r) X 0 0 = 1 := by
      unfold headAttnScore
      rw [Fin.sum_univ_two, hq0, hq1, hk0 0, hX0_0, hX0_1]
      ring
    have hsc1 : headAttnScore (residualCancelHead d r) X 0 1 = 0 := by
      unfold headAttnScore
      rw [Fin.sum_univ_two, hq0, hq1, hk0 1, hX1_0, hX1_1]
      ring
    have hrlt : r.val < d := lt_of_lt_of_le r.isLt hd
    have hv0 : headValue (residualCancelHead d r) (X 0) 0 = -(X 0 ⟨r.val, hrlt⟩) := by
      unfold headValue residualCancelHead
      dsimp only
      have hpt : ∀ s : Fin d,
          (if 2 ≤ r.val ∧ s.val = r.val then (-1 : ℝ) else 0) * X 0 s =
            if s = ⟨r.val, hrlt⟩ then -(X 0 ⟨r.val, hrlt⟩) else 0 := by
        intro s
        by_cases hs : s = ⟨r.val, hrlt⟩
        · subst hs; simp [hr2]
        · have hne : s.val ≠ r.val := fun h => hs (Fin.ext h); simp [hr2, hs, hne]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold headOut
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    change (residualCancelHead d r).WO t 0 *
      (headAttnScore (residualCancelHead d r) X 0 0 * headValue (residualCancelHead d r) (X 0) 0 +
       headAttnScore (residualCancelHead d r) X 0 1 * headValue (residualCancelHead d r) (X 1) 0) = _
    rw [hsc0, hsc1, hv0]
    simp only [one_mul, zero_mul, add_zero, residualCancelHead, hr2, true_and]
    by_cases ht : t.val = r.val
    · have hteq : t = ⟨r.val, hrlt⟩ := Fin.ext ht
      simp only [ht, ↓reduceIte, one_mul, ← hteq]
      simp [X, fourierPosEmbed]
    · simp [ht]
  · unfold headOut residualCancelHead
    simp [hr2]

/-- Explicit depth-`L` (`L ≥ 1`), width-`d` (`d ≥ 2 * p`) residual Transformer computing
`relabelTarget π` exactly across all `L` residual layers. -/
def fourierDepthLTransformer (L d : ℕ) (π : Equiv.Perm (ZMod p)) :
    DepthLTransformer p L d (4 * p) 2 1 where
  E := fourierTokEmbed π
  P := fourierPosEmbed
  layers l h :=
    if l.val = 0 then
      if hh : h.val < 2 * p then
        let qr := (pairIdxEquiv p).symm ⟨h.val, hh⟩
        fourierCrossHead d qr.1 qr.2 false
      else
        residualCancelHead (p := p) d ⟨h.val - 2 * p, by omega⟩
    else
      zeroAttnHead d 2 1
  U c t :=
    if ht : t.val < 2 * p then
      let qr := (pairIdxEquiv p).symm ⟨t.val, ht⟩
      if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
      else Real.sin (fourierAngle π qr.1 c)
    else 0

/-- **Exact Expressivity of Depth-`L` Residual Transformer (`L ≥ 1`, `d ≥ 2 * p`):** computes exact
indicator logits `if c = relabelTarget π (a, b) then p else 0` via residual skip connections. -/
theorem depthL_transformer_exact_logits {L d : ℕ} (hL : 1 ≤ L) (hd : 2 * p ≤ d)
    (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    depthLTransformerLogits (fourierDepthLTransformer L d π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 1 := ⟨L - 1, by omega⟩
  let θ := fourierDepthLTransformer (k + 1) d π
  let X0 := transformerInitStream θ (a, b)
  have hX0_eq : X0 = fun pos s =>
      (if pos = 0 then fourierTokEmbed π a s else fourierTokEmbed π b s) +
        fourierPosEmbed pos s := rfl
  have hfold_zero : ∀ (ls : List (Fin (4 * p) → AttnHead d 2 1)) (X : Fin 2 → Fin d → ℝ),
      (∀ f ∈ ls, f = fun _ => zeroAttnHead d 2 1) →
      ls.foldl (fun Y heads => residualAttnBlock heads Y) X = X := by
    intro ls
    induction ls with
    | nil => intro X _; rfl
    | cons f rest ih =>
      intro X hzero
      rw [List.foldl_cons, hzero f (by simp), residualAttnBlock_zero]
      exact ih X (fun g hg => hzero g (by simp [hg]))
  have hfinal : transformerFinalStream θ (a, b) = residualAttnBlock (θ.layers 0) X0 := by
    unfold transformerFinalStream
    rw [List.ofFn_succ, List.foldl_cons]
    apply hfold_zero
    intro f hf
    rw [List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    funext h
    simp [θ, fourierDepthLTransformer]
  have hstate : ∀ t : Fin d,
      transformerFinalStream θ (a, b) 0 t =
        if ht : t.val < 2 * p then
          let qr := (pairIdxEquiv p).symm ⟨t.val, ht⟩
          if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
          else Real.sin (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
        else 0 := by
    intro t
    rw [hfinal]
    unfold residualAttnBlock mhaOut
    let eSplit : Fin (2 * p) ⊕ Fin (2 * p) ≃ Fin (4 * p) :=
      { toFun := fun s => match s with
          | Sum.inl i => ⟨i.val, by omega⟩
          | Sum.inr i => ⟨2 * p + i.val, by omega⟩
        invFun := fun h =>
          if hh : h.val < 2 * p then Sum.inl ⟨h.val, hh⟩
          else Sum.inr ⟨h.val - 2 * p, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl i => simp [i.isLt]
          | inr i =>
            have hnot : ¬ (2 * p + i.val < 2 * p) := by omega
            simp [hnot]
        right_inv := fun h => by
          by_cases hh : h.val < 2 * p
          · simp [hh]
          · simp [hh]; ext; dsimp only; omega }
    rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
    have hcross_sum :
        (∑ i : Fin (2 * p),
          headOut (θ.layers 0 (eSplit (Sum.inl i))) X0 0 t) =
        if ht : t.val < 2 * p then
          if t.val < 2 then 0
          else
            let qr := (pairIdxEquiv p).symm ⟨t.val, ht⟩
            if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
            else Real.sin (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
        else 0 := by
      rw [← Equiv.sum_comp (pairIdxEquiv p)]
      have hpt : ∀ qr : Fin p × Fin 2,
          headOut (θ.layers 0 (eSplit (Sum.inl (pairIdxEquiv p qr)))) X0 0 t =
          if t.val = 2 * qr.1.val + qr.2.val ∧ qr.1.val ≠ 0 then
            (if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
             else Real.sin (fourierAngle π qr.1 a + fourierAngle π qr.1 b))
          else 0 := by
        intro qr
        have hlt : (pairIdxEquiv p qr).val < 2 * p := (pairIdxEquiv p qr).isLt
        have hlayer : θ.layers 0 (eSplit (Sum.inl (pairIdxEquiv p qr))) =
            fourierCrossHead d qr.1 qr.2 false := by
          simp [θ, fourierDepthLTransformer, eSplit, hlt]
        rw [hlayer, hX0_eq, fourierCrossHead_out hd π a b qr.1 qr.2 false t]
        by_cases hk0 : qr.1.val = 0
        · simp [hk0]
        · by_cases ht' : t.val = 2 * qr.1.val + qr.2.val <;> simp [hk0, ht']
      simp_rw [hpt]
      by_cases ht : t.val < 2 * p
      · simp only [ht, ↓reduceDIte]
        let qr0 := (pairIdxEquiv p).symm ⟨t.val, ht⟩
        have hiff : ∀ qr : Fin p × Fin 2,
            (t.val = 2 * qr.1.val + qr.2.val) ↔ qr = qr0 := by
          intro qr
          constructor
          · intro hv
            apply (pairIdxEquiv p).injective
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hv.symm
          · intro hv
            rw [hv]
            have := congrArg Fin.val ((pairIdxEquiv p).apply_symm_apply ⟨t.val, ht⟩)
            exact this.symm
        by_cases ht2 : t.val < 2
        · simp only [ht2, ↓reduceIte]
          refine Finset.sum_eq_zero fun qr _ => ?_
          have h0 : ¬ (t.val = 2 * qr.1.val + qr.2.val ∧ qr.1.val ≠ 0) := by omega
          simp only [h0, ↓reduceIte]
        · have hne0 : qr0.1.val ≠ 0 := by dsimp [qr0, pairIdxEquiv]; omega
          have hpt2 : ∀ qr : Fin p × Fin 2,
              (if t.val = 2 * qr.1.val + qr.2.val ∧ qr.1.val ≠ 0 then
                (if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
                 else Real.sin (fourierAngle π qr.1 a + fourierAngle π qr.1 b))
              else 0) =
              if qr = qr0 then
                (if qr0.2.val = 0 then Real.cos (fourierAngle π qr0.1 a + fourierAngle π qr0.1 b)
                 else Real.sin (fourierAngle π qr0.1 a + fourierAngle π qr0.1 b))
              else 0 := by
            intro qr
            by_cases hEq : qr = qr0
            · subst hEq
              have htv : t.val = 2 * qr0.1.val + qr0.2.val := (hiff qr0).mpr rfl
              simp [htv, hne0]
            · have hnv : t.val ≠ 2 * qr.1.val + qr.2.val := mt (hiff qr).mp hEq
              simp [hEq, hnv]
          simp_rw [hpt2]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ht2]
          rfl
      · simp only [ht, ↓reduceDIte]
        refine Finset.sum_eq_zero fun qr _ => ?_
        have h0 : ¬ (t.val = 2 * qr.1.val + qr.2.val ∧ qr.1.val ≠ 0) := by omega
        simp only [h0, ↓reduceIte]
    have hcancel_sum :
        (∑ r : Fin (2 * p),
          headOut (θ.layers 0 (eSplit (Sum.inr r))) X0 0 t) =
        if ht : t.val < 2 * p then
          if 2 ≤ t.val then -(fourierTokEmbed π a t) else 0
        else 0 := by
      have hpt : ∀ r : Fin (2 * p),
          headOut (θ.layers 0 (eSplit (Sum.inr r))) X0 0 t =
          if 2 ≤ r.val ∧ t.val = r.val then -(fourierTokEmbed π a t) else 0 := by
        intro r
        have hnot : ¬ (2 * p + r.val < 2 * p) := by omega
        have hlayer : θ.layers 0 (eSplit (Sum.inr r)) = residualCancelHead (p := p) d r := by
          simp only [θ, fourierDepthLTransformer, eSplit, Equiv.coe_fn_mk, Fin.val_zero,
            ↓reduceIte, hnot, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp only; omega)
        rw [hlayer, hX0_eq]
        exact residualCancelHead_out hd π a b r t
      simp_rw [hpt]
      by_cases ht : t.val < 2 * p
      · simp only [ht, ↓reduceDIte]
        let r0 : Fin (2 * p) := ⟨t.val, ht⟩
        by_cases h2 : 2 ≤ t.val
        · have hpt2 : ∀ r : Fin (2 * p),
              (if 2 ≤ r.val ∧ t.val = r.val then -(fourierTokEmbed π a t) else 0) =
              if r = r0 then -(fourierTokEmbed π a t) else 0 := by
            intro r
            by_cases hEq : r = r0
            · subst hEq; simp [r0, h2]
            · have hne : t.val ≠ r.val := fun hv => hEq (Fin.ext hv.symm)
              simp [hEq, hne]
          simp_rw [hpt2]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h2]
        · have h0 : ∀ r : Fin (2 * p), ¬ (2 ≤ r.val ∧ t.val = r.val) := by intro r h; omega
          simp [h2, h0]
      · have h0 : ∀ r : Fin (2 * p), ¬ (2 ≤ r.val ∧ t.val = r.val) := by intro r h; omega
        simp [ht, h0]
    rw [hcross_sum, hcancel_sum]
    have hX0t : X0 0 t = fourierTokEmbed π a t := by
      simp [X0, transformerInitStream, θ, fourierDepthLTransformer, fourierPosEmbed]
    rw [hX0t]
    by_cases ht : t.val < 2 * p
    · simp only [ht, ↓reduceDIte]
      by_cases h2 : t.val < 2
      · have hnot2 : ¬ (2 ≤ t.val) := by omega
        simp only [h2, hnot2, ↓reduceIte, add_zero]
        unfold fourierTokEmbed
        simp only [ht, ↓reduceDIte, pairIdxEquiv, Equiv.coe_fn_symm_mk]
        have hk0 : (⟨t.val / 2, by omega⟩ : Fin p) = 0 := by
          apply Fin.ext; simp only [Fin.val_zero]; omega
        rw [hk0]
        by_cases hm : t.val % 2 = 0 <;> simp [hm, fourierAngle_zero_fin]
      · have hge2 : 2 ≤ t.val := by omega
        simp only [h2, hge2, ↓reduceIte]
        ring
    · simp [ht, fourierTokEmbed]
  change ∑ t : Fin d, θ.U c t * transformerFinalStream θ (a, b) 0 t = _
  simp_rw [hstate]
  have hsum_restrict :
      (∑ t : Fin d, θ.U c t *
        (if ht : t.val < 2 * p then
          let qr := (pairIdxEquiv p).symm ⟨t.val, ht⟩
          if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
          else Real.sin (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
        else 0)) =
      ∑ j : Fin (2 * p),
        let qr := (pairIdxEquiv p).symm j
        (if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
         else Real.sin (fourierAngle π qr.1 c)) *
        (if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
         else Real.sin (fourierAngle π qr.1 a + fourierAngle π qr.1 b)) := by
    let f : Fin d → ℝ := fun t =>
      θ.U c t *
        (if ht : t.val < 2 * p then
          let qr := (pairIdxEquiv p).symm ⟨t.val, ht⟩
          if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
          else Real.sin (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
        else 0)
    have hsub :
        (∑ t : Fin d, f t) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin d => t.val < 2 * p), f t := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hge : ¬ (t.val < 2 * p) := fun hlt => hnot ⟨Finset.mem_univ t, hlt⟩
      simp [f, hge]
    rw [hsub]
    symm
    refine Finset.sum_bij (fun j : Fin (2 * p) => fun _ => (⟨j.val, lt_of_lt_of_le j.isLt hd⟩ : Fin d))
      ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, j.isLt⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (fun x : Fin d => x.val) h)
    · intro t ht
      rw [Finset.mem_filter] at ht
      exact ⟨⟨t.val, ht.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      simp [f, θ, fourierDepthLTransformer, j.isLt]
  rw [hsum_restrict, ← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  have hpair : ∀ k : Fin p,
      (∑ r : Fin 2,
        let qr := (pairIdxEquiv p).symm (pairIdxEquiv p (k, r))
        (if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
         else Real.sin (fourierAngle π qr.1 c)) *
        (if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 a + fourierAngle π qr.1 b)
         else Real.sin (fourierAngle π qr.1 a + fourierAngle π qr.1 b))) =
      Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
    intro k
    rw [Fin.sum_univ_two]
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    rw [Real.cos_sub]
    ring
  simp_rw [hpair]
  exact sum_cos_fourierAngle_sub π a b c

/-- **Exact Classification of Depth-`L` Residual Transformer (`L ≥ 1`, `d ≥ 2 * p`).** -/
theorem depthL_transformer_exact_relabelTarget {L d : ℕ} (hL : 1 ≤ L) (hd : 2 * p ≤ d)
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    depthLTransformerLogits (fourierDepthLTransformer L d π) (a, b) (relabelTarget π (a, b)) = (p : ℝ) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      depthLTransformerLogits (fourierDepthLTransformer L d π) (a, b) c = 0) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      depthLTransformerLogits (fourierDepthLTransformer L d π) (a, b) c <
        depthLTransformerLogits (fourierDepthLTransformer L d π) (a, b) (relabelTarget π (a, b))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  refine ⟨?_, ?_, ?_⟩
  · rw [depthL_transformer_exact_logits hL hd]; simp
  · intro c hc; rw [depthL_transformer_exact_logits hL hd]; simp [hc]
  · intro c hc
    rw [depthL_transformer_exact_logits hL hd, depthL_transformer_exact_logits hL hd]
    simp [hc, hp_pos]

/-- Multi-resource `CostVector` for `OneLayerAttention p d H d_k d_v`:
`E` (`p * d`), `P` (`2 * d`), `H` heads (`2 * d_k * d + 2 * d_v * d` each), `U` (`p * d`). -/
def oneLayerAttnCost (p d H d_k d_v : ℕ) : CostVector :=
  CostVector.dense
    (2 * p * d + 2 * d + H * (2 * d_k * d + 2 * d_v * d) : ℕ)
    (2 * H * (2 * (d_k + d_v) * d + 4 * d_k + 2 * d_v + d * d_v) + 2 * p * d : ℕ)
    (2 * p * d + 2 * d + H * (2 * d_k * d + 2 * d_v * d) + 2 * d : ℕ)
    (2 : ℕ) 0

/-- Multi-resource `CostVector` for `DepthLTransformer p L d H d_k d_v`. -/
def depthLTransformerCost (p L d H d_k d_v : ℕ) : CostVector :=
  CostVector.dense
    (2 * p * d + 2 * d + L * H * (2 * d_k * d + 2 * d_v * d) : ℕ)
    (L * 2 * H * (2 * (d_k + d_v) * d + 4 * d_k + 2 * d_v + d * d_v) + 2 * p * d : ℕ)
    (2 * p * d + 2 * d + L * H * (2 * d_k * d + 2 * d_v * d) + 2 * d : ℕ)
    (L + 1 : ℕ) 0

/-- Exact `O(p²)` parameter count of `fourierOneLayerAttn` and `O(L * p * d)` scaling of
`fourierDepthLTransformer`. -/
theorem transformer_cost {L d : ℕ} (hL : 1 ≤ L) (hd : 2 * p ≤ d) (π : Equiv.Perm (ZMod p)) :
    (oneLayerAttnCost p (2 * p) (2 * p) 2 1).params = ((28 * p * p + 4 * p : ℕ) : ℝ≥0∞) ∧
    (depthLTransformerCost p L d (4 * p) 2 1).params =
      ((2 * p * d + 2 * d + 24 * L * p * d : ℕ) : ℝ≥0∞) ∧
    (depthLTransformerCost p L d (4 * p) 2 1).latency = ((L + 1 : ℕ) : ℝ≥0∞) ∧
    attnLogits (fourierOneLayerAttn π) (π 0, π 0) (π 0) = (p : ℝ) ∧
    depthLTransformerLogits (fourierDepthLTransformer L d π) (π 0, π 0) (π 0) = (p : ℝ) := by
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · unfold oneLayerAttnCost CostVector.dense; dsimp only; congr 1; ring
  · unfold depthLTransformerCost CostVector.dense; dsimp only; congr 1; ring
  · rw [transformer_exact_logits, relabelTarget_zero_left]; simp
  · rw [depthL_transformer_exact_logits hL hd, relabelTarget_zero_left]; simp

/-- **Transformer Readout & Head-Value Dimension Lower Bound:**
1. Any `OneLayerAttention p d H d_k d_v` computing exact indicator logits (`α ≠ β`,
   `α + (p - 1) * β ≠ 0`) must satisfy BOTH `p ≤ d` AND `p ≤ H * d_v`.
2. Any `DepthLTransformer p L d H d_k d_v` computing exact indicator logits must satisfy `p ≤ d`. -/
theorem transformer_dim_lower_bound {d H d_k d_v : ℕ} (π : Equiv.Perm (ZMod p))
    (θ : OneLayerAttention p d H d_k d_v) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((p : ℝ) - 1) * β ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      attnLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else β) :
    p ≤ d ∧ p ≤ H * d_v := by
  constructor
  · exact linear_readout_width_lower_bound π θ.U (attnHidden θ) α β hne hsum hexact
  · -- Factor `attnLogits θ (a, b) c` through the `H * d_v`-dimensional concatenated head-value vector.
    let eProd : Fin H × Fin d_v ≃ Fin (H * d_v) := finProdFinEquiv
    let Ueff : ZMod p → Fin (H * d_v) → ℝ := fun c idx =>
      let hu := eProd.symm idx
      ∑ t : Fin d, θ.U c t * (θ.heads hu.1).WO t hu.2
    let heff : ZMod p × ZMod p → Fin (H * d_v) → ℝ := fun x idx =>
      let hu := eProd.symm idx
      ∑ j : Fin 2, headAttnScore (θ.heads hu.1) (attnEmbedSeq θ x) 0 j *
        headValue (θ.heads hu.1) (attnEmbedSeq θ x j) hu.2
    refine linear_readout_width_lower_bound π Ueff heff α β hne hsum fun a b c => ?_
    rw [← hexact a b c]
    unfold attnLogits attnHidden mhaOut headOut
    calc (∑ idx : Fin (H * d_v), Ueff c idx * heff (a, b) idx)
        = ∑ h : Fin H, ∑ u : Fin d_v,
            (∑ t : Fin d, θ.U c t * (θ.heads h).WO t u) *
              (∑ j : Fin 2, headAttnScore (θ.heads h) (attnEmbedSeq θ (a, b)) 0 j *
                headValue (θ.heads h) (attnEmbedSeq θ (a, b) j) u) := by
          rw [← Equiv.sum_comp eProd (fun idx : Fin (H * d_v) => Ueff c idx * heff (a, b) idx),
            Fintype.sum_prod_type]
          simp only [Ueff, heff, Equiv.symm_apply_apply]
      _ = ∑ h : Fin H, ∑ t : Fin d, ∑ u : Fin d_v,
            θ.U c t * ((θ.heads h).WO t u *
              ∑ j : Fin 2, headAttnScore (θ.heads h) (attnEmbedSeq θ (a, b)) 0 j *
                headValue (θ.heads h) (attnEmbedSeq θ (a, b) j) u) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
          ring
      _ = ∑ t : Fin d, ∑ h : Fin H, ∑ u : Fin d_v,
            θ.U c t * ((θ.heads h).WO t u *
              ∑ j : Fin 2, headAttnScore (θ.heads h) (attnEmbedSeq θ (a, b)) 0 j *
                headValue (θ.heads h) (attnEmbedSeq θ (a, b) j) u) :=
          Finset.sum_comm
      _ = ∑ t : Fin d, θ.U c t * ∑ h : Fin H, ∑ u : Fin d_v,
            (θ.heads h).WO t u *
              ∑ j : Fin 2, headAttnScore (θ.heads h) (attnEmbedSeq θ (a, b)) 0 j *
                headValue (θ.heads h) (attnEmbedSeq θ (a, b) j) u := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [← Finset.mul_sum]

/-- Depth-`L` Transformer model-dimension capacity lower bound (`p ≤ d`). -/
theorem depthL_transformer_dim_lower_bound {L d H d_k d_v : ℕ} (π : Equiv.Perm (ZMod p))
    (θ : DepthLTransformer p L d H d_k d_v) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((p : ℝ) - 1) * β ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      depthLTransformerLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else β) :
    p ≤ d :=
  linear_readout_width_lower_bound π θ.U (fun x => transformerFinalStream θ x 0) α β hne hsum hexact

end TransformerSection

/-! ## Section 3: Architecture Family C — State-Space Models (`ModularSSM`, `SelectiveSSM`, `LTISSM`) -/

section SSMSection

open Spec TorchLean

variable {p : ℕ} [NeZero p]

/-- General recurrent state-space core over vocabulary `ZMod p` with state dimension `d_s`:
initial state `s0`, input-dependent transition matrix `A : ZMod p → Matrix (Fin d_s) (Fin d_s) ℝ`,
and input injection `B : ZMod p → Fin d_s → ℝ`.
Encompasses both linear time-invariant (LTI) SSMs (`A` constant in `u`) and selective / Mamba-style
input-gated SSMs (`B = 0`, `A u` token-dependent). -/
structure ModularSSM (p d_s : ℕ) [NeZero p] where
  s0 : Fin d_s → ℝ
  A : ZMod p → Matrix (Fin d_s) (Fin d_s) ℝ
  B : ZMod p → Fin d_s → ℝ

/-- Single recurrent state-space transition step `s_{t} = A(u) s_{t-1} + B(u)`. -/
def ssmStepFn {d_s : ℕ} (core : ModularSSM p d_s) (s : Fin d_s → ℝ) (u : ZMod p) :
    Fin d_s → ℝ :=
  fun i => (∑ j : Fin d_s, core.A u i j * s j) + core.B u i

/-- Sequential scan of a `ModularSSM` over an arbitrary token list `seq : List (ZMod p)`. -/
def ssmScan {d_s : ℕ} (core : ModularSSM p d_s) (seq : List (ZMod p)) : Fin d_s → ℝ :=
  seq.foldl (ssmStepFn core) core.s0

theorem ssmScan_nil {d_s : ℕ} (core : ModularSSM p d_s) :
    ssmScan core [] = core.s0 := rfl

theorem ssmScan_pair {d_s : ℕ} (core : ModularSSM p d_s) (a b : ZMod p) :
    ssmScan core [a, b] = ssmStepFn core (ssmStepFn core core.s0 a) b := rfl

/-- Explicit equivalence between 2-step `ssmScan` and TorchLean's `Spec.Sequence.mapAccum 2`
(the recurrence loop underlying `Models.Grammar.Arch.scan`). -/
theorem ssmScan_eq_mapAccum_two {d_s : ℕ} (core : ModularSSM p d_s) (seq : Fin 2 → ZMod p) :
    (Sequence.mapAccum 2 core.s0 (fun t s => (ssmStepFn core s (seq t), (0 : ℝ)))).1 =
      ssmScan core [seq 0, seq 1] := by
  unfold Sequence.mapAccum ssmScan
  rw [Sequence.Internal.mapAccumLoop]
  simp only [show (0 : ℕ) < 2 by decide, ↓reduceDIte]
  rw [Sequence.Internal.mapAccumLoop]
  simp only [show (1 : ℕ) < 2 by decide, ↓reduceDIte]
  rw [Sequence.Internal.mapAccumLoop]
  simp only [show ¬((2 : ℕ) < 2) by decide, ↓reduceDIte]
  rfl

/-! ### 3A. Selective / Rotation-Gated SSM (Zero Nonlinearities, Exact `SO(2)^p` Group Rep) -/

/-- Selective / input-gated SSM with purely linear readout `U : ZMod p → Fin d_s → ℝ` (`B = 0`,
no nonlinear activation anywhere). -/
structure SelectiveSSM (p d_s : ℕ) [NeZero p] where
  s0 : Fin d_s → ℝ
  A : ZMod p → Matrix (Fin d_s) (Fin d_s) ℝ
  U : ZMod p → Fin d_s → ℝ

/-- Embed `SelectiveSSM` into the unified `ModularSSM` recurrence (`B = 0`). -/
def SelectiveSSM.toModularSSM {d_s : ℕ} (θ : SelectiveSSM p d_s) : ModularSSM p d_s where
  s0 := θ.s0
  A := θ.A
  B _ _ := 0

/-- Final recurrent state after scanning the 2-token input `[a, b]`. -/
def selectiveSSMState {d_s : ℕ} (θ : SelectiveSSM p d_s) (x : ZMod p × ZMod p) :
    Fin d_s → ℝ :=
  ssmScan θ.toModularSSM [x.1, x.2]

/-- Output logits of `SelectiveSSM`: purely linear unembedding `U s_2`. -/
def selectiveSSMLogits {d_s : ℕ} (θ : SelectiveSSM p d_s) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ i : Fin d_s, θ.U c i * selectiveSSMState θ x i

/-- White-box `Objects.Architecture.RepFactorization` factoring `SelectiveSSM` through its
recurrent final state `Fin d_s → ℝ`. -/
def selectiveSSMRepFactorization (p d_s : ℕ) [NeZero p] :
    RepFactorization (SelectiveSSM p d_s) (ZMod p × ZMod p) (Fin d_s → ℝ) (ZMod p → ℝ)
      selectiveSSMLogits where
  featureMap θ x := selectiveSSMState θ x
  head θ s c := ∑ i : Fin d_s, θ.U c i * s i
  factor_eq _ _ := rfl

theorem selectiveSSMLogits_hasLinearReadoutFactorization (p d_s : ℕ) [NeZero p] :
    HasLinearReadoutFactorization d_s (selectiveSSMLogits (p := p) (d_s := d_s)) :=
  ⟨selectiveSSMRepFactorization p d_s, fun θ => ⟨θ.U, fun _ _ => rfl⟩⟩

/-- Block-diagonal `SO(2)^p` rotation matrix on `ℝ^{2p}` whose `k`-th `2 × 2` block rotates by
`fourierAngle π k u = 2π k (π.symm u).val / p`. -/
def blockRotMat (π : Equiv.Perm (ZMod p)) (u : ZMod p) :
    Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ :=
  Matrix.of fun i j =>
    let ki : Fin p := ((pairIdxEquiv p).symm i).1
    let ri : Fin 2 := ((pairIdxEquiv p).symm i).2
    let kj : Fin p := ((pairIdxEquiv p).symm j).1
    let rj : Fin 2 := ((pairIdxEquiv p).symm j).2
    if ki = kj then
      let θ := fourierAngle π ki u
      if ri.val = 0 ∧ rj.val = 0 then Real.cos θ
      else if ri.val = 0 ∧ rj.val = 1 then -Real.sin θ
      else if ri.val = 1 ∧ rj.val = 0 then Real.sin θ
      else Real.cos θ
    else 0

/-- Explicit state-dimension-`2 * p` Selective SSM using exact `SO(2)^p` block rotations and a
single linear unembedding (ZERO nonlinear activations). -/
def fourierSelectiveSSM (π : Equiv.Perm (ZMod p)) : SelectiveSSM p (2 * p) where
  s0 i := if ((pairIdxEquiv p).symm i).2.val = 0 then 1 else 0
  A := blockRotMat π
  U c i :=
    let qr := (pairIdxEquiv p).symm i
    if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 c)
    else Real.sin (fourierAngle π qr.1 c)

omit [NeZero p] in
private theorem blockRotMat_mul_vec_pair (π : Equiv.Perm (ZMod p)) (u : ZMod p)
    (v : Fin (2 * p) → ℝ) (k : Fin p) :
    (∑ j : Fin (2 * p), blockRotMat π u (pairIdxEquiv p (k, 0)) j * v j) =
      Real.cos (fourierAngle π k u) * v (pairIdxEquiv p (k, 0)) -
        Real.sin (fourierAngle π k u) * v (pairIdxEquiv p (k, 1)) ∧
    (∑ j : Fin (2 * p), blockRotMat π u (pairIdxEquiv p (k, 1)) j * v j) =
      Real.sin (fourierAngle π k u) * v (pairIdxEquiv p (k, 0)) +
        Real.cos (fourierAngle π k u) * v (pairIdxEquiv p (k, 1)) := by
  constructor
  · rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpt : ∀ k' : Fin p,
        (∑ r' : Fin 2, blockRotMat π u (pairIdxEquiv p (k, 0)) (pairIdxEquiv p (k', r')) *
          v (pairIdxEquiv p (k', r'))) =
        if k' = k then
          Real.cos (fourierAngle π k u) * v (pairIdxEquiv p (k, 0)) -
            Real.sin (fourierAngle π k u) * v (pairIdxEquiv p (k, 1))
        else 0 := by
      intro k'
      rw [Fin.sum_univ_two]
      by_cases hk : k' = k
      · subst hk
        simp only [blockRotMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
          Fin.val_zero, Fin.val_one, and_self, show (1 : ℕ) ≠ 0 by decide, and_false]
        ring
      · have hne : k ≠ k' := Ne.symm hk
        simp [blockRotMat, hk, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpt : ∀ k' : Fin p,
        (∑ r' : Fin 2, blockRotMat π u (pairIdxEquiv p (k, 1)) (pairIdxEquiv p (k', r')) *
          v (pairIdxEquiv p (k', r'))) =
        if k' = k then
          Real.sin (fourierAngle π k u) * v (pairIdxEquiv p (k, 0)) +
            Real.cos (fourierAngle π k u) * v (pairIdxEquiv p (k, 1))
        else 0 := by
      intro k'
      rw [Fin.sum_univ_two]
      by_cases hk : k' = k
      · subst hk
        simp only [blockRotMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
          Fin.val_zero, Fin.val_one, and_self, show (1 : ℕ) ≠ 0 by decide,
          show (0 : ℕ) ≠ 1 by decide, and_false, false_and]
      · have hne : k ≠ k' := Ne.symm hk
        simp [blockRotMat, hk, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Internal Group Representation Theorem for Selective SSM (`SO(2)^p`):**
the transition matrices `u ↦ blockRotMat π u` form an exact orthogonal group representation of
`(ZMod p, +)` conjugated by `π`:
1. `blockRotMat π (π 0) = 1`;
2. `blockRotMat π (π (x + y)) = blockRotMat π (π x) * blockRotMat π (π y)` (and equivalently
   `blockRotMat π (relabelTarget π (a, b)) = blockRotMat π a * blockRotMat π b`);
3. `(blockRotMat π u)ᵀ * blockRotMat π u = 1` and `blockRotMat π u * (blockRotMat π u)ᵀ = 1`. -/
theorem ssm_internal_group_rep (π : Equiv.Perm (ZMod p)) :
    blockRotMat π (π 0) = (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) ∧
    (∀ x y : ZMod p, blockRotMat π (π (x + y)) = blockRotMat π (π x) * blockRotMat π (π y)) ∧
    (∀ a b : ZMod p, blockRotMat π (relabelTarget π (a, b)) = blockRotMat π a * blockRotMat π b) ∧
    (∀ u : ZMod p,
      (blockRotMat π u)ᵀ * blockRotMat π u = 1 ∧ blockRotMat π u * (blockRotMat π u)ᵀ = 1) := by
  have hfin2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r => by fin_cases r <;> simp
  have hmul_ab : ∀ a b : ZMod p,
      blockRotMat π (relabelTarget π (a, b)) = blockRotMat π a * blockRotMat π b := by
    intro a b
    ext i j
    rw [Matrix.mul_apply]
    obtain ⟨⟨ki, ri⟩, rfl⟩ : ∃ qr, i = pairIdxEquiv p qr :=
      ⟨(pairIdxEquiv p).symm i, ((pairIdxEquiv p).apply_symm_apply i).symm⟩
    obtain ⟨⟨kj, rj⟩, rfl⟩ : ∃ qr, j = pairIdxEquiv p qr :=
      ⟨(pairIdxEquiv p).symm j, ((pairIdxEquiv p).apply_symm_apply j).symm⟩
    have hvec := blockRotMat_mul_vec_pair π a (fun l => blockRotMat π b l (pairIdxEquiv p (kj, rj))) ki
    by_cases hkk : ki = kj
    · subst hkk
      rcases hfin2 ri with rfl | rfl <;> rcases hfin2 rj with rfl | rfl
      · rw [hvec.1]
        simp only [blockRotMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
          Fin.val_zero, Fin.val_one, and_self, show (1 : ℕ) ≠ 0 by decide,
          show (0 : ℕ) ≠ 1 by decide, false_and]
        rw [cos_fourierAngle_relabelTarget, Real.cos_add]
      · rw [hvec.1]
        simp only [blockRotMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
          Fin.val_zero, Fin.val_one, and_self, show (1 : ℕ) ≠ 0 by decide,
          and_false, false_and]
        rw [sin_fourierAngle_relabelTarget, Real.sin_add]
        ring
      · rw [hvec.2]
        simp only [blockRotMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
          Fin.val_zero, Fin.val_one, and_self, show (1 : ℕ) ≠ 0 by decide,
          show (0 : ℕ) ≠ 1 by decide, false_and]
        rw [sin_fourierAngle_relabelTarget, Real.sin_add]
      · rw [hvec.2]
        simp only [blockRotMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
          Fin.val_zero, Fin.val_one, and_self, show (1 : ℕ) ≠ 0 by decide,
          and_false, false_and]
        rw [cos_fourierAngle_relabelTarget, Real.cos_add]
        ring
    · rcases hfin2 ri with rfl | rfl
      · rw [hvec.1]; simp [blockRotMat, hkk]
      · rw [hvec.2]; simp [blockRotMat, hkk]
  have hone : blockRotMat π (π 0) = (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) := by
    ext i j
    obtain ⟨⟨ki, ri⟩, rfl⟩ : ∃ qr, i = pairIdxEquiv p qr :=
      ⟨(pairIdxEquiv p).symm i, ((pairIdxEquiv p).apply_symm_apply i).symm⟩
    obtain ⟨⟨kj, rj⟩, rfl⟩ : ∃ qr, j = pairIdxEquiv p qr :=
      ⟨(pairIdxEquiv p).symm j, ((pairIdxEquiv p).apply_symm_apply j).symm⟩
    by_cases hkk : ki = kj
    · subst hkk
      rcases hfin2 ri with rfl | rfl <;> rcases hfin2 rj with rfl | rfl <;>
        simp [blockRotMat, fourierAngle_token_zero]
    · have hne : pairIdxEquiv p (ki, ri) ≠ pairIdxEquiv p (kj, rj) := by
        intro h
        exact hkk (congrArg Prod.fst ((pairIdxEquiv p).injective h))
      simp [blockRotMat, hkk, hne]
  have hmul_xy : ∀ x y : ZMod p,
      blockRotMat π (π (x + y)) = blockRotMat π (π x) * blockRotMat π (π y) := by
    intro x y
    have h := hmul_ab (π x) (π y)
    simpa [relabelTarget] using h
  have horth : ∀ u : ZMod p,
      (blockRotMat π u)ᵀ * blockRotMat π u = 1 ∧ blockRotMat π u * (blockRotMat π u)ᵀ = 1 := by
    intro u
    have hT : (blockRotMat π u)ᵀ = blockRotMat π (π (-π.symm u)) := by
      ext i j
      rw [Matrix.transpose_apply]
      obtain ⟨⟨ki, ri⟩, rfl⟩ : ∃ qr, i = pairIdxEquiv p qr :=
        ⟨(pairIdxEquiv p).symm i, ((pairIdxEquiv p).apply_symm_apply i).symm⟩
      obtain ⟨⟨kj, rj⟩, rfl⟩ : ∃ qr, j = pairIdxEquiv p qr :=
        ⟨(pairIdxEquiv p).symm j, ((pairIdxEquiv p).apply_symm_apply j).symm⟩
      have h1 : Real.cos (fourierAngle π ki u) * Real.cos (fourierAngle π ki (π (-π.symm u))) -
          Real.sin (fourierAngle π ki u) * Real.sin (fourierAngle π ki (π (-π.symm u))) = 1 := by
        calc Real.cos (fourierAngle π ki u) * Real.cos (fourierAngle π ki (π (-π.symm u))) -
              Real.sin (fourierAngle π ki u) * Real.sin (fourierAngle π ki (π (-π.symm u)))
            = Real.cos (fourierAngle π ki u + fourierAngle π ki (π (-π.symm u))) :=
              (Real.cos_add _ _).symm
          _ = Real.cos (fourierAngle π ki (relabelTarget π (u, π (-π.symm u)))) :=
              (cos_fourierAngle_relabelTarget π ki u (π (-π.symm u))).symm
          _ = 1 := by rw [relabelTarget_inv_right, fourierAngle_token_zero, Real.cos_zero]
      have h2 : Real.sin (fourierAngle π ki u) * Real.cos (fourierAngle π ki (π (-π.symm u))) +
          Real.cos (fourierAngle π ki u) * Real.sin (fourierAngle π ki (π (-π.symm u))) = 0 := by
        calc Real.sin (fourierAngle π ki u) * Real.cos (fourierAngle π ki (π (-π.symm u))) +
              Real.cos (fourierAngle π ki u) * Real.sin (fourierAngle π ki (π (-π.symm u)))
            = Real.sin (fourierAngle π ki u + fourierAngle π ki (π (-π.symm u))) :=
              (Real.sin_add _ _).symm
          _ = Real.sin (fourierAngle π ki (relabelTarget π (u, π (-π.symm u)))) :=
              (sin_fourierAngle_relabelTarget π ki u (π (-π.symm u))).symm
          _ = 0 := by rw [relabelTarget_inv_right, fourierAngle_token_zero, Real.sin_zero]
      have hsq := Real.cos_sq_add_sin_sq (fourierAngle π ki u)
      have hcos_neg : Real.cos (fourierAngle π ki (π (-π.symm u))) = Real.cos (fourierAngle π ki u) := by
        calc Real.cos (fourierAngle π ki (π (-π.symm u)))
            = (Real.cos (fourierAngle π ki u) ^ 2 + Real.sin (fourierAngle π ki u) ^ 2) *
                Real.cos (fourierAngle π ki (π (-π.symm u))) := by rw [hsq, one_mul]
          _ = Real.cos (fourierAngle π ki u) *
                (Real.cos (fourierAngle π ki u) * Real.cos (fourierAngle π ki (π (-π.symm u))) -
                  Real.sin (fourierAngle π ki u) * Real.sin (fourierAngle π ki (π (-π.symm u)))) +
              Real.sin (fourierAngle π ki u) *
                (Real.sin (fourierAngle π ki u) * Real.cos (fourierAngle π ki (π (-π.symm u))) +
                  Real.cos (fourierAngle π ki u) * Real.sin (fourierAngle π ki (π (-π.symm u)))) := by ring
          _ = Real.cos (fourierAngle π ki u) := by rw [h1, h2]; ring
      have hsin_neg : Real.sin (fourierAngle π ki (π (-π.symm u))) = -Real.sin (fourierAngle π ki u) := by
        calc Real.sin (fourierAngle π ki (π (-π.symm u)))
            = (Real.cos (fourierAngle π ki u) ^ 2 + Real.sin (fourierAngle π ki u) ^ 2) *
                Real.sin (fourierAngle π ki (π (-π.symm u))) := by rw [hsq, one_mul]
          _ = Real.cos (fourierAngle π ki u) *
                (Real.sin (fourierAngle π ki u) * Real.cos (fourierAngle π ki (π (-π.symm u))) +
                  Real.cos (fourierAngle π ki u) * Real.sin (fourierAngle π ki (π (-π.symm u)))) -
              Real.sin (fourierAngle π ki u) *
                (Real.cos (fourierAngle π ki u) * Real.cos (fourierAngle π ki (π (-π.symm u))) -
                  Real.sin (fourierAngle π ki u) * Real.sin (fourierAngle π ki (π (-π.symm u)))) := by ring
          _ = -Real.sin (fourierAngle π ki u) := by rw [h1, h2]; ring
      by_cases hkk : ki = kj
      · subst hkk
        rcases hfin2 ri with rfl | rfl <;> rcases hfin2 rj with rfl | rfl <;>
          simp [blockRotMat, hcos_neg, hsin_neg]
      · have hkk' : kj ≠ ki := Ne.symm hkk
        simp [blockRotMat, hkk, hkk']
    rw [hT, ← hmul_ab, ← hmul_ab, relabelTarget_comm π (π (-π.symm u)) u,
      relabelTarget_inv_right, hone]
    exact ⟨rfl, rfl⟩
  exact ⟨hone, hmul_xy, hmul_ab, horth⟩

/-- **Canonical `Objects.Architecture.IsGroupRep` Grounding (`S2-GAP-9`):** the `SO(2)^p`
block-rotation transition matrices `blockRotMat π ∘ π` form a genuine monoid/group representation
of `Multiplicative (ZMod p)` in `Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ`. -/
theorem ssm_blockRotMat_isGroupRep (π : Equiv.Perm (ZMod p)) :
    IsGroupRep (fun g : Multiplicative (ZMod p) => blockRotMat π (π (Multiplicative.toAdd g))) :=
  ⟨(ssm_internal_group_rep π).1, fun _ _ => (ssm_internal_group_rep π).2.1 _ _⟩

/-- Exact final Fourier state of `fourierSelectiveSSM π` after scanning `[a, b]` and Euclidean
state-norm conservation `∑ i, (s_2 i)^2 = p`. -/
theorem selectiveSSM_final_state (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    (∀ k : Fin p,
      selectiveSSMState (fourierSelectiveSSM π) (a, b) (pairIdxEquiv p (k, 0)) =
        Real.cos (fourierAngle π k a + fourierAngle π k b) ∧
      selectiveSSMState (fourierSelectiveSSM π) (a, b) (pairIdxEquiv p (k, 1)) =
        Real.sin (fourierAngle π k a + fourierAngle π k b)) ∧
    ∑ i : Fin (2 * p), (selectiveSSMState (fourierSelectiveSSM π) (a, b) i) ^ 2 = (p : ℝ) := by
  have hstep1 : ∀ k : Fin p,
      ssmStepFn (fourierSelectiveSSM π).toModularSSM (fourierSelectiveSSM π).s0 a
          (pairIdxEquiv p (k, 0)) = Real.cos (fourierAngle π k a) ∧
      ssmStepFn (fourierSelectiveSSM π).toModularSSM (fourierSelectiveSSM π).s0 a
          (pairIdxEquiv p (k, 1)) = Real.sin (fourierAngle π k a) := by
    intro k
    unfold ssmStepFn SelectiveSSM.toModularSSM
    dsimp only
    have h := blockRotMat_mul_vec_pair π a (fourierSelectiveSSM π).s0 k
    have hs0_0 : (fourierSelectiveSSM π).s0 (pairIdxEquiv p (k, 0)) = 1 := by
      simp [fourierSelectiveSSM]
    have hs0_1 : (fourierSelectiveSSM π).s0 (pairIdxEquiv p (k, 1)) = 0 := by
      simp [fourierSelectiveSSM]
    constructor
    · change (∑ j : Fin (2 * p), blockRotMat π a (pairIdxEquiv p (k, 0)) j *
          (fourierSelectiveSSM π).s0 j) + 0 = _
      rw [add_zero, h.1, hs0_0, hs0_1]; ring
    · change (∑ j : Fin (2 * p), blockRotMat π a (pairIdxEquiv p (k, 1)) j *
          (fourierSelectiveSSM π).s0 j) + 0 = _
      rw [add_zero, h.2, hs0_0, hs0_1]; ring
  have hstep2 : ∀ k : Fin p,
      selectiveSSMState (fourierSelectiveSSM π) (a, b) (pairIdxEquiv p (k, 0)) =
        Real.cos (fourierAngle π k a + fourierAngle π k b) ∧
      selectiveSSMState (fourierSelectiveSSM π) (a, b) (pairIdxEquiv p (k, 1)) =
        Real.sin (fourierAngle π k a + fourierAngle π k b) := by
    intro k
    unfold selectiveSSMState ssmScan
    dsimp only
    unfold ssmStepFn SelectiveSSM.toModularSSM
    dsimp only
    let s1 := ssmStepFn (fourierSelectiveSSM π).toModularSSM (fourierSelectiveSSM π).s0 a
    have h := blockRotMat_mul_vec_pair π b s1 k
    constructor
    · change (∑ j : Fin (2 * p), blockRotMat π b (pairIdxEquiv p (k, 0)) j * s1 j) + 0 = _
      rw [add_zero, h.1]
      dsimp only [s1]
      rw [(hstep1 k).1, (hstep1 k).2, Real.cos_add]; ring
    · change (∑ j : Fin (2 * p), blockRotMat π b (pairIdxEquiv p (k, 1)) j * s1 j) + 0 = _
      rw [add_zero, h.2]
      dsimp only [s1]
      rw [(hstep1 k).1, (hstep1 k).2, Real.sin_add]; ring
  refine ⟨hstep2, ?_⟩
  rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  have hpair : ∀ k : Fin p,
      (∑ r : Fin 2, (selectiveSSMState (fourierSelectiveSSM π) (a, b) (pairIdxEquiv p (k, r))) ^ 2) =
        1 := by
    intro k
    rw [Fin.sum_univ_two, (hstep2 k).1, (hstep2 k).2, Real.cos_sq_add_sin_sq]
  simp_rw [hpair]
  simp

/-- **Exact Expressivity of Selective SSM (`d_s = 2 * p`, purely linear readout):** computes exact
indicator logits `if c = relabelTarget π (a, b) then p else 0` with zero nonlinearities. -/
theorem selectiveSSM_exact_logits (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    selectiveSSMLogits (fourierSelectiveSSM π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  have hst := (selectiveSSM_final_state π a b).1
  unfold selectiveSSMLogits
  rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  have hpair : ∀ k : Fin p,
      (∑ r : Fin 2, (fourierSelectiveSSM π).U c (pairIdxEquiv p (k, r)) *
        selectiveSSMState (fourierSelectiveSSM π) (a, b) (pairIdxEquiv p (k, r))) =
        Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
    intro k
    rw [Fin.sum_univ_two, (hst k).1, (hst k).2]
    simp only [fourierSelectiveSSM, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    rw [Real.cos_sub]
    ring
  simp_rw [hpair]
  exact sum_cos_fourierAngle_sub π a b c

/-- **Exact Classification of Selective SSM.** -/
theorem selectiveSSM_exact_relabelTarget (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    selectiveSSMLogits (fourierSelectiveSSM π) (a, b) (relabelTarget π (a, b)) = (p : ℝ) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      selectiveSSMLogits (fourierSelectiveSSM π) (a, b) c = 0) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      selectiveSSMLogits (fourierSelectiveSSM π) (a, b) c <
        selectiveSSMLogits (fourierSelectiveSSM π) (a, b) (relabelTarget π (a, b))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  refine ⟨?_, ?_, ?_⟩
  · rw [selectiveSSM_exact_logits]; simp
  · intro c hc; rw [selectiveSSM_exact_logits]; simp [hc]
  · intro c hc; rw [selectiveSSM_exact_logits, selectiveSSM_exact_logits]; simp [hc, hp_pos]

/-! ### 3B. LTI Additive-State SSM + Factored Quadratic Readout (`A = I`, `d_s = 2 * p`) -/

/-- Diagonal linear time-invariant (LTI) SSM (`s_t = diag(A_diag) s_{t-1} + B u_t`) paired with a
factored quadratic + linear readout of hidden width `m`. -/
structure LTISSM (p d_s m : ℕ) [NeZero p] where
  s0 : Fin d_s → ℝ
  A_diag : Fin d_s → ℝ
  B : ZMod p → Fin d_s → ℝ
  V : Fin m → Fin d_s → ℝ
  U : ZMod p → Fin m → ℝ
  L : ZMod p → Fin d_s → ℝ

/-- Embed `LTISSM` into the unified `ModularSSM` recurrence with constant diagonal transition. -/
def LTISSM.toModularSSM {d_s m : ℕ} (θ : LTISSM p d_s m) : ModularSSM p d_s where
  s0 := θ.s0
  A _ := Matrix.diagonal θ.A_diag
  B := θ.B

/-- Recurrent state of `LTISSM` after scanning `[a, b]`. -/
def ltiSSMState {d_s m : ℕ} (θ : LTISSM p d_s m) (x : ZMod p × ZMod p) : Fin d_s → ℝ :=
  ssmScan θ.toModularSSM [x.1, x.2]

/-- Output logits of `LTISSM` with factored quadratic + linear readout. -/
def ltiSSMLogits {d_s m : ℕ} (θ : LTISSM p d_s m) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  (∑ j : Fin m, θ.U c j * (∑ i : Fin d_s, θ.V j i * ltiSSMState θ x i) ^ 2) +
    ∑ i : Fin d_s, θ.L c i * ltiSSMState θ x i

/-- When `s0 = 0` and `A_diag = 1`, the LTI SSM computes the exact additive state `s_2 = B a + B b`. -/
theorem ltiSSM_state_additive {d_s m : ℕ} (θ : LTISSM p d_s m)
    (hs0 : ∀ i, θ.s0 i = 0) (hA : ∀ i, θ.A_diag i = 1) (a b : ZMod p) (i : Fin d_s) :
    ltiSSMState θ (a, b) i = θ.B a i + θ.B b i := by
  unfold ltiSSMState ssmScan ssmStepFn LTISSM.toModularSSM
  simp only [List.foldl_cons, List.foldl_nil, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hs0, hA, zero_add, one_mul]

/-- Indexing equivalence `Fin p × Fin 3 ≃ Fin (3 * p)` for the 3 factored quadratic units per
frequency (`x_k²`, `y_k²`, `(x_k + y_k)²`). -/
def tripleIdxEquiv (p : ℕ) : Fin p × Fin 3 ≃ Fin (3 * p) where
  toFun q := ⟨3 * q.1.val + q.2.val, by omega⟩
  invFun j := (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩)
  left_inv q := by
    rcases q with ⟨⟨k, hk⟩, ⟨r, hr⟩⟩
    ext <;> dsimp only <;> omega
  right_inv j := by
    rcases j with ⟨j, hj⟩
    ext
    dsimp only
    omega

/-- Explicit LTI additive-state SSM (`A = I`, `d_s = 2 * p`, `s_2 = B a + B b`) with width-`3 * p`
factored quadratic + linear readout computing `relabelTarget π` via the exact doubling identity
`x_k² - y_k² - x_{2k mod p} = 2 cos(α_k + β_k)` and `2 x_k y_k - y_{2k mod p} = 2 sin(α_k + β_k)`. -/
def fourierLTISSM (π : Equiv.Perm (ZMod p)) : LTISSM p (2 * p) (3 * p) where
  s0 _ := 0
  A_diag _ := 1
  B u i :=
    let qr := (pairIdxEquiv p).symm i
    if qr.2.val = 0 then Real.cos (fourierAngle π qr.1 u)
    else Real.sin (fourierAngle π qr.1 u)
  V j i :=
    let kr := (tripleIdxEquiv p).symm j
    let qr := (pairIdxEquiv p).symm i
    if qr.1 = kr.1 then
      if kr.2.val = 0 then (if qr.2.val = 0 then 1 else 0)
      else if kr.2.val = 1 then (if qr.2.val = 1 then 1 else 0)
      else 1
    else 0
  U c j :=
    let kr := (tripleIdxEquiv p).symm j
    let γ := fourierAngle π kr.1 c
    if kr.2.val = 0 then (1 / 2 : ℝ) * Real.cos γ - (1 / 2 : ℝ) * Real.sin γ
    else if kr.2.val = 1 then -(1 / 2 : ℝ) * Real.cos γ - (1 / 2 : ℝ) * Real.sin γ
    else (1 / 2 : ℝ) * Real.sin γ
  L c i :=
    let qr := (pairIdxEquiv p).symm i
    if qr.2.val = 0 then
      ∑ k : Fin p, if (2 * k.val) % p = qr.1.val then -(1 / 2 : ℝ) * Real.cos (fourierAngle π k c) else 0
    else
      ∑ k : Fin p, if (2 * k.val) % p = qr.1.val then -(1 / 2 : ℝ) * Real.sin (fourierAngle π k c) else 0

/-- **Exact Expressivity of LTI Additive-State SSM (`A = I`, `d_s = 2 * p`, `m = 3 * p`):**
computes exact indicator logits `if c = relabelTarget π (a, b) then p else 0`. -/
theorem ltiSSM_exact_logits (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    ltiSSMLogits (fourierLTISSM π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hst : ∀ i : Fin (2 * p),
      ltiSSMState (fourierLTISSM π) (a, b) i =
        (fourierLTISSM π).B a i + (fourierLTISSM π).B b i :=
    fun i => ltiSSM_state_additive (fourierLTISSM π) (fun _ => rfl) (fun _ => rfl) a b i
  let xk : Fin p → ℝ := fun k => Real.cos (fourierAngle π k a) + Real.cos (fourierAngle π k b)
  let yk : Fin p → ℝ := fun k => Real.sin (fourierAngle π k a) + Real.sin (fourierAngle π k b)
  have hst0 : ∀ k : Fin p, ltiSSMState (fourierLTISSM π) (a, b) (pairIdxEquiv p (k, 0)) = xk k := by
    intro k; rw [hst]; simp [fourierLTISSM, xk]
  have hst1 : ∀ k : Fin p, ltiSSMState (fourierLTISSM π) (a, b) (pairIdxEquiv p (k, 1)) = yk k := by
    intro k; rw [hst]; simp [fourierLTISSM, yk]
  have hV : ∀ (k : Fin p) (r : Fin 3),
      (∑ i : Fin (2 * p),
        (fourierLTISSM π).V (tripleIdxEquiv p (k, r)) i *
          ltiSSMState (fourierLTISSM π) (a, b) i) =
      if r.val = 0 then xk k else if r.val = 1 then yk k else xk k + yk k := by
    intro k r
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hpt : ∀ k' : Fin p,
        (∑ r' : Fin 2, (fourierLTISSM π).V (tripleIdxEquiv p (k, r)) (pairIdxEquiv p (k', r')) *
          ltiSSMState (fourierLTISSM π) (a, b) (pairIdxEquiv p (k', r'))) =
        if k' = k then (if r.val = 0 then xk k else if r.val = 1 then yk k else xk k + yk k)
        else 0 := by
      intro k'
      rw [Fin.sum_univ_two, hst0, hst1]
      by_cases hk : k' = k
      · subst hk
        fin_cases r <;> simp [fourierLTISSM]
      · simp [fourierLTISSM, hk]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hquad :
      (∑ j : Fin (3 * p), (fourierLTISSM π).U c j *
        (∑ i : Fin (2 * p), (fourierLTISSM π).V j i * ltiSSMState (fourierLTISSM π) (a, b) i) ^ 2) =
      ∑ k : Fin p,
        ((1 / 2 : ℝ) * Real.cos (fourierAngle π k c) * (xk k ^ 2 - yk k ^ 2) +
          Real.sin (fourierAngle π k c) * (xk k * yk k)) := by
    rw [← Equiv.sum_comp (tripleIdxEquiv p), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_three, hV k 0, hV k 1, hV k 2]
    simp only [fourierLTISSM, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    ring
  have hlin :
      (∑ i : Fin (2 * p), (fourierLTISSM π).L c i * ltiSSMState (fourierLTISSM π) (a, b) i) =
      ∑ k : Fin p,
        (-(1 / 2 : ℝ) * Real.cos (fourierAngle π k c) *
            xk ⟨(2 * k.val) % p, Nat.mod_lt _ hp_pos⟩ -
          (1 / 2 : ℝ) * Real.sin (fourierAngle π k c) *
            yk ⟨(2 * k.val) % p, Nat.mod_lt _ hp_pos⟩) := by
    rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
    have hsplit : ∀ j : Fin p,
        (∑ r : Fin 2, (fourierLTISSM π).L c (pairIdxEquiv p (j, r)) *
          ltiSSMState (fourierLTISSM π) (a, b) (pairIdxEquiv p (j, r))) =
        ∑ k : Fin p,
          (if (2 * k.val) % p = j.val then
            -(1 / 2 : ℝ) * Real.cos (fourierAngle π k c) * xk j -
              (1 / 2 : ℝ) * Real.sin (fourierAngle π k c) * yk j
          else 0) := by
      intro j
      rw [Fin.sum_univ_two, hst0, hst1]
      simp only [fourierLTISSM, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hmod : (2 * k.val) % p = j.val
      · simp [hmod]; ring
      · simp [hmod]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    let k2 : Fin p := ⟨(2 * k.val) % p, Nat.mod_lt _ hp_pos⟩
    have hpt : ∀ j : Fin p,
        (if (2 * k.val) % p = j.val then
          -(1 / 2 : ℝ) * Real.cos (fourierAngle π k c) * xk j -
            (1 / 2 : ℝ) * Real.sin (fourierAngle π k c) * yk j
        else 0) =
        if j = k2 then
          -(1 / 2 : ℝ) * Real.cos (fourierAngle π k c) * xk k2 -
            (1 / 2 : ℝ) * Real.sin (fourierAngle π k c) * yk k2
        else 0 := by
      intro j
      by_cases hj : j = k2
      · subst hj; simp [k2]
      · have hne : (2 * k.val) % p ≠ j.val := fun hv => hj (Fin.ext hv.symm)
        simp [hj, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  unfold ltiSSMLogits
  rw [hquad, hlin, ← Finset.sum_add_distrib]
  have hcombine : ∀ k : Fin p,
      ((1 / 2 : ℝ) * Real.cos (fourierAngle π k c) * (xk k ^ 2 - yk k ^ 2) +
        Real.sin (fourierAngle π k c) * (xk k * yk k)) +
      (-(1 / 2 : ℝ) * Real.cos (fourierAngle π k c) *
          xk ⟨(2 * k.val) % p, Nat.mod_lt _ hp_pos⟩ -
        (1 / 2 : ℝ) * Real.sin (fourierAngle π k c) *
          yk ⟨(2 * k.val) % p, Nat.mod_lt _ hp_pos⟩) =
      Real.cos (fourierAngle π k a + fourierAngle π k b - fourierAngle π k c) := by
    intro k
    dsimp only [xk, yk]
    rw [← cos_two_mul_fourierAngle π k a, ← cos_two_mul_fourierAngle π k b,
      ← sin_two_mul_fourierAngle π k a, ← sin_two_mul_fourierAngle π k b,
      Real.cos_two_mul', Real.cos_two_mul', Real.sin_two_mul, Real.sin_two_mul,
      Real.cos_sub, Real.cos_add, Real.sin_add]
    ring
  simp_rw [hcombine]
  exact sum_cos_fourierAngle_sub π a b c

/-- **Exact Classification of LTI Additive-State SSM.** -/
theorem ltiSSM_exact_relabelTarget (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    ltiSSMLogits (fourierLTISSM π) (a, b) (relabelTarget π (a, b)) = (p : ℝ) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      ltiSSMLogits (fourierLTISSM π) (a, b) c = 0) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      ltiSSMLogits (fourierLTISSM π) (a, b) c <
        ltiSSMLogits (fourierLTISSM π) (a, b) (relabelTarget π (a, b))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  refine ⟨?_, ?_, ?_⟩
  · rw [ltiSSM_exact_logits]; simp
  · intro c hc; rw [ltiSSM_exact_logits]; simp [hc]
  · intro c hc; rw [ltiSSM_exact_logits, ltiSSM_exact_logits]; simp [hc, hp_pos]

/-! ### 3C. SSM Compute `CostVector` & State-Dimension Capacity Lower Bound -/

/-- Multi-resource `CostVector` of a block-diagonal (`2 × 2` blocks) `SelectiveSSM p d_s`:
`2 * d_s * p` block-transition parameters (`4 * (d_s / 2) * p`), `d_s` initial state params,
`p * d_s` unembedding params (total `3 * p * d_s + d_s`), `2 * (4 * d_s) + 2 * p * d_s` FLOPs
for 2 recurrent steps + linear readout, latency `3` (2 recurrent steps + readout). -/
def selectiveSSMCost (p d_s : ℕ) : CostVector :=
  CostVector.dense (3 * p * d_s + d_s : ℕ) (8 * d_s + 2 * p * d_s : ℕ)
    (3 * p * d_s + 2 * d_s : ℕ) (3 : ℕ) 0

/-- Multi-resource `CostVector` of diagonal `LTISSM p d_s m`:
`s0` (`d_s`), `A_diag` (`d_s`), `B` (`p * d_s`), `V` (`m * d_s`), `U` (`p * m`), `L` (`p * d_s`). -/
def ltiSSMCost (p d_s m : ℕ) : CostVector :=
  CostVector.dense
    (2 * d_s + 2 * p * d_s + m * d_s + p * m : ℕ)
    (4 * d_s + 2 * m * d_s + m + 2 * p * m + 2 * p * d_s : ℕ)
    (3 * d_s + 2 * p * d_s + m * d_s + p * m + m : ℕ)
    (3 : ℕ) 0

/-- Exact `O(p²)` parameter & FLOP scaling of `fourierSelectiveSSM` (`6 p² + 2 p`) and
`fourierLTISSM` (`13 p² + 4 p`). -/
theorem ssm_cost (π : Equiv.Perm (ZMod p)) :
    (selectiveSSMCost p (2 * p)).params = ((6 * p * p + 2 * p : ℕ) : ℝ≥0∞) ∧
    (ltiSSMCost p (2 * p) (3 * p)).params = ((13 * p * p + 4 * p : ℕ) : ℝ≥0∞) ∧
    (selectiveSSMCost p (2 * p)).totalFlops = ((4 * p * p + 16 * p : ℕ) : ℝ≥0∞) ∧
    selectiveSSMLogits (fourierSelectiveSSM π) (π 0, π 0) (π 0) = (p : ℝ) ∧
    ltiSSMLogits (fourierLTISSM π) (π 0, π 0) (π 0) = (p : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold selectiveSSMCost CostVector.dense; dsimp only; congr 1; ring
  · unfold ltiSSMCost CostVector.dense; dsimp only; congr 1; ring
  · unfold selectiveSSMCost CostVector.dense; dsimp only; congr 1; ring
  · rw [selectiveSSM_exact_logits, relabelTarget_zero_left]; simp
  · rw [ltiSSM_exact_logits, relabelTarget_zero_left]; simp

/-- **Selective SSM State-Dimension Capacity Lower Bound (`p ≤ d_s`):** any `SelectiveSSM p d_s`
with linear readout producing exact indicator logits `if c = relabelTarget π (a, b) then α else β`
(`α ≠ β`, `α + ((p : ℝ) - 1) * β ≠ 0`, in particular exact one-hot `β = 0, α ≠ 0`) MUST have
recurrent state dimension `d_s ≥ p`. -/
theorem ssm_state_dim_lower_bound {d_s : ℕ} (π : Equiv.Perm (ZMod p))
    (θ : SelectiveSSM p d_s) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((p : ℝ) - 1) * β ≠ 0)
    (hexact : ∀ a b c : ZMod p,
      selectiveSSMLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else β) :
    p ≤ d_s :=
  linear_readout_width_lower_bound π θ.U (selectiveSSMState θ) α β hne hsum hexact

end SSMSection

/-! ## Section 4: Compositional Stage-2 Modular Folding (`foldModHead`) & Cross-Architecture Summary -/

section CompositionalFoldingSection

open Spec TorchLean OpenTheory.Objects.Architecture OpenTheory.Objects.Architecture.Arch OpenTheory.Objects.Architecture.Properties

/-- Task-2 relabelled composed modular folding target (reusing canonical
`Assumptions.Instances.ModArith.relabelFoldedTarget` & `foldMod`):
`relabelFoldTarget p q π_in π_out (a, b) = π_out (((π_in.symm a + π_in.symm b) mod p) mod q)`. -/
abbrev relabelFoldTarget (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (x : ZMod p × ZMod p) : ZMod q :=
  relabelFoldedTarget (p := p) (qMod := q) π_in π_out x

theorem relabelFoldTarget_eq (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) :
    relabelFoldTarget p q π_in π_out (a, b) =
      π_out (foldMod p q (π_in.symm a + π_in.symm b)) := rfl

/-- Sparse 1-hot linear folding projection matrix `ZMod q → ZMod p → ℝ`: column `s` has a single
`1` in row `y = π_out (foldMod p q (π_in.symm s))` and `0` elsewhere. -/
def foldModMatrix (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    ZMod q → ZMod p → ℝ :=
  fun y s => if y = π_out (foldMod p q (π_in.symm s)) then 1 else 0

/-- Linear Stage-2 folding head applying `foldModMatrix` to a `ZMod p` logit vector. -/
def foldModHead (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (z : ZMod p → ℝ) (y : ZMod q) : ℝ :=
  ∑ s : ZMod p, foldModMatrix p q π_in π_out y s * z s

/-- **Exact Sparsity of `foldModMatrix`:** out of `p * q` entries, exactly `p` entries are nonzero
(one per column `s : ZMod p`), yielding `O(p)` sparse forward FLOPs. -/
theorem foldModMatrix_nnz (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    (Finset.univ.filter fun pair : ZMod q × ZMod p =>
      foldModMatrix p q π_in π_out pair.1 pair.2 ≠ 0).card = p := by
  have hcard : (Finset.univ : Finset (ZMod p)).card = p := by
    rw [Finset.card_univ, ZMod.card]
  refine Eq.trans ?_ hcard
  refine Finset.card_bij
    (fun (pair : ZMod q × ZMod p) _ => pair.2) ?_ ?_ ?_
  · intro pair _; exact Finset.mem_univ pair.2
  · intro p1 hp1 p2 hp2 hEq
    rw [Finset.mem_filter] at hp1 hp2
    have h1 : p1.1 = π_out (foldMod p q (π_in.symm p1.2)) := by
      by_contra hne
      exact hp1.2 (by simp [foldModMatrix, hne])
    have h2 : p2.1 = π_out (foldMod p q (π_in.symm p2.2)) := by
      by_contra hne
      exact hp2.2 (by simp [foldModMatrix, hne])
    exact Prod.ext (by rw [h1, h2, hEq]) hEq
  · intro s _
    refine ⟨(π_out (foldMod p q (π_in.symm s)), s), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [foldModMatrix]⟩

/-- Multi-resource `CostVector` of `foldModHead`: `p * q` dense matrix params, `p` sparse FLOPs
(exact 1-hot column accumulation), depth/latency `1`. -/
def foldModHeadCost (p q : ℕ) : CostVector :=
  CostVector.dense (p * q : ℕ) (p : ℕ) (p * q + q : ℕ) (1 : ℕ) 0

/-- Multi-resource `CostVector` of a flat lookup table storing `p² * q` logit entries over
`(ZMod p × ZMod p) → (ZMod q → ℝ)`. -/
def flatLookupCost (p q : ℕ) : CostVector :=
  CostVector.dense (p * p * q : ℕ) (1 : ℕ) (p * p * q : ℕ) (1 : ℕ) 0

/-- **General Compositional Architecture Theorem (`compose_exact_logits_with_foldMod`):**
ANY Stage-1 backbone `ZMod p × ZMod p → ZMod p → ℝ` (MLP, Transformer, or SSM) that produces exact
scaled one-hot logits `if s = relabelTarget π_in (a, b) then α else 0` on `ZMod p`, when composed
with `foldModHead p q π_in π_out`, produces exact scaled one-hot logits
`if y = relabelFoldTarget p q π_in π_out (a, b) then α else 0` on `ZMod q`. -/
theorem compose_exact_logits_with_foldMod {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (backbone : ZMod p × ZMod p → ZMod p → ℝ) (α : ℝ)
    (hback : ∀ a b s : ZMod p, backbone (a, b) s =
      if s = relabelTarget π_in (a, b) then α else 0) :
    ∀ a b : ZMod p, ∀ y : ZMod q,
      foldModHead p q π_in π_out (backbone (a, b)) y =
        if y = relabelFoldTarget p q π_in π_out (a, b) then α else 0 := by
  intro a b y
  unfold foldModHead
  have hpt : ∀ s : ZMod p,
      foldModMatrix p q π_in π_out y s * backbone (a, b) s =
        if s = relabelTarget π_in (a, b) then
          foldModMatrix p q π_in π_out y (relabelTarget π_in (a, b)) * α
        else 0 := by
    intro s
    rw [hback a b s]
    by_cases hs : s = relabelTarget π_in (a, b)
    · subst hs; simp
    · simp [hs]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold foldModMatrix relabelFoldTarget relabelFoldedTarget foldedTarget addTarget relabelTarget
  simp only [Equiv.symm_apply_apply]
  split_ifs <;> simp

/-- Strict argmax zero-error classification corollary of `compose_exact_logits_with_foldMod` for any
positive margin `0 < α`. -/
theorem compose_exact_argmax_with_foldMod {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (backbone : ZMod p × ZMod p → ZMod p → ℝ) (α : ℝ) (hα : 0 < α)
    (hback : ∀ a b s : ZMod p, backbone (a, b) s =
      if s = relabelTarget π_in (a, b) then α else 0)
    (a b : ZMod p) :
    foldModHead p q π_in π_out (backbone (a, b)) (relabelFoldTarget p q π_in π_out (a, b)) = α ∧
    (∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a, b) →
      foldModHead p q π_in π_out (backbone (a, b)) y = 0) ∧
    (∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a, b) →
      foldModHead p q π_in π_out (backbone (a, b)) y <
        foldModHead p q π_in π_out (backbone (a, b))
          (relabelFoldTarget p q π_in π_out (a, b))) := by
  have hcomp := compose_exact_logits_with_foldMod π_in π_out backbone α hback
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp]; simp
  · intro y hy; rw [hcomp]; simp [hy]
  · intro y hy; rw [hcomp, hcomp]; simp [hy, hα]

/-- White-box 2-stage `Objects.Architecture.RepFactorization` exposing the exact Stage-1
`ZMod p` intermediate representation before Stage-2 `foldModHead` projection to `ZMod q`. -/
def composedFoldRepFactorization {Θ : Type*} (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (stage1 : Θ → ZMod p × ZMod p → ZMod p → ℝ) :
    RepFactorization Θ (ZMod p × ZMod p) (ZMod p → ℝ) (ZMod q → ℝ)
      (fun θ x => foldModHead p q π_in π_out (stage1 θ x)) where
  featureMap := stage1
  head _ z := foldModHead p q π_in π_out z
  factor_eq _ _ := rfl

/-! ### Grammar `Arch.seq` Composition for `DeepReLUMLP` + `foldModHead` -/

/-- TorchLean `LinearSpec ℝ p q` realization of `foldModMatrix p q π_in π_out` (bias `0`). -/
def foldModLinearSpec (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    LinearSpec ℝ p q where
  weights := OpenTheory.Objects.Architecture.Torch.matrix (Matrix.of fun (y : Fin q) (s : Fin p) =>
    foldModMatrix p q π_in π_out ((zmodEquivFin q).symm y) ((zmodEquivFin p).symm s))
  bias := OpenTheory.Objects.Architecture.Torch.vector (fun _ => 0)

/-- Composed `Models.Grammar.Arch` term sequentially composing `deepReluMlpHead (L - 1) m p` with
a Stage-2 linear folding head `Ops.linear p q` via `Arch.seq`. -/
def deepReluMlpFoldArch (L m p q : ℕ) :
    Arch ((repPs [[m, m], [m]] (L - 1) ++ [[p, m], [p]]) ++ [[q, p], [q]]) [[m]] [[q]] :=
  Arch.seq (deepReluMlpHead (L - 1) m p) (Ops.linear p q)

/-- Parameter pack sequentially pairing `constructDeepReLUMLP L m π_in` with `foldModLinearSpec`. -/
def deepReluMlpFoldPack {p q : ℕ} [NeZero p] [NeZero q] (L m : ℕ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    TensorPack ℝ ((repPs [[m, m], [m]] (L - 1) ++ [[p, m], [p]]) ++ [[q, p], [q]]) :=
  (constructDeepReLUMLP L m π_in).toPack.append
    (linearPack (foldModLinearSpec p q π_in π_out))

/-- **Grammar `Arch.seq` Compositional Expressivity & `PiecewiseAffine` Preservation:**
composing `constructDeepReLUMLP L m π_in` with `foldModLinearSpec p q π_in π_out` via `Arch.seq`
computes exact one-hot logits for `relabelFoldTarget p q π_in π_out` AND preserves both `Continuous`
and `Grammar.Properties.IsPiecewiseAffine`. -/
theorem deepReLUMLP_foldMod_grammar_exact {p q L m : ℕ} [NeZero p] [NeZero q]
    (hL : 2 ≤ L) (hm : 2 * p ≤ m)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    (∀ a b : ZMod p, ∀ y : ZMod q,
      Tensor.getScalar
          ((deepReluMlpFoldArch L m p q).apply (deepReluMlpFoldPack L m π_in π_out)
            (oneHotPairTensor m (a, b)))
          (zmodEquivFin q y) =
        if y = relabelFoldTarget p q π_in π_out (a, b) then (1 : ℝ) else 0) ∧
    Continuous ((deepReluMlpFoldArch L m p q).apply (deepReluMlpFoldPack L m π_in π_out)) ∧
    IsPiecewiseAffine ((deepReluMlpFoldArch L m p q).apply (deepReluMlpFoldPack L m π_in π_out)) := by
  let θ := constructDeepReLUMLP L m π_in
  let foldL := foldModLinearSpec p q π_in π_out
  have hfun : (deepReluMlpFoldArch L m p q).apply (deepReluMlpFoldPack L m π_in π_out) =
      linearSpec foldL ∘ θ.evalTensor := by
    funext x
    exact apply_seq_append (deepReluMlpHead (L - 1) m p) (Ops.linear p q)
      θ.toPack (linearPack foldL) x
  refine ⟨?_, ?_, ?_⟩
  · intro a b y
    rw [hfun, Function.comp_apply, OpenTheory.Objects.Architecture.Torch.affine_coordinate]
    simp only [foldL, foldModLinearSpec, get2_torchMatrix, getScalar_torchVector, Matrix.of_apply,
      add_zero, Equiv.symm_apply_apply]
    have hrew :
        (∑ s : Fin p,
          foldModMatrix p q π_in π_out y ((zmodEquivFin p).symm s) *
            Tensor.getScalar (θ.evalTensor (oneHotPairTensor m (a, b))) s) =
        foldModHead p q π_in π_out (deepReLULogits θ (a, b)) y := by
      unfold foldModHead deepReLULogits
      rw [← Equiv.sum_comp (zmodEquivFin p).symm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Equiv.apply_symm_apply]
    rw [hrew]
    refine compose_exact_logits_with_foldMod π_in π_out (deepReLULogits θ) 1 ?_ a b y
    intro a' b' s'
    simpa [oneHot] using deepReLUMLP_exact_logits hL hm π_in a' b' s'
  · rw [hfun]
    exact (OpenTheory.Objects.Architecture.Torch.affine_lipschitz foldL).continuous.comp
      (deepReLUMLP_piecewiseAffine_and_continuous θ).1
  · rw [hfun]
    exact isPiecewiseAffine_comp (linearSpec_isPiecewiseAffine foldL)
      (deepReLUMLP_piecewiseAffine_and_continuous θ).2

/-! ### Instant Cross-Architecture Task-2 Corollaries (MLP, Transformer, Selective SSM, LTI SSM) -/

/-- Exact Task-2 modular folding via `QuadMLP` (`m = 4 * p`) composed with `foldModHead`. -/
theorem quadMLP_foldMod_exact {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b)) y =
      if y = relabelFoldTarget p q π_in π_out (a, b) then (p : ℝ) else 0 :=
  compose_exact_logits_with_foldMod π_in π_out (quadLogits (fourierQuadMLP π_in)) (p : ℝ)
    (quadMLP_exact_logits π_in) a b y

/-- Exact Task-2 modular folding via `OneLayerAttention` (`d = 2 * p`, `H = 2 * p`) + `foldModHead`. -/
theorem oneLayerAttn_foldMod_exact {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (attnLogits (fourierOneLayerAttn π_in) (a, b)) y =
      if y = relabelFoldTarget p q π_in π_out (a, b) then (p : ℝ) else 0 :=
  compose_exact_logits_with_foldMod π_in π_out (attnLogits (fourierOneLayerAttn π_in)) (p : ℝ)
    (transformer_exact_logits π_in) a b y

/-- Exact Task-2 modular folding via `DepthLTransformer` (`L ≥ 1`, `d ≥ 2 * p`) + `foldModHead`. -/
theorem depthLTransformer_foldMod_exact {p q L d : ℕ} [NeZero p] [NeZero q]
    (hL : 1 ≤ L) (hd : 2 * p ≤ d)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (depthLTransformerLogits (fourierDepthLTransformer L d π_in) (a, b)) y =
      if y = relabelFoldTarget p q π_in π_out (a, b) then (p : ℝ) else 0 :=
  compose_exact_logits_with_foldMod π_in π_out
    (depthLTransformerLogits (fourierDepthLTransformer L d π_in)) (p : ℝ)
    (depthL_transformer_exact_logits hL hd π_in) a b y

/-- Exact Task-2 modular folding via `SelectiveSSM` (`d_s = 2 * p`, zero nonlinearities) + `foldModHead`. -/
theorem selectiveSSM_foldMod_exact {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (selectiveSSMLogits (fourierSelectiveSSM π_in) (a, b)) y =
      if y = relabelFoldTarget p q π_in π_out (a, b) then (p : ℝ) else 0 :=
  compose_exact_logits_with_foldMod π_in π_out (selectiveSSMLogits (fourierSelectiveSSM π_in)) (p : ℝ)
    (selectiveSSM_exact_logits π_in) a b y

/-- Exact Task-2 modular folding via `LTISSM` (`A = I`, `d_s = 2 * p`) + `foldModHead`. -/
theorem ltiSSM_foldMod_exact {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) (y : ZMod q) :
    foldModHead p q π_in π_out (ltiSSMLogits (fourierLTISSM π_in) (a, b)) y =
      if y = relabelFoldTarget p q π_in π_out (a, b) then (p : ℝ) else 0 :=
  compose_exact_logits_with_foldMod π_in π_out (ltiSSMLogits (fourierLTISSM π_in)) (p : ℝ)
    (ltiSSM_exact_logits π_in) a b y

/-! ### Compositional Modularity vs. Flat Lookup Parameter Bound -/

/-- **Compositional Modularity vs. Flat Lookup Bound:**
1. **Shared-backbone marginal transfer:** adding a Stage-2 folding head onto a shared `ZMod p`
   backbone costs exact factor `p` fewer parameters than a flat `p² * q` lookup table for EVERY
   `p ≥ 2, q ≥ 1`.
2. **Full 2-stage modular parameter separation (`O(p² + p q)` vs `p² q`):** for `q < p`, every
   composed architecture family (`SelectiveSSM`, `QuadMLP`, `LTISSM`, `OneLayerAttention`) strictly
   beats the flat `p² * q` lookup table once `q` exceeds its small constant threshold. -/
theorem compositional_vs_flat_param_bound {p q : ℕ} [NeZero p] [NeZero q]
    (hp : 2 ≤ p) (hq : 1 ≤ q)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    ((foldModHeadCost p q).params * (p : ℝ≥0∞) = (flatLookupCost p q).params) ∧
    ((foldModHeadCost p q).params < (flatLookupCost p q).params) ∧
    (8 ≤ q → q < p →
      (selectiveSSMCost p (2 * p) + foldModHeadCost p q).params < (flatLookupCost p q).params) ∧
    (13 ≤ q → q < p →
      (quadMLPCost p (4 * p) + foldModHeadCost p q).params <
        (flatLookupCost p q).params) ∧
    (15 ≤ q → q < p →
      (ltiSSMCost p (2 * p) (3 * p) + foldModHeadCost p q).params < (flatLookupCost p q).params) ∧
    (30 ≤ q → q < p →
      (oneLayerAttnCost p (2 * p) (2 * p) 2 1 + foldModHeadCost p q).params <
        (flatLookupCost p q).params) ∧
    ((Finset.univ.filter fun pair : ZMod q × ZMod p =>
      foldModMatrix p q π_in π_out pair.1 pair.2 ≠ 0).card = p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, foldModMatrix_nnz p q π_in π_out⟩
  · unfold foldModHeadCost flatLookupCost CostVector.dense
    dsimp only
    rw [← Nat.cast_mul]
    congr 1
    ring
  · unfold foldModHeadCost flatLookupCost CostVector.dense
    dsimp only
    have hlt : p * q < p * p * q := by
      calc p * q = 1 * (p * q) := (one_mul _).symm
        _ < p * (p * q) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
        _ = p * p * q := by ring
    exact_mod_cast hlt
  · intro hq8 hqp
    show ((3 * p * (2 * p) + 2 * p : ℕ) : ℝ≥0∞) + ((p * q : ℕ) : ℝ≥0∞) < ((p * p * q : ℕ) : ℝ≥0∞)
    rw [← Nat.cast_add]
    exact_mod_cast (show 3 * p * (2 * p) + 2 * p + p * q < p * p * q by nlinarith)
  · intro hq13 hqp
    show ((3 * p * (4 * p) : ℕ) : ℝ≥0∞) + ((p * q : ℕ) : ℝ≥0∞) < ((p * p * q : ℕ) : ℝ≥0∞)
    rw [← Nat.cast_add]
    exact_mod_cast (show 3 * p * (4 * p) + p * q < p * p * q by nlinarith)
  · intro hq15 hqp
    show ((2 * (2 * p) + 2 * p * (2 * p) + 3 * p * (2 * p) + p * (3 * p) : ℕ) : ℝ≥0∞) +
        ((p * q : ℕ) : ℝ≥0∞) < ((p * p * q : ℕ) : ℝ≥0∞)
    rw [← Nat.cast_add]
    exact_mod_cast
      (show 2 * (2 * p) + 2 * p * (2 * p) + 3 * p * (2 * p) + p * (3 * p) + p * q < p * p * q by
        nlinarith)
  · intro hq30 hqp
    show ((2 * p * (2 * p) + 2 * (2 * p) + 2 * p * (2 * 2 * (2 * p) + 2 * 1 * (2 * p)) : ℕ) : ℝ≥0∞) +
        ((p * q : ℕ) : ℝ≥0∞) < ((p * p * q : ℕ) : ℝ≥0∞)
    rw [← Nat.cast_add]
    exact_mod_cast
      (show 2 * p * (2 * p) + 2 * (2 * p) + 2 * p * (2 * 2 * (2 * p) + 2 * 1 * (2 * p)) +
          p * q < p * p * q by nlinarith)

/-! ### Cross-Architecture Comparison Summary -/

/-- **Cross-Architecture Expressivity & Parameter-Scaling Summary:** across ALL 5 concrete
architectures spanning MLPs (`QuadMLP`, `DeepReLUMLP`), Transformers (`OneLayerAttention`), and
State-Space Models (`SelectiveSSM`, `LTISSM`), exact indicator logits on `relabelTarget π` are
realized with `O(p²)` parameters for every `p ≥ 1` and every token permutation `π`. -/
theorem arch_family_comparison_summary {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (a b c : ZMod p) :
    (quadLogits (fourierQuadMLP π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
    (deepReLULogits (constructDeepReLUMLP 2 (2 * p) π) (a, b) c =
      oneHot (relabelTarget π (a, b)) c) ∧
    (attnLogits (fourierOneLayerAttn π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
    (selectiveSSMLogits (fourierSelectiveSSM π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
    (ltiSSMLogits (fourierLTISSM π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0) :=
  ⟨quadMLP_exact_logits π a b c,
    deepReLUMLP_exact_logits (le_refl 2) (le_refl (2 * p)) π a b c,
    transformer_exact_logits π a b c,
    selectiveSSM_exact_logits π a b c,
    ltiSSM_exact_logits π a b c⟩

/-- **Cross-Architecture Capacity Lower Bounds Summary:** exact scaled one-hot indicator logits
(`α ≠ 0`) on `relabelTarget π` force linear-algebraic bottleneck dimension `≥ p` uniformly across
`QuadMLP` width `m`, `OneLayerAttention` model dimension `d` and head-value capacity `H * d_v`,
`DepthLTransformer` width `d`, and `SelectiveSSM` recurrent state dimension `d_s`. -/
theorem arch_family_lower_bounds_summary {p m d H d_k d_v L d_s : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) (α : ℝ) (hα : α ≠ 0)
    (qnet : QuadMLP p m)
    (hq : ∀ a b c, quadLogits qnet (a, b) c = if c = relabelTarget π (a, b) then α else 0)
    (anet : OneLayerAttention p d H d_k d_v)
    (ha : ∀ a b c, attnLogits anet (a, b) c = if c = relabelTarget π (a, b) then α else 0)
    (tnet : DepthLTransformer p L d H d_k d_v)
    (ht : ∀ a b c, depthLTransformerLogits tnet (a, b) c = if c = relabelTarget π (a, b) then α else 0)
    (snet : SelectiveSSM p d_s)
    (hs : ∀ a b c, selectiveSSMLogits snet (a, b) c = if c = relabelTarget π (a, b) then α else 0) :
    p ≤ m ∧ p ≤ d ∧ p ≤ H * d_v ∧ p ≤ d_s := by
  have hsum : α + ((p : ℝ) - 1) * 0 ≠ 0 := by simpa using hα
  have h1 : p ≤ m := quadMLP_width_lower_bound π qnet α hα hq
  have h2 := transformer_dim_lower_bound π anet α 0 hα hsum ha
  have h3 : p ≤ d := depthL_transformer_dim_lower_bound π tnet α 0 hα hsum ht
  have h4 : p ≤ d_s := ssm_state_dim_lower_bound π snet α 0 hα hsum hs
  exact ⟨h1, h3, h2.2, h4⟩

end CompositionalFoldingSection


/-! ## Section 5: `Problems.TheoremFamily` & Kernel-Checked `Problems.Dominates` Exports -/

section TheoremFamilies

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- **Theorem Family (ModArith Universal Linear-Readout Width Lower Bound)**: specializes
`Theorems.Approximation.linearReadoutConstantOffTargetFamily` to any relabelled modular addition
target `relabelTarget π` via `Objects.Architecture.RepFactorization`. -/
def modArithLinearReadoutWidthFamily {Θ U T D : Type*} [Zero T] [MeasurableSpace U]
    [MeasurableSpace D]
    (m : ℕ) (π : Equiv.Perm (ZMod p)) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((p : ℝ) - 1) * β ≠ 0) :
    TheoremFamily (Setup (ZMod p × ZMod p) (ZMod p) (ZMod p → ℝ) Θ U T D) where
  region := fun s =>
    HasLinearReadoutFactorization m s.model ∧
    s.world.task = relabelTask π ∧
    ∃ θ : Θ, ∀ a b c : ZMod p, s.model θ (a, b) c = if c = relabelTarget π (a, b) then α else β
  conclusion := fun _ => p ≤ m
  family := .approximation
  signature := ⟨.resourceTradeoff, .valueBound, .deterministic, .lower⟩
  proved := by
    intro s ⟨hfac, htask, θ, hexact⟩
    have hspec : Fintype.card (ZMod p) ≤ m :=
      (linearReadoutConstantOffTargetFamily (Θ := Θ) (U := U) (T := T) (D := D)
        m (relabelTarget π) (relabelTarget_surjective π) α β hne
        (by simpa [ZMod.card] using hsum)).proved s
        ⟨hfac, htask ▸ relabelTask_deterministic π, ⟨θ, funext fun x => funext fun c => hexact x.1 x.2 c⟩⟩
    simpa [ZMod.card] using hspec

/-- **Kernel-checked Dominance**: general `Theorems.Approximation.linearReadoutConstantOffTargetFamily`
dominates `modArithLinearReadoutWidthFamily` on the exact same `Setup` carrier. -/
theorem linearReadoutGeneral_dominates_modArith {Θ U T D : Type*} [Zero T] [MeasurableSpace U]
    [MeasurableSpace D]
    (m : ℕ) (π : Equiv.Perm (ZMod p)) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((p : ℝ) - 1) * β ≠ 0) :
    Dominates
      (linearReadoutConstantOffTargetFamily (Θ := Θ) (U := U) (T := T) (D := D)
        m (relabelTarget π) (relabelTarget_surjective π) α β hne
        (by simpa [ZMod.card] using hsum)).toClaimSpec
      (modArithLinearReadoutWidthFamily (Θ := Θ) (U := U) (T := T) (D := D)
        m π α β hne hsum).toClaimSpec := by
  refine ⟨fun s ⟨hfac, htask, θ, hexact⟩ =>
      ⟨hfac, htask ▸ relabelTask_deterministic π, ⟨θ, funext fun x => funext fun c => hexact x.1 x.2 c⟩⟩,
    fun _ _ h => ?_⟩
  change p ≤ m
  change Fintype.card (ZMod p) ≤ m at h
  simpa [ZMod.card] using h

/-- **Theorem Family (Cross-Architecture `O(p²)` Exact Expressivity over `relabelRegion`)**:
every setup in `Assumptions.Instances.ModArith.relabelRegion` admits exact `O(p²)` realizations
across ALL 5 concrete architectures (`QuadMLP`, `DeepReLUMLP`, `OneLayerAttention`, `SelectiveSSM`,
`LTISSM`). -/
def modArithCrossArchExpressivityFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ (π : Equiv.Perm (ZMod p)),
      s.world.task = relabelTask π ∧
      (∀ a b c : ZMod p,
        quadLogits (fourierQuadMLP π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
      (∀ a b c : ZMod p,
        deepReLULogits (constructDeepReLUMLP 2 (2 * p) π) (a, b) c =
          oneHot (relabelTarget π (a, b)) c) ∧
      (∀ a b c : ZMod p,
        attnLogits (fourierOneLayerAttn π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
      (∀ a b c : ZMod p,
        selectiveSSMLogits (fourierSelectiveSSM π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0) ∧
      (∀ a b c : ZMod p,
        ltiSSMLogits (fourierLTISSM π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0)
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask,
      quadMLP_exact_logits π,
      deepReLUMLP_exact_logits (le_refl 2) (le_refl (2 * p)) π,
      transformer_exact_logits π,
      selectiveSSM_exact_logits π,
      ltiSSM_exact_logits π⟩

/-- **Theorem Family (`QuadMLP` Exact Expressivity over `relabelRegion`)**. -/
def quadMlpExactRelabelFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ (π : Equiv.Perm (ZMod p)),
      s.world.task = relabelTask π ∧
      ∀ a b c : ZMod p,
        quadLogits (fourierQuadMLP π) (a, b) c = if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, quadMLP_exact_logits π⟩

/-- **Theorem Family (`SelectiveSSM` Exact `SO(2)^p` Group Representation over `relabelRegion`)**. -/
def selectiveSSMExactRelabelFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ (π : Equiv.Perm (ZMod p)),
      s.world.task = relabelTask π ∧
      IsGroupRep (fun g : Multiplicative (ZMod p) =>
        blockRotMat π (π (Multiplicative.toAdd g))) ∧
      ∀ a b c : ZMod p,
        selectiveSSMLogits (fourierSelectiveSSM π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .representation
  signature := ⟨.representation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, ssm_blockRotMat_isGroupRep π, selectiveSSM_exact_logits π⟩

/-- **Theorem Family (Depth-`L` Transformer Exact Expressivity over `relabelRegion`)**. -/
def depthLTransformerExactRelabelFamily (O Θ U : Type*) [MeasurableSpace U] (n L d : ℕ)
    (hL : 1 ≤ L) (hd : 2 * p ≤ d) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ (π : Equiv.Perm (ZMod p)),
      s.world.task = relabelTask π ∧
      ∀ a b c : ZMod p,
        depthLTransformerLogits (fourierDepthLTransformer L d π) (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, depthL_transformer_exact_logits hL hd π⟩

/-- **Theorem Family (Compositional Stage-2 Modular Folding over `foldedRegion`)**:
every setup in `Assumptions.Instances.ModArith.foldedRegion` admits exact zero-error 2-stage
realizations across `QuadMLP`, `OneLayerAttention`, `SelectiveSSM`, and `LTISSM` composed with
`foldModHead`. -/
def modArithComposedFoldedFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
      s.world.task = relabelFoldedTask π_in π_out ∧
      (∀ a b : ZMod p, ∀ y : ZMod q,
        foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b)) y =
          if y = relabelFoldTarget p q π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (∀ a b : ZMod p, ∀ y : ZMod q,
        foldModHead p q π_in π_out (attnLogits (fourierOneLayerAttn π_in) (a, b)) y =
          if y = relabelFoldTarget p q π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (∀ a b : ZMod p, ∀ y : ZMod q,
        foldModHead p q π_in π_out (selectiveSSMLogits (fourierSelectiveSSM π_in) (a, b)) y =
          if y = relabelFoldTarget p q π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (∀ a b : ZMod p, ∀ y : ZMod q,
        foldModHead p q π_in π_out (ltiSSMLogits (fourierLTISSM π_in) (a, b)) y =
          if y = relabelFoldTarget p q π_in π_out (a, b) then (p : ℝ) else 0)
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π_in, π_out, htask, _⟩ := hs.2
    exact ⟨π_in, π_out, htask,
      quadMLP_foldMod_exact π_in π_out,
      oneLayerAttn_foldMod_exact π_in π_out,
      selectiveSSM_foldMod_exact π_in π_out,
      ltiSSM_foldMod_exact π_in π_out⟩

/-- **Kernel-checked Dominance**: the unified 5-architecture expressivity family dominates the
`QuadMLP`-only expressivity family over `relabelRegion`. -/
theorem crossArchExpressivity_dominates_quadMlp (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (modArithCrossArchExpressivityFamily (p := p) O Θ U n).toClaimSpec
      (quadMlpExactRelabelFamily (p := p) O Θ U n).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun _ _ ⟨π, htask, hq, _, _, _, _⟩ => ⟨π, htask, hq⟩⟩

end TheoremFamilies

end OpenTheory.Theorems.Instances.ModArith.Architectures
