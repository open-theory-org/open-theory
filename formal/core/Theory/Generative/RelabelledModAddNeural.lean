import Assumptions.Instances.RelabelledModularAddition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Neural expressivity, input encoding & one-hot `π`-gauge equivariance (`M3-B`)

Formalizes the architectural and optimization geometry of relabelled modular addition:

1. **Input encoding separation (`oneHotPair` vs. `valEncoding`):** one-hot encoding maps every
   pair of distinct tokens to squared `L₂` distance `2` and transforms orthogonally under every
   token permutation `π ∈ Equiv.Perm (ZMod p)` (`oneHot_l2Sq_dist`, `oneHot_perm_reindex`),
   whereas integer/scalar encoding `valEncoding` breaks metric invariance under relabelling for
   all `p ≥ 3` (`valEncoding_perm_distorts_metric`).
2. **One-hot `π`-gauge equivariance (`oneHot_perm_equivariance`, `l2NormSq_gaugeAct`,
   `empLoss_gaugeAct`, `mlpGrad_gaugeAct`, `gd_oneHot_gauge_equivariance`,
   `adamW_oneHot_gauge_equivariance`):** permuting token coordinates of a 2-layer one-hot MLP's
   embedding and unembedding weights (`gaugeAct π θ`) conjugates its forward pass to
   `relabelTarget π`, preserves the `L₂` weight-decay norm, preserves both squared one-hot loss
   and softmax cross-entropy loss, matches the genuine calculus partial derivatives
   (`empLoss_hasDerivAt_U`, `empLoss_hasDerivAt_W1`), and commutes identically with every step of
   weight-decayed gradient descent and AdamW.
3. **Width-`2 * p` exact Fourier MLP representation (`fourierMLP`, `fourier_mlp_exact_logits`,
   `fourier_mlp_exact_relabelTarget`):** for every `p ≥ 1` and every `π : Equiv.Perm (ZMod p)`,
   an explicit width-`2 * p` one-hot cosine MLP computes the exact indicator logits
   `if c = relabelTarget π (a, b) then p else 0` across all `p²` inputs via character orthogonality. -/

noncomputable section
open Finset
open scoped Classical

namespace OpenTheory.Generative.RelabelledModAddNeural

open OpenTheory.Assumptions.Instances.RelabelledModularAddition

/-! ## Part 1: One-hot token encoding vs. integer/scalar encoding -/

section Encoding

variable {p : ℕ} [NeZero p]

/-- One-hot vector representation of a token `a : ZMod p`. -/
def oneHot (a : ZMod p) : ZMod p → ℝ :=
  fun i => if i = a then 1 else 0

/-- One-hot encoding of an input token pair `(a, b) : ZMod p × ZMod p`. -/
def oneHotPair (x : ZMod p × ZMod p) : (ZMod p → ℝ) × (ZMod p → ℝ) :=
  (oneHot x.1, oneHot x.2)

/-- Integer/scalar encoding of an input token pair `(a, b) : ZMod p × ZMod p`. -/
def valEncoding (x : ZMod p × ZMod p) : ℝ × ℝ :=
  ((x.1.val : ℝ), (x.2.val : ℝ))

omit [NeZero p] in
/-- Relabelling a token by `π` reindexes its one-hot coordinates orthogonally. -/
theorem oneHot_perm_reindex (π : Equiv.Perm (ZMod p)) (a i : ZMod p) :
    oneHot (π a) (π i) = oneHot a i := by
  unfold oneHot
  by_cases h : i = a
  · subst h; simp
  · have hpi : π i ≠ π a := fun heq => h (π.injective heq)
    simp [h, hpi]

omit [NeZero p] in
theorem oneHot_perm_symm (π : Equiv.Perm (ZMod p)) (a i : ZMod p) :
    oneHot (π a) i = oneHot a (π.symm i) := by
  have h := oneHot_perm_reindex π a (π.symm i)
  rwa [π.apply_symm_apply] at h

/-- Every one-hot token vector has unit squared `L₂` norm. -/
theorem oneHot_l2Sq_norm (a : ZMod p) :
    ∑ i : ZMod p, (oneHot a i) ^ 2 = 1 := by
  have hpt : ∀ i : ZMod p, (oneHot a i) ^ 2 = if i = a then (1 : ℝ) else 0 := by
    intro i
    unfold oneHot
    by_cases h : i = a <;> simp [h]
  simp_rw [hpt]
  simp

/-- Any two distinct tokens are at identical squared `L₂` distance `2` under one-hot encoding,
manifestly invariant under all permutations `π : Equiv.Perm (ZMod p)`. -/
theorem oneHot_l2Sq_dist {a b : ZMod p} (hab : a ≠ b) :
    ∑ i : ZMod p, (oneHot a i - oneHot b i) ^ 2 = 2 := by
  have hpt : ∀ i : ZMod p,
      (oneHot a i - oneHot b i) ^ 2 =
        (if i = a then (1 : ℝ) else 0) + (if i = b then (1 : ℝ) else 0) := by
    intro i
    unfold oneHot
    by_cases ha : i = a
    · subst ha
      simp [hab]
    · by_cases hb : i = b
      · subst hb
        simp [ha]
      · simp [ha, hb]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp
  norm_num

omit [NeZero p] in
/-- By contrast, integer/scalar encoding `valEncoding` is NOT metric-invariant under token
relabellings for any `p ≥ 3`: swapping `1` and `2` changes `|val (π 0) - val (π 1)|` from `1` to `2`. -/
theorem valEncoding_perm_distorts_metric (hp : 3 ≤ p) :
    |(valEncoding (Equiv.swap (1 : ZMod p) 2 0, Equiv.swap (1 : ZMod p) 2 0)).1 -
        (valEncoding (Equiv.swap (1 : ZMod p) 2 1, Equiv.swap (1 : ZMod p) 2 0)).1| ≠
      |(valEncoding ((0 : ZMod p), (0 : ZMod p))).1 -
        (valEncoding ((1 : ZMod p), (0 : ZMod p))).1| := by
  let π : Equiv.Perm (ZMod p) := Equiv.swap (1 : ZMod p) 2
  change |(valEncoding (π 0, π 0)).1 - (valEncoding (π 1, π 0)).1| ≠ _
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro h
    have hval := congrArg ZMod.val h
    have h1 : ((1 : ℕ) : ZMod p).val = 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero] at hval
    simp only [Nat.cast_one] at h1
    omega
  have h02 : (0 : ZMod p) ≠ 2 := by
    intro h
    have hval := congrArg ZMod.val h
    have h2 : ((2 : ℕ) : ZMod p).val = 2 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero] at hval
    simp only [Nat.cast_ofNat] at h2
    omega
  have hpi0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne h01 h02
  have hpi1 : π 1 = 2 := Equiv.swap_apply_left 1 2
  have hv0 : ((0 : ZMod p).val : ℝ) = 0 := by rw [ZMod.val_zero]; simp
  have hv1 : ((1 : ZMod p).val : ℝ) = 1 := by
    have h1 : ((1 : ℕ) : ZMod p).val = 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.cast_one] at h1
    exact_mod_cast h1
  have hv2 : ((2 : ZMod p).val : ℝ) = 2 := by
    have h2 : ((2 : ℕ) : ZMod p).val = 2 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.cast_ofNat] at h2
    exact_mod_cast h2
  simp only [valEncoding, hpi0, hpi1, hv0, hv1, hv2]
  norm_num

end Encoding

/-! ## Part 2: One-hot 2-layer MLP, `π`-gauge equivariance, derivatives & GD/AdamW dynamics -/

section GaugeEquivariance

variable {p m : ℕ} [NeZero p]

/-- A 2-layer one-hot neural network on `ZMod p × ZMod p → (ZMod p → ℝ)` of hidden width `m`:
token embeddings `W1, W2`, hidden bias `b`, and unembedding matrix `U`. -/
structure OneHotMLP (p m : ℕ) [NeZero p] where
  W1 : Fin m → ZMod p → ℝ
  W2 : Fin m → ZMod p → ℝ
  b : Fin m → ℝ
  U : ZMod p → Fin m → ℝ

/-- Pre-activation of hidden unit `j` on the one-hot encoded pair `oneHotPair x`. -/
def preAct (θ : OneHotMLP p m) (x : ZMod p × ZMod p) (j : Fin m) : ℝ :=
  (∑ i : ZMod p, θ.W1 j i * oneHot x.1 i) +
    (∑ i : ZMod p, θ.W2 j i * oneHot x.2 i) + θ.b j

/-- Post-activation of hidden unit `j` with activation `σ : ℝ → ℝ`. -/
def hidden (σ : ℝ → ℝ) (θ : OneHotMLP p m) (x : ZMod p × ZMod p) (j : Fin m) : ℝ :=
  σ (preAct θ x j)

/-- Output logits vector `ZMod p → ℝ` of `θ` on input pair `x`. -/
def logits (σ : ℝ → ℝ) (θ : OneHotMLP p m) (x : ZMod p × ZMod p) (c : ZMod p) : ℝ :=
  ∑ j : Fin m, θ.U c j * hidden σ θ x j

theorem preAct_eq (θ : OneHotMLP p m) (a b : ZMod p) (j : Fin m) :
    preAct θ (a, b) j = θ.W1 j a + θ.W2 j b + θ.b j := by
  unfold preAct oneHot
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem hidden_eq (σ : ℝ → ℝ) (θ : OneHotMLP p m) (a b : ZMod p) (j : Fin m) :
    hidden σ θ (a, b) j = σ (θ.W1 j a + θ.W2 j b + θ.b j) := by
  rw [hidden, preAct_eq]

/-- Token-permutation gauge action on `OneHotMLP` parameters: permutes the token columns of
`W1, W2` and the output rows of `U` by `π`. -/
def gaugeAct (π : Equiv.Perm (ZMod p)) (θ : OneHotMLP p m) : OneHotMLP p m where
  W1 := fun j i => θ.W1 j (π.symm i)
  W2 := fun j i => θ.W2 j (π.symm i)
  b := θ.b
  U := fun c j => θ.U (π.symm c) j

theorem gaugeAct_one (θ : OneHotMLP p m) : gaugeAct (1 : Equiv.Perm (ZMod p)) θ = θ := by
  cases θ
  rfl

theorem gaugeAct_mul (π₁ π₂ : Equiv.Perm (ZMod p)) (θ : OneHotMLP p m) :
    gaugeAct (π₁ * π₂) θ = gaugeAct π₁ (gaugeAct π₂ θ) := by
  cases θ
  rfl

/-- **Forward-pass `π`-gauge equivariance (`M3-B`):** acting on the weights by `gaugeAct π`
conjugates the one-hot MLP logits by `π` on both inputs and output classes. -/
theorem oneHot_perm_equivariance (σ : ℝ → ℝ) (π : Equiv.Perm (ZMod p)) (θ : OneHotMLP p m)
    (a b c : ZMod p) :
    logits σ (gaugeAct π θ) (π a, π b) (π c) = logits σ θ (a, b) c := by
  unfold logits
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hidden_eq, hidden_eq]
  simp [gaugeAct]

theorem oneHot_perm_equivariance_symm (σ : ℝ → ℝ) (π : Equiv.Perm (ZMod p)) (θ : OneHotMLP p m)
    (a b c : ZMod p) :
    logits σ (gaugeAct π θ) (a, b) c = logits σ θ (π.symm a, π.symm b) (π.symm c) := by
  have h := oneHot_perm_equivariance σ π θ (π.symm a) (π.symm b) (π.symm c)
  simpa using h

/-- Squared `L₂` norm (weight decay penalty) of all parameters of a `OneHotMLP`. -/
def l2NormSq (θ : OneHotMLP p m) : ℝ :=
  (∑ j : Fin m, ∑ i : ZMod p, (θ.W1 j i) ^ 2) +
  (∑ j : Fin m, ∑ i : ZMod p, (θ.W2 j i) ^ 2) +
  (∑ j : Fin m, (θ.b j) ^ 2) +
  (∑ c : ZMod p, ∑ j : Fin m, (θ.U c j) ^ 2)

/-- **Weight-decay / `L₂`-norm invariance under token relabelling (`M3-B`).** -/
theorem l2NormSq_gaugeAct (π : Equiv.Perm (ZMod p)) (θ : OneHotMLP p m) :
    l2NormSq (gaugeAct π θ) = l2NormSq θ := by
  unfold l2NormSq gaugeAct
  dsimp only
  have h1 : ∀ j : Fin m, ∑ i : ZMod p, (θ.W1 j (π.symm i)) ^ 2 = ∑ i : ZMod p, (θ.W1 j i) ^ 2 :=
    fun j => Equiv.sum_comp π.symm (fun i => (θ.W1 j i) ^ 2)
  have h2 : ∀ j : Fin m, ∑ i : ZMod p, (θ.W2 j (π.symm i)) ^ 2 = ∑ i : ZMod p, (θ.W2 j i) ^ 2 :=
    fun j => Equiv.sum_comp π.symm (fun i => (θ.W2 j i) ^ 2)
  have hU : ∑ c : ZMod p, ∑ j : Fin m, (θ.U (π.symm c) j) ^ 2 =
      ∑ c : ZMod p, ∑ j : Fin m, (θ.U c j) ^ 2 :=
    Equiv.sum_comp π.symm (fun c => ∑ j : Fin m, (θ.U c j) ^ 2)
  simp_rw [h1, h2, hU]

/-- A classification loss `ℓ : (ZMod p → ℝ) → ZMod p → ℝ` is label-permutation invariant if
permuting the logits vector and target class by `π` leaves the loss unchanged. -/
def PermInvariantLoss (ℓ : (ZMod p → ℝ) → ZMod p → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (ZMod p)) (z : ZMod p → ℝ) (y : ZMod p),
    ℓ (fun c => z (π.symm c)) (π y) = ℓ z y

/-- Half squared `L₂` loss against the one-hot label vector. -/
def sqOneHotLoss (z : ZMod p → ℝ) (y : ZMod p) : ℝ :=
  (1 / 2 : ℝ) * ∑ c : ZMod p, (z c - oneHot y c) ^ 2

theorem sqOneHotLoss_permInvariant : PermInvariantLoss (sqOneHotLoss (p := p)) := by
  intro π z y
  unfold sqOneHotLoss
  congr 1
  have hpt : ∀ c : ZMod p, (z (π.symm c) - oneHot (π y) c) ^ 2 =
      (z (π.symm c) - oneHot y (π.symm c)) ^ 2 := by
    intro c
    rw [oneHot_perm_symm]
  simp_rw [hpt]
  exact Equiv.sum_comp π.symm (fun c => (z c - oneHot y c) ^ 2)

/-- Softmax cross-entropy loss `log (∑_c exp (z c)) - z y`. -/
def softmaxCrossEntropyLoss (z : ZMod p → ℝ) (y : ZMod p) : ℝ :=
  Real.log (∑ c : ZMod p, Real.exp (z c)) - z y

theorem softmaxCrossEntropyLoss_permInvariant :
    PermInvariantLoss (softmaxCrossEntropyLoss (p := p)) := by
  intro π z y
  unfold softmaxCrossEntropyLoss
  dsimp only
  rw [Equiv.sum_comp π.symm (fun c => Real.exp (z c)), π.symm_apply_apply]

/-- Relabel all inputs and targets of a finite dataset `S` by `π`. -/
def relabelDataset {n : ℕ} (π : Equiv.Perm (ZMod p))
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) : Fin n → (ZMod p × ZMod p) × ZMod p :=
  fun i => ((π (S i).1.1, π (S i).1.2), π (S i).2)

/-- Empirical average loss of a one-hot MLP on dataset `S`. -/
def empLoss {n : ℕ} (σ : ℝ → ℝ) (ℓ : (ZMod p → ℝ) → ZMod p → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (θ : OneHotMLP p m) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (logits σ θ (S i).1) (S i).2

/-- Empirical loss is invariant under joint `π`-relabelling of the dataset and weights. -/
theorem empLoss_gaugeAct {n : ℕ} (σ : ℝ → ℝ) {ℓ : (ZMod p → ℝ) → ZMod p → ℝ}
    (hℓ : PermInvariantLoss ℓ) (π : Equiv.Perm (ZMod p))
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (θ : OneHotMLP p m) :
    empLoss σ ℓ (relabelDataset π S) (gaugeAct π θ) = empLoss σ ℓ S θ := by
  unfold empLoss relabelDataset
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlog : logits σ (gaugeAct π θ) (π (S i).1.1, π (S i).1.2) =
      fun c => logits σ θ (S i).1 (π.symm c) := by
    funext c
    exact oneHot_perm_equivariance_symm σ π θ (π (S i).1.1) (π (S i).1.2) c |>.trans (by
      simp)
  rw [hlog]
  exact hℓ π (logits σ θ (S i).1) (S i).2

/-- Equivariance condition on the per-logit loss gradient `dℓ z y c = ∂ℓ(z, y)/∂z_c`. -/
def PermEquivariantLossGrad (dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (ZMod p)) (z : ZMod p → ℝ) (y c : ZMod p),
    dℓ (fun c' => z (π.symm c')) (π y) (π c) = dℓ z y c

/-- Exact logit gradient of `sqOneHotLoss`: `z c - oneHot y c`. -/
def sqOneHotLossGrad (z : ZMod p → ℝ) (y c : ZMod p) : ℝ :=
  z c - oneHot y c

omit [NeZero p] in
theorem sqOneHotLossGrad_permEquivariant :
    PermEquivariantLossGrad (sqOneHotLossGrad (p := p)) := by
  intro π z y c
  unfold sqOneHotLossGrad
  dsimp only
  rw [π.symm_apply_apply, oneHot_perm_reindex]

/-- Exact backpropagated empirical-loss gradient with respect to all parameters of `OneHotMLP`. -/
def mlpGrad {n : ℕ} (σ σ' : ℝ → ℝ) (dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (θ : OneHotMLP p m) : OneHotMLP p m where
  W1 := fun j a =>
    (1 / (n : ℝ)) * ∑ i : Fin n,
      (∑ c : ZMod p, dℓ (logits σ θ (S i).1) (S i).2 c * θ.U c j) *
        σ' (preAct θ (S i).1 j) * oneHot (S i).1.1 a
  W2 := fun j b =>
    (1 / (n : ℝ)) * ∑ i : Fin n,
      (∑ c : ZMod p, dℓ (logits σ θ (S i).1) (S i).2 c * θ.U c j) *
        σ' (preAct θ (S i).1 j) * oneHot (S i).1.2 b
  b := fun j =>
    (1 / (n : ℝ)) * ∑ i : Fin n,
      (∑ c : ZMod p, dℓ (logits σ θ (S i).1) (S i).2 c * θ.U c j) *
        σ' (preAct θ (S i).1 j)
  U := fun c j =>
    (1 / (n : ℝ)) * ∑ i : Fin n,
      dℓ (logits σ θ (S i).1) (S i).2 c * hidden σ θ (S i).1 j

/-- **Calculus verification of `mlpGrad` (readout coordinate `U c₀ j₀`):** the `U c₀ j₀` entry of
`mlpGrad` with `sqOneHotLossGrad` is the genuine real derivative of `empLoss σ sqOneHotLoss S`
with respect to `θ.U c₀ j₀`. -/
theorem empLoss_hasDerivAt_U {n : ℕ} (σ σ' : ℝ → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (θ : OneHotMLP p m) (c₀ : ZMod p) (j₀ : Fin m) :
    HasDerivAt
      (fun t : ℝ => empLoss σ sqOneHotLoss S
        { θ with U := fun c j => if c = c₀ ∧ j = j₀ then t else θ.U c j })
      ((mlpGrad σ σ' sqOneHotLossGrad S θ).U c₀ j₀)
      (θ.U c₀ j₀) := by
  let θ_of : ℝ → OneHotMLP p m :=
    fun t => { θ with U := fun c j => if c = c₀ ∧ j = j₀ then t else θ.U c j }
  have hθ_eq : θ_of (θ.U c₀ j₀) = θ := by
    cases θ
    simp only [θ_of, OneHotMLP.mk.injEq, true_and]
    funext c j
    by_cases h : c = c₀ ∧ j = j₀
    · simp [h]
    · simp [h]
  have hhid : ∀ (t : ℝ) (x : ZMod p × ZMod p) (j : Fin m),
      hidden σ (θ_of t) x j = hidden σ θ x j := fun _ _ _ => rfl
  have hlog_deriv : ∀ (x : ZMod p × ZMod p) (c : ZMod p),
      HasDerivAt (fun t : ℝ => logits σ (θ_of t) x c)
        (if c = c₀ then hidden σ θ x j₀ else 0) (θ.U c₀ j₀) := by
    intro x c
    have hfun : (fun t : ℝ => logits σ (θ_of t) x c) =
        fun t : ℝ => ∑ j : Fin m,
          (if c = c₀ ∧ j = j₀ then t else θ.U c j) * hidden σ θ x j := by
      funext t
      unfold logits
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hhid]
    rw [hfun]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun t : ℝ => (if c = c₀ ∧ j = j₀ then t else θ.U c j) * hidden σ θ x j)
          ((if c = c₀ ∧ j = j₀ then (1 : ℝ) else 0) * hidden σ θ x j) (θ.U c₀ j₀) := by
      intro j _
      by_cases h : c = c₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, one_mul]
        simpa using (hasDerivAt_id (θ.U c j)).mul_const (hidden σ θ x j)
      · simp only [h, ↓reduceIte, zero_mul]
        exact hasDerivAt_const (θ.U c₀ j₀) (θ.U c j * hidden σ θ x j)
    have hsum := HasDerivAt.fun_sum hterm
    have hval : (∑ j : Fin m, (if c = c₀ ∧ j = j₀ then (1 : ℝ) else 0) * hidden σ θ x j) =
        if c = c₀ then hidden σ θ x j₀ else 0 := by
      by_cases hc : c = c₀ <;> simp [hc]
    rwa [hval] at hsum
  have hloss_deriv : ∀ (i : Fin n),
      HasDerivAt (fun t : ℝ => sqOneHotLoss (logits σ (θ_of t) (S i).1) (S i).2)
        (sqOneHotLossGrad (logits σ θ (S i).1) (S i).2 c₀ * hidden σ θ (S i).1 j₀)
        (θ.U c₀ j₀) := by
    intro i
    unfold sqOneHotLoss
    have hcterm : ∀ c ∈ (Finset.univ : Finset (ZMod p)),
        HasDerivAt (fun t : ℝ => (logits σ (θ_of t) (S i).1 c - oneHot (S i).2 c) ^ 2)
          (2 * (logits σ θ (S i).1 c - oneHot (S i).2 c) *
            (if c = c₀ then hidden σ θ (S i).1 j₀ else 0)) (θ.U c₀ j₀) := by
      intro c _
      have hsub := (hlog_deriv (S i).1 c).sub_const (oneHot (S i).2 c)
      have hpow := hsub.fun_pow 2
      have hval : logits σ (θ_of (θ.U c₀ j₀)) (S i).1 c = logits σ θ (S i).1 c := by
        rw [hθ_eq]
      rw [hval] at hpow
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hpow
    have hsum := (HasDerivAt.fun_sum hcterm).const_mul (1 / 2 : ℝ)
    have hsimp : (1 / 2 : ℝ) *
        (∑ c : ZMod p, 2 * (logits σ θ (S i).1 c - oneHot (S i).2 c) *
          (if c = c₀ then hidden σ θ (S i).1 j₀ else 0)) =
        sqOneHotLossGrad (logits σ θ (S i).1) (S i).2 c₀ * hidden σ θ (S i).1 j₀ := by
      have hpt : ∀ c : ZMod p,
          2 * (logits σ θ (S i).1 c - oneHot (S i).2 c) *
            (if c = c₀ then hidden σ θ (S i).1 j₀ else 0) =
          if c = c₀ then 2 * (logits σ θ (S i).1 c₀ - oneHot (S i).2 c₀) *
            hidden σ θ (S i).1 j₀ else 0 := by
        intro c
        by_cases hc : c = c₀ <;> simp [hc]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold sqOneHotLossGrad
      ring
    rwa [hsimp] at hsum
  unfold empLoss mlpGrad
  dsimp only
  exact (HasDerivAt.fun_sum (fun i _ => hloss_deriv i)).const_mul (1 / (n : ℝ))

/-- **Calculus verification of `mlpGrad` (embedding coordinate `W1 j₀ a₀`):** when `σ` is
differentiable with derivative `σ'`, the `W1 j₀ a₀` entry of `mlpGrad` is the genuine real
derivative of `empLoss σ sqOneHotLoss S` with respect to `θ.W1 j₀ a₀`. -/
theorem empLoss_hasDerivAt_W1 {n : ℕ} {σ σ' : ℝ → ℝ}
    (hσ : ∀ u : ℝ, HasDerivAt σ (σ' u) u)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (θ : OneHotMLP p m) (j₀ : Fin m) (a₀ : ZMod p) :
    HasDerivAt
      (fun t : ℝ => empLoss σ sqOneHotLoss S
        { θ with W1 := fun j a => if j = j₀ ∧ a = a₀ then t else θ.W1 j a })
      ((mlpGrad σ σ' sqOneHotLossGrad S θ).W1 j₀ a₀)
      (θ.W1 j₀ a₀) := by
  let θ_of : ℝ → OneHotMLP p m :=
    fun t => { θ with W1 := fun j a => if j = j₀ ∧ a = a₀ then t else θ.W1 j a }
  have hθ_eq : θ_of (θ.W1 j₀ a₀) = θ := by
    cases θ
    simp only [θ_of, OneHotMLP.mk.injEq, and_true]
    funext j a
    by_cases h : j = j₀ ∧ a = a₀
    · simp [h]
    · simp [h]
  have hpre_deriv : ∀ (x : ZMod p × ZMod p) (j : Fin m),
      HasDerivAt (fun t : ℝ => preAct (θ_of t) x j)
        (if j = j₀ then oneHot x.1 a₀ else 0) (θ.W1 j₀ a₀) := by
    intro x j
    have hfun : (fun t : ℝ => preAct (θ_of t) x j) =
        fun t : ℝ => (if j = j₀ ∧ x.1 = a₀ then t else θ.W1 j x.1) + θ.W2 j x.2 + θ.b j := by
      funext t
      exact preAct_eq (θ_of t) x.1 x.2 j
    rw [hfun]
    by_cases hj : j = j₀
    · by_cases ha : x.1 = a₀
      · simp only [hj, ha, and_self, ↓reduceIte, oneHot]
        simpa using ((hasDerivAt_id (θ.W1 j₀ a₀)).add_const (θ.W2 j x.2)).add_const (θ.b j)
      · have hne : a₀ ≠ x.1 := Ne.symm ha
        simp only [hj, ha, and_false, ↓reduceIte, oneHot, hne]
        exact hasDerivAt_const (θ.W1 j₀ a₀) (θ.W1 j₀ x.1 + θ.W2 j₀ x.2 + θ.b j₀)
    · simp only [hj, false_and, ↓reduceIte]
      exact hasDerivAt_const (θ.W1 j₀ a₀) (θ.W1 j x.1 + θ.W2 j x.2 + θ.b j)
  have hlog_deriv : ∀ (x : ZMod p × ZMod p) (c : ZMod p),
      HasDerivAt (fun t : ℝ => logits σ (θ_of t) x c)
        (θ.U c j₀ * σ' (preAct θ x j₀) * oneHot x.1 a₀) (θ.W1 j₀ a₀) := by
    intro x c
    unfold logits hidden
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun t : ℝ => (θ_of t).U c j * σ (preAct (θ_of t) x j))
          (θ.U c j * (σ' (preAct θ x j) * (if j = j₀ then oneHot x.1 a₀ else 0)))
          (θ.W1 j₀ a₀) := by
      intro j _
      have hcomp := (hσ (preAct (θ_of (θ.W1 j₀ a₀)) x j)).comp (θ.W1 j₀ a₀) (hpre_deriv x j)
      rw [hθ_eq] at hcomp
      exact hcomp.const_mul (θ.U c j)
    have hsum := HasDerivAt.fun_sum hterm
    have hsimp : (∑ j : Fin m, θ.U c j * (σ' (preAct θ x j) *
        (if j = j₀ then oneHot x.1 a₀ else 0))) =
        θ.U c j₀ * σ' (preAct θ x j₀) * oneHot x.1 a₀ := by
      have hpt : ∀ j : Fin m,
          θ.U c j * (σ' (preAct θ x j) * (if j = j₀ then oneHot x.1 a₀ else 0)) =
            if j = j₀ then θ.U c j₀ * σ' (preAct θ x j₀) * oneHot x.1 a₀ else 0 := by
        intro j
        by_cases hj : j = j₀ <;> simp [hj, mul_assoc]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rwa [hsimp] at hsum
  have hloss_deriv : ∀ (i : Fin n),
      HasDerivAt (fun t : ℝ => sqOneHotLoss (logits σ (θ_of t) (S i).1) (S i).2)
        ((∑ c : ZMod p, sqOneHotLossGrad (logits σ θ (S i).1) (S i).2 c * θ.U c j₀) *
          σ' (preAct θ (S i).1 j₀) * oneHot (S i).1.1 a₀)
        (θ.W1 j₀ a₀) := by
    intro i
    unfold sqOneHotLoss
    have hcterm : ∀ c ∈ (Finset.univ : Finset (ZMod p)),
        HasDerivAt (fun t : ℝ => (logits σ (θ_of t) (S i).1 c - oneHot (S i).2 c) ^ 2)
          (2 * (logits σ θ (S i).1 c - oneHot (S i).2 c) *
            (θ.U c j₀ * σ' (preAct θ (S i).1 j₀) * oneHot (S i).1.1 a₀)) (θ.W1 j₀ a₀) := by
      intro c _
      have hpow := ((hlog_deriv (S i).1 c).sub_const (oneHot (S i).2 c)).fun_pow 2
      have hval : logits σ (θ_of (θ.W1 j₀ a₀)) (S i).1 c = logits σ θ (S i).1 c := by
        rw [hθ_eq]
      rw [hval] at hpow
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hpow
    have hsum := (HasDerivAt.fun_sum hcterm).const_mul (1 / 2 : ℝ)
    have hsimp : (1 / 2 : ℝ) *
        (∑ c : ZMod p, 2 * (logits σ θ (S i).1 c - oneHot (S i).2 c) *
          (θ.U c j₀ * σ' (preAct θ (S i).1 j₀) * oneHot (S i).1.1 a₀)) =
        (∑ c : ZMod p, sqOneHotLossGrad (logits σ θ (S i).1) (S i).2 c * θ.U c j₀) *
          σ' (preAct θ (S i).1 j₀) * oneHot (S i).1.1 a₀ := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold sqOneHotLossGrad
      ring
    rwa [hsimp] at hsum
  unfold empLoss mlpGrad
  dsimp only
  exact (HasDerivAt.fun_sum (fun i _ => hloss_deriv i)).const_mul (1 / (n : ℝ))

/-- **Gradient `π`-gauge equivariance (`M3-B`):** for any permutation-equivariant loss gradient
`dℓ`, the gradient on the relabelled dataset at `gaugeAct π θ` equals `gaugeAct π` applied to the
gradient on the original dataset at `θ`. -/
theorem mlpGrad_gaugeAct {n : ℕ} (σ σ' : ℝ → ℝ) {dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ}
    (hdℓ : PermEquivariantLossGrad dℓ) (π : Equiv.Perm (ZMod p))
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (θ : OneHotMLP p m) :
    mlpGrad σ σ' dℓ (relabelDataset π S) (gaugeAct π θ) =
      gaugeAct π (mlpGrad σ σ' dℓ S θ) := by
  have hpre : ∀ (i : Fin n) (j : Fin m),
      preAct (gaugeAct π θ) (relabelDataset π S i).1 j = preAct θ (S i).1 j := by
    intro i j
    dsimp only [relabelDataset]
    rw [preAct_eq, preAct_eq]
    simp [gaugeAct]
  have hlog : ∀ (i : Fin n),
      logits σ (gaugeAct π θ) (relabelDataset π S i).1 =
        fun c => logits σ θ (S i).1 (π.symm c) := by
    intro i
    funext c
    dsimp only [relabelDataset]
    have h := oneHot_perm_equivariance_symm σ π θ (π (S i).1.1) (π (S i).1.2) c
    simpa using h
  have hdelta : ∀ (i : Fin n) (j : Fin m),
      (∑ c : ZMod p,
        dℓ (logits σ (gaugeAct π θ) (relabelDataset π S i).1) (relabelDataset π S i).2 c *
          (gaugeAct π θ).U c j) =
      ∑ c : ZMod p, dℓ (logits σ θ (S i).1) (S i).2 c * θ.U c j := by
    intro i j
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hlog i]
    dsimp only [relabelDataset, gaugeAct]
    rw [hdℓ π (logits σ θ (S i).1) (S i).2 c, π.symm_apply_apply]
  have hW1 : (mlpGrad σ σ' dℓ (relabelDataset π S) (gaugeAct π θ)).W1 =
      (gaugeAct π (mlpGrad σ σ' dℓ S θ)).W1 := by
    funext j a
    dsimp only [mlpGrad, gaugeAct]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ c : ZMod p, dℓ (logits σ (gaugeAct π θ) (relabelDataset π S i).1)
        (relabelDataset π S i).2 c * (gaugeAct π θ).U c j) *
        σ' (preAct (gaugeAct π θ) (relabelDataset π S i).1 j) *
        oneHot (relabelDataset π S i).1.1 a = _
    rw [hdelta i j, hpre i j]
    dsimp only [relabelDataset]
    rw [oneHot_perm_symm]
  have hW2 : (mlpGrad σ σ' dℓ (relabelDataset π S) (gaugeAct π θ)).W2 =
      (gaugeAct π (mlpGrad σ σ' dℓ S θ)).W2 := by
    funext j b
    dsimp only [mlpGrad, gaugeAct]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ c : ZMod p, dℓ (logits σ (gaugeAct π θ) (relabelDataset π S i).1)
        (relabelDataset π S i).2 c * (gaugeAct π θ).U c j) *
        σ' (preAct (gaugeAct π θ) (relabelDataset π S i).1 j) *
        oneHot (relabelDataset π S i).1.2 b = _
    rw [hdelta i j, hpre i j]
    dsimp only [relabelDataset]
    rw [oneHot_perm_symm]
  have hb : (mlpGrad σ σ' dℓ (relabelDataset π S) (gaugeAct π θ)).b =
      (gaugeAct π (mlpGrad σ σ' dℓ S θ)).b := by
    funext j
    dsimp only [mlpGrad, gaugeAct]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ c : ZMod p, dℓ (logits σ (gaugeAct π θ) (relabelDataset π S i).1)
        (relabelDataset π S i).2 c * (gaugeAct π θ).U c j) *
        σ' (preAct (gaugeAct π θ) (relabelDataset π S i).1 j) = _
    rw [hdelta i j, hpre i j]
  have hU : (mlpGrad σ σ' dℓ (relabelDataset π S) (gaugeAct π θ)).U =
      (gaugeAct π (mlpGrad σ σ' dℓ S θ)).U := by
    funext c j
    dsimp only [mlpGrad, gaugeAct]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change dℓ (logits σ (gaugeAct π θ) (relabelDataset π S i).1) (relabelDataset π S i).2 c *
        hidden σ (gaugeAct π θ) (relabelDataset π S i).1 j = _
    rw [hlog i]
    dsimp only [relabelDataset]
    have hc : dℓ (fun c' => logits σ θ (S i).1 (π.symm c')) (π (S i).2) c =
        dℓ (logits σ θ (S i).1) (S i).2 (π.symm c) := by
      have h := hdℓ π (logits σ θ (S i).1) (S i).2 (π.symm c)
      simpa using h
    rw [hc]
    unfold hidden
    change _ * σ (preAct (gaugeAct π θ) (relabelDataset π S i).1 j) = _
    rw [hpre i j]
  have hext : ∀ (A B : OneHotMLP p m),
      A.W1 = B.W1 → A.W2 = B.W2 → A.b = B.b → A.U = B.U → A = B := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl rfl rfl
    rfl
  exact hext _ _ hW1 hW2 hb hU

/-- Coordinatewise weight-decayed gradient descent update `θ' = (1 - η * wd) * θ - η * g`. -/
def gdStep (η wd : ℝ) (g θ : OneHotMLP p m) : OneHotMLP p m where
  W1 := fun j i => (1 - η * wd) * θ.W1 j i - η * g.W1 j i
  W2 := fun j i => (1 - η * wd) * θ.W2 j i - η * g.W2 j i
  b := fun j => (1 - η * wd) * θ.b j - η * g.b j
  U := fun c j => (1 - η * wd) * θ.U c j - η * g.U c j

theorem gdStep_gaugeAct (η wd : ℝ) (π : Equiv.Perm (ZMod p)) (g θ : OneHotMLP p m) :
    gdStep η wd (gaugeAct π g) (gaugeAct π θ) = gaugeAct π (gdStep η wd g θ) := by
  rfl

/-- `t`-step weight-decayed GD trajectory on dataset `S` from initialization `θ₀`. -/
def gdTrajectory {n : ℕ} (η wd : ℝ) (σ σ' : ℝ → ℝ)
    (dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (θ₀ : OneHotMLP p m) : ℕ → OneHotMLP p m
  | 0 => θ₀
  | t + 1 =>
    let θt := gdTrajectory η wd σ σ' dℓ S θ₀ t
    gdStep η wd (mlpGrad σ σ' dℓ S θt) θt

/-- **Weight-decayed GD `π`-gauge equivariance (`M3-B`):** for every step `t : ℕ`, training on
the `π`-relabelled dataset from `gaugeAct π θ₀` produces the exact gauge-transformed iterate
`gaugeAct π` of training on the original dataset from `θ₀`. -/
theorem gd_oneHot_gauge_equivariance {n : ℕ} (η wd : ℝ) (σ σ' : ℝ → ℝ)
    {dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ} (hdℓ : PermEquivariantLossGrad dℓ)
    (π : Equiv.Perm (ZMod p)) (S : Fin n → (ZMod p × ZMod p) × ZMod p)
    (θ₀ : OneHotMLP p m) (t : ℕ) :
    gdTrajectory η wd σ σ' dℓ (relabelDataset π S) (gaugeAct π θ₀) t =
      gaugeAct π (gdTrajectory η wd σ σ' dℓ S θ₀ t) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [gdTrajectory, ih]
    rw [mlpGrad_gaugeAct σ σ' hdℓ π S (gdTrajectory η wd σ σ' dℓ S θ₀ k), gdStep_gaugeAct]

/-- Optimizer state for AdamW on `OneHotMLP` parameters: weights, first moment `m1`, second
moment `v2`, and step counter `step`. -/
structure AdamWState (p m : ℕ) [NeZero p] where
  params : OneHotMLP p m
  m1 : OneHotMLP p m
  v2 : OneHotMLP p m
  step : ℕ

/-- Gauge action lifted to AdamW optimizer states. -/
def gaugeActAdamW (π : Equiv.Perm (ZMod p)) (st : AdamWState p m) : AdamWState p m where
  params := gaugeAct π st.params
  m1 := gaugeAct π st.m1
  v2 := gaugeAct π st.v2
  step := st.step

/-- Scalar AdamW coordinate update with bias correction at step `t + 1`. -/
def adamWScalarUpdate (η wd β₁ β₂ ε : ℝ) (step : ℕ) (w mVal vVal g : ℝ) : ℝ × ℝ × ℝ :=
  let mNew := β₁ * mVal + (1 - β₁) * g
  let vNew := β₂ * vVal + (1 - β₂) * g ^ 2
  let mHat := mNew / (1 - β₁ ^ (step + 1))
  let vHat := vNew / (1 - β₂ ^ (step + 1))
  let wNew := (1 - η * wd) * w - η * (mHat / (Real.sqrt vHat + ε))
  (wNew, mNew, vNew)

/-- Full coordinatewise AdamW update on `AdamWState p m`. -/
def adamWStep (η wd β₁ β₂ ε : ℝ) (g : OneHotMLP p m) (st : AdamWState p m) : AdamWState p m where
  params :=
    { W1 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W1 j i) (st.m1.W1 j i) (st.v2.W1 j i) (g.W1 j i)).1
      W2 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W2 j i) (st.m1.W2 j i) (st.v2.W2 j i) (g.W2 j i)).1
      b := fun j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.b j) (st.m1.b j) (st.v2.b j) (g.b j)).1
      U := fun c j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.U c j) (st.m1.U c j) (st.v2.U c j) (g.U c j)).1 }
  m1 :=
    { W1 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W1 j i) (st.m1.W1 j i) (st.v2.W1 j i) (g.W1 j i)).2.1
      W2 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W2 j i) (st.m1.W2 j i) (st.v2.W2 j i) (g.W2 j i)).2.1
      b := fun j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.b j) (st.m1.b j) (st.v2.b j) (g.b j)).2.1
      U := fun c j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.U c j) (st.m1.U c j) (st.v2.U c j) (g.U c j)).2.1 }
  v2 :=
    { W1 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W1 j i) (st.m1.W1 j i) (st.v2.W1 j i) (g.W1 j i)).2.2
      W2 := fun j i => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.W2 j i) (st.m1.W2 j i) (st.v2.W2 j i) (g.W2 j i)).2.2
      b := fun j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.b j) (st.m1.b j) (st.v2.b j) (g.b j)).2.2
      U := fun c j => (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params.U c j) (st.m1.U c j) (st.v2.U c j) (g.U c j)).2.2 }
  step := st.step + 1

theorem adamWStep_gaugeAct (η wd β₁ β₂ ε : ℝ) (π : Equiv.Perm (ZMod p))
    (g : OneHotMLP p m) (st : AdamWState p m) :
    adamWStep η wd β₁ β₂ ε (gaugeAct π g) (gaugeActAdamW π st) =
      gaugeActAdamW π (adamWStep η wd β₁ β₂ ε g st) := by
  rfl

/-- `t`-step AdamW trajectory on dataset `S`. -/
def adamWTrajectory {n : ℕ} (η wd β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    (dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ)
    (S : Fin n → (ZMod p × ZMod p) × ZMod p) (st₀ : AdamWState p m) : ℕ → AdamWState p m
  | 0 => st₀
  | t + 1 =>
    let st := adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ S st₀ t
    adamWStep η wd β₁ β₂ ε (mlpGrad σ σ' dℓ S st.params) st

/-- **AdamW `π`-gauge equivariance (`M3-B`):** for every step `t : ℕ`, AdamW training on the
`π`-relabelled dataset from `gaugeActAdamW π st₀` produces the exact gauge-transformed state
`gaugeActAdamW π` of training on the original dataset from `st₀`. -/
theorem adamW_oneHot_gauge_equivariance {n : ℕ} (η wd β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    {dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ} (hdℓ : PermEquivariantLossGrad dℓ)
    (π : Equiv.Perm (ZMod p)) (S : Fin n → (ZMod p × ZMod p) × ZMod p)
    (st₀ : AdamWState p m) (t : ℕ) :
    adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ (relabelDataset π S) (gaugeActAdamW π st₀) t =
      gaugeActAdamW π (adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ S st₀ t) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [adamWTrajectory, ih]
    change adamWStep η wd β₁ β₂ ε
        (mlpGrad σ σ' dℓ (relabelDataset π S)
          (gaugeAct π (adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ S st₀ k).params))
        (gaugeActAdamW π (adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ S st₀ k)) = _
    rw [mlpGrad_gaugeAct σ σ' hdℓ π S (adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ S st₀ k).params,
      adamWStep_gaugeAct]

/-- Corollary: along the entire AdamW trajectory, relabelled predictions match original
predictions identically at every training step `t`. -/
theorem adamW_logits_gauge_equivariance {n : ℕ} (η wd β₁ β₂ ε : ℝ) (σ σ' : ℝ → ℝ)
    {dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ} (hdℓ : PermEquivariantLossGrad dℓ)
    (π : Equiv.Perm (ZMod p)) (S : Fin n → (ZMod p × ZMod p) × ZMod p)
    (st₀ : AdamWState p m) (t : ℕ) (a b c : ZMod p) :
    logits σ (adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ (relabelDataset π S) (gaugeActAdamW π st₀) t).params
        (π a, π b) (π c) =
      logits σ (adamWTrajectory η wd β₁ β₂ ε σ σ' dℓ S st₀ t).params (a, b) c := by
  rw [adamW_oneHot_gauge_equivariance η wd β₁ β₂ ε σ σ' hdℓ π S st₀ t]
  exact oneHot_perm_equivariance σ π _ a b c

end GaugeEquivariance

/-! ## Part 3: Width-`2 * p` exact Fourier MLP representation (`M3-B`) -/

section FourierMLP

variable {p : ℕ} [NeZero p]

/-- Character orthogonality over `ZMod p` in real cosine form:
`∑ k : Fin p, cos (2π k m / p) = if (m : ZMod p) = 0 then p else 0`. -/
theorem sum_cos_zmod_orthogonality (m : ℤ) :
    ∑ k : Fin p, Real.cos (2 * Real.pi * (k.val : ℝ) * (m : ℝ) / (p : ℝ)) =
      if (m : ZMod p) = 0 then (p : ℝ) else 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))
  have hre : ∀ k : ℕ,
      (ζ ^ k).re = Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) / (p : ℝ)) := by
    intro k
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) =
        (((2 * Real.pi * (k : ℝ) * (m : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hsum_re :
      ∑ k : Fin p, Real.cos (2 * Real.pi * (k.val : ℝ) * (m : ℝ) / (p : ℝ)) =
        (∑ k ∈ Finset.range p, ζ ^ k).re := by
    rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => (hre k.val).symm
  rw [hsum_re]
  by_cases hm : (m : ZMod p) = 0
  · simp only [hm, ↓reduceIte]
    have hdvd : (p : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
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
  · simp only [hm, ↓reduceIte]
    have hζ_ne1 : ζ ≠ 1 := by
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
    rw [hsum0, Complex.zero_re]

/-- Explicit width-`2 * p` one-hot cosine MLP representing `relabelTarget π`:
frequency `k = j.val / 2` uses cosine (`b = 0`) on even units and sine (`b = -π/2`) on odd units,
indexed by `π.symm`. -/
def fourierMLP (π : Equiv.Perm (ZMod p)) : OneHotMLP p (2 * p) where
  W1 := fun j a =>
    (2 * Real.pi * ((j.val / 2 : ℕ) : ℝ) / (p : ℝ)) * ((π.symm a).val : ℝ)
  W2 := fun j b =>
    (2 * Real.pi * ((j.val / 2 : ℕ) : ℝ) / (p : ℝ)) * ((π.symm b).val : ℝ)
  b := fun j => if j.val % 2 = 0 then 0 else -(Real.pi / 2)
  U := fun c j =>
    let ω := (2 * Real.pi * ((j.val / 2 : ℕ) : ℝ) / (p : ℝ)) * ((π.symm c).val : ℝ)
    if j.val % 2 = 0 then Real.cos ω else Real.sin ω

/-- `fourierMLP π` is literally the gauge transform of `fourierMLP 1` by `π`. -/
theorem fourierMLP_eq_gaugeAct (π : Equiv.Perm (ZMod p)) :
    fourierMLP π = gaugeAct π (fourierMLP (1 : Equiv.Perm (ZMod p))) := by
  rfl

/-- **Exact logits of `fourierMLP π` (`M3-B`):** for every `π : Equiv.Perm (ZMod p)`, every input
`(a, b) : ZMod p × ZMod p`, and every class `c : ZMod p`, the width-`2 * p` one-hot cosine MLP
computes `p` on the true label `relabelTarget π (a, b)` and `0` on every other token. -/
theorem fourier_mlp_exact_logits (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    logits Real.cos (fourierMLP π) (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  have h1 : ∀ (a₀ b₀ c₀ : ZMod p),
      logits Real.cos (fourierMLP (1 : Equiv.Perm (ZMod p))) (a₀, b₀) c₀ =
        if c₀ = a₀ + b₀ then (p : ℝ) else 0 := by
    intro a₀ b₀ c₀
    unfold logits
    -- Pair unit `2 * k` (cosine) with unit `2 * k + 1` (sine) for each `k : Fin p`.
    let e : Fin p × Fin 2 ≃ Fin (2 * p) :=
      { toFun := fun q => ⟨2 * q.1.val + q.2.val, by omega⟩
        invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
        left_inv := fun ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ => by
          ext <;> dsimp only <;> omega
        right_inv := fun ⟨j, hj⟩ => by
          ext
          dsimp only
          omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hpair : ∀ k : Fin p,
        (∑ r : Fin 2, (fourierMLP (1 : Equiv.Perm (ZMod p))).U c₀ (e (k, r)) *
          hidden Real.cos (fourierMLP (1 : Equiv.Perm (ZMod p))) (a₀, b₀) (e (k, r))) =
          Real.cos (2 * Real.pi * (k.val : ℝ) *
            (((a₀.val : ℤ) + (b₀.val : ℤ) - (c₀.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
      intro k
      rw [Fin.sum_univ_two]
      have hdiv0 : (e (k, 0)).val / 2 = k.val := by dsimp [e]; omega
      have hmod0 : (e (k, 0)).val % 2 = 0 := by dsimp [e]; omega
      have hdiv1 : (e (k, 1)).val / 2 = k.val := by dsimp [e]; omega
      have hmod1 : (e (k, 1)).val % 2 = 1 := by dsimp [e]; omega
      rw [hidden_eq, hidden_eq]
      simp only [fourierMLP, hdiv0, hmod0, hdiv1, hmod1, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, add_zero]
      have hsin : ∀ θ : ℝ, Real.cos (θ + -(Real.pi / 2)) = Real.sin θ := fun θ => by
        rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
      rw [hsin]
      have hcos_sub := Real.cos_sub
        ((2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (a₀.val : ℝ) +
          (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (b₀.val : ℝ))
        ((2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (c₀.val : ℝ))
      have harg_eq :
          ((2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (a₀.val : ℝ) +
            (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (b₀.val : ℝ)) -
          (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (c₀.val : ℝ) =
          2 * Real.pi * (k.val : ℝ) *
            (((a₀.val : ℤ) + (b₀.val : ℤ) - (c₀.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
        push_cast
        ring
      rw [← harg_eq, hcos_sub]
      change Real.cos ((2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (c₀.val : ℝ)) *
          Real.cos ((2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (a₀.val : ℝ) +
            (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (b₀.val : ℝ)) +
        Real.sin ((2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (c₀.val : ℝ)) *
          Real.sin ((2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (a₀.val : ℝ) +
            (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (b₀.val : ℝ)) = _
      ring
    simp_rw [hpair]
    rw [sum_cos_zmod_orthogonality ((a₀.val : ℤ) + (b₀.val : ℤ) - (c₀.val : ℤ))]
    have hiff : (((a₀.val : ℤ) + (b₀.val : ℤ) - (c₀.val : ℤ) : ℤ) : ZMod p) = 0 ↔ c₀ = a₀ + b₀ := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero,
        eq_comm]
    simp only [hiff]
  rw [fourierMLP_eq_gaugeAct, oneHot_perm_equivariance_symm, h1]
  have hiff : π.symm c = π.symm a + π.symm b ↔ c = relabelTarget π (a, b) := by
    unfold relabelTarget
    constructor
    · intro h
      calc c = π (π.symm c) := (π.apply_symm_apply c).symm
        _ = π (π.symm a + π.symm b) := by rw [h]
    · intro h
      rw [h, π.symm_apply_apply]
  simp only [hiff]

/-- **Width-`2 * p` exact Fourier MLP representability (`M3-B`):** for every `p ≥ 1` and every
`π : Equiv.Perm (ZMod p)`, `fourierMLP π` achieves exact margin `p` on every input `(a, b)`, so its
unique argmax equals `relabelTarget π (a, b)` globally across `ZMod p × ZMod p`. -/
theorem fourier_mlp_exact_relabelTarget (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    logits Real.cos (fourierMLP π) (a, b) (relabelTarget π (a, b)) = (p : ℝ) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      logits Real.cos (fourierMLP π) (a, b) c = 0) ∧
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      logits Real.cos (fourierMLP π) (a, b) c <
        logits Real.cos (fourierMLP π) (a, b) (relabelTarget π (a, b))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  refine ⟨?_, ?_, ?_⟩
  · rw [fourier_mlp_exact_logits]
    simp
  · intro c hc
    rw [fourier_mlp_exact_logits]
    simp [hc]
  · intro c hc
    rw [fourier_mlp_exact_logits, fourier_mlp_exact_logits]
    simp [hc, hp_pos]

/-- Normalized width-`2 * p` Fourier MLP (`U` scaled by `1 / p`) achieves exact zero squared
one-hot loss on every input `(a, b) ∈ ZMod p × ZMod p`. -/
def normalizedFourierMLP (π : Equiv.Perm (ZMod p)) : OneHotMLP p (2 * p) :=
  { fourierMLP π with U := fun c j => (1 / (p : ℝ)) * (fourierMLP π).U c j }

theorem normalizedFourierMLP_exact_oneHot (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    logits Real.cos (normalizedFourierMLP π) (a, b) c = oneHot (relabelTarget π (a, b)) c := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hscale : logits Real.cos (normalizedFourierMLP π) (a, b) c =
      (1 / (p : ℝ)) * logits Real.cos (fourierMLP π) (a, b) c := by
    unfold logits normalizedFourierMLP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [mul_assoc]
    rfl
  rw [hscale, fourier_mlp_exact_logits]
  unfold oneHot
  by_cases h : c = relabelTarget π (a, b)
  · simp [h, hp_ne]
  · simp [h]

theorem normalizedFourierMLP_zero_sqOneHotLoss (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    sqOneHotLoss (logits Real.cos (normalizedFourierMLP π) (a, b)) (relabelTarget π (a, b)) = 0 := by
  unfold sqOneHotLoss
  have hpt : ∀ c : ZMod p,
      (logits Real.cos (normalizedFourierMLP π) (a, b) c -
        oneHot (relabelTarget π (a, b)) c) ^ 2 = 0 := by
    intro c
    rw [normalizedFourierMLP_exact_oneHot, sub_self, zero_pow (by norm_num)]
  simp_rw [hpt]
  simp

end FourierMLP

end OpenTheory.Generative.RelabelledModAddNeural
