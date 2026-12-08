import Foundations.LinearAlgebra.Frobenius
import Objects.Protocol
import Objects.Setup
import Objects.Derived
import Objects.Architecture.Sequence
import Assumptions.Lattice
import Assumptions.Joint
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Generalization.StabilityTransfer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Prod

/-! # End-to-End Gradient Descent Learning In-Context Linear Regression via Linear Self-Attention

Layer 5 (`Theorems.Optimization.ICLLinearAttentionGD`) grounds OpenTheory's end-to-end theory of
zero-initialized gradient descent training 1-layer Linear Self-Attention on In-Context Linear
Regression directly onto Layer 1–5 primitives (`Foundations.LinearAlgebra.Frobenius`,
`Objects.Protocol.World.MetaICL`, `Objects.Setup.{CoupledSetup,FamilySetup}`,
`Objects.Architecture.Sequence.SeqArch`, `Assumptions.Joint.UniformReplaceOneStable`,
`Theorems.Generalization.StabilityTransfer`, and `Problems.{Taxonomy,Guarantees,Dominance}`):

1. **1-Layer Linear Self-Attention (`Foundations.LinearAlgebra.Frobenius`, `SeqArch`, `World.MetaICL`):**
   * Reuses `Foundations.LinearAlgebra.{vecDot,frobInner,frobNormSq,frobInner_sq_le,updateEntry}`
     with ZERO local duplication.
   * Embeds 1-layer Linear Self-Attention into length-polymorphic `Objects.Architecture.SeqArch`
     (`linAttnSeqArch`, proved strictly causal via `linAttnSeqArch_isStrictlyCausal` and matching
     `linAttnPred` on length-`(N + 1)` prompts).
   * Instantiates `Objects.Protocol.World.MetaICL` (`linearRegressionMetaICL`) and composes with
     `Objects.CoupledSetup` (`linearRegressionCoupledSetup`) for replace-one meta-task stability.
2. **Exact Closed-Form ICL Population MSE & Bayes-Optimal 1-Step GD Predictor:**
   * Genuine Bochner integral evaluation `iclPopMSE_eq_quadLoss`, exact completion of squares &
     unique minimizer `W* = (N / (N + d + κ₄ - 2 + σ²)) • I_d` (Gaussian kurtosis `κ₄ = 3`
     specialization `W* = (N / (N + d + 1 + σ²)) • I_d`), and 1-step in-context GD equivalence.
3. **Exact `HasDerivAt` Gradients, Zero-Init Multi-Step GD Convergence & `FamilySetup` Scaling Law:**
   * Coordinatewise `HasDerivAt` gradients for both `W` and coupled `(P, Q)` factorization,
     exact geometric convergence from `W₀ = 0`, explicit step complexity `T(ε)`, and emergent
     `O(d (d + κ₄ - 2 + σ²) / N)` scaling law (`Filter.Tendsto` + `Objects.FamilySetup ℕ`).
4. **General Measurable-Space Finite-`B` Empirical Ridge GD & `StabilityTransfer` Excess-Risk Bound:**
   * Upgrades §4 from `[Fintype Z]` to **arbitrary `[MeasurableSpace Z]`** using
     `Theorems.Generalization.StabilityTransfer.uniformStability_expected_genGap_le_general` and
     `Assumptions.Joint.UniformReplaceOneStable`, deriving measurability of the exact ridge
     minimizer `empRidgeMinimizer` automatically as the pointwise GD limit (`measurable_of_tendsto_metrizable`)!
   * Recovers the `[Fintype Z]` bound as a dominated specialization (`iclGeneralMeasurable_dominates_fintype`).
5. **Concrete Non-Vacuous Measure & Numerical Witnesses + First-Class `TheoremFamily`/`Dominates`:**
   * Rademacher (`κ₄ = 1`) and 6-point Gauss-Hermite (`κ₄ = 3`) exact probability spaces +
     `d = 4, N = 16, σ² = 0, η = 1/4, T = 6` numerical witness + `TheoremFamily` & `Dominates` edges. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Matrix TorchLean Spec
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.Joint
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.StabilityTransfer
open scoped BigOperators Classical ENNReal Topology

namespace OpenTheory.Theorems.Optimization.ICLLinearAttentionGD

/-! ## Section 1: 1-Layer Linear Self-Attention Model (`Frobenius`, `SeqArch`, `World.MetaICL`) -/

section ModelAndContext

/-- Convenience specialization of `Foundations.LinearAlgebra.frobNormSq_matrix_one` to `Fin d`. -/
theorem frobNormSq_one {d : ℕ} :
    frobNormSq ((1 : Matrix (Fin d) (Fin d) ℝ) : Fin d → Fin d → ℝ) = (d : ℝ) := by
  simpa [Fintype.card_fin] using frobNormSq_matrix_one (m := Fin d)

/-- Convenience specialization of `Foundations.LinearAlgebra.frobInner_sq_le` to `Matrix`. -/
theorem frobInner_cauchy_schwarz {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (frobInner (A : Fin d → Fin d → ℝ) (B : Fin d → Fin d → ℝ)) ^ 2 ≤
      frobNormSq (A : Fin d → Fin d → ℝ) * frobNormSq (B : Fin d → Fin d → ℝ) :=
  frobInner_sq_le A B

/-- In-context empirical covariance-target summary `g(X, y) = (1 / N) ∑_i y_i • x_i`. -/
def iclContextSummary {d N : ℕ} (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) : Fin d → ℝ :=
  fun b => (1 / (N : ℝ)) * ∑ i : Fin N, y i * X i b

/-- 1-Layer **Linear Self-Attention** predictor parameterized by `W : Matrix (Fin d) (Fin d) ℝ`:
`f_W(X, y, x_q) = ⟪W *ᵥ ((1 / N) ∑_i y_i • x_i), x_q⟫`. -/
def linAttnPred {d N : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) (xq : Fin d → ℝ) : ℝ :=
  ∑ a : Fin d, (∑ b : Fin d, W a b * iclContextSummary X y b) * xq a

/-- Coupled `(P, Q)` value/query-key factorized 1-layer Linear Self-Attention predictor. -/
def linAttnPQPred {d N : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) (xq : Fin d → ℝ) : ℝ :=
  ∑ a : Fin d, (∑ k : Fin d, P a k * (∑ b : Fin d, Q k b * iclContextSummary X y b)) * xq a

/-- Exact equivalence between the coupled `(P, Q)` factorization and merged `W = P * Q`. -/
theorem linAttnPQPred_eq_linAttnPred {d N : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) (xq : Fin d → ℝ) :
    linAttnPQPred P Q X y xq = linAttnPred (P * Q) X y xq := by
  unfold linAttnPQPred linAttnPred
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

/-- Rank-1 prompt feature matrix `Φ(X, y, x_q)_{a, b} = x_q(a) * g(X, y)(b)`. -/
def promptFeatureMatrix {d N : ℕ} (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) (xq : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => xq a * iclContextSummary X y b

/-- Linear self-attention is exact Frobenius inner product with `promptFeatureMatrix`:
`linAttnPred W X y xq = frobInner W (promptFeatureMatrix X y xq)`. -/
theorem linAttnPred_eq_frobInner {d N : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) (xq : Fin d → ℝ) :
    linAttnPred W X y xq = frobInner W (promptFeatureMatrix X y xq) := by
  unfold linAttnPred frobInner promptFeatureMatrix
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by simp [Matrix.of_apply]; ring

/-- In-context empirical MSE `(1 / (2 N)) ∑_i (⟪w, x_i⟫ - y_i)²` of a linear hypothesis `w`. -/
def inContextEmpLoss {d N : ℕ} (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) (w : Fin d → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (vecDot w (X i) - y i) ^ 2

/-- One step of in-context gradient descent from `w_init = 0` on `inContextEmpLoss` with step size
`α` evaluates to `w_1 = α • g(X, y)`. -/
def oneStepInContextGD {d N : ℕ} (α : ℝ) (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) : Fin d → ℝ :=
  fun b => α * iclContextSummary X y b

/-- Exact calculus verification: the negative gradient of `inContextEmpLoss X y` at `w = 0` is
precisely `iclContextSummary X y`, and scalar-diagonal Linear Self-Attention `W = α • 1` implements
exact 1-step in-context gradient descent from `w_init = 0`! -/
theorem scalar_linAttn_eq_oneStepInContextGD {d N : ℕ} (α : ℝ)
    (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) (xq : Fin d → ℝ) :
    linAttnPred (α • (1 : Matrix (Fin d) (Fin d) ℝ)) X y xq =
      vecDot (oneStepInContextGD α X y) xq ∧
    (∀ b₀ : Fin d,
      HasDerivAt
        (fun s : ℝ => inContextEmpLoss X y (fun b => if b = b₀ then s else 0))
        (-iclContextSummary X y b₀) 0) := by
  refine ⟨?_, ?_⟩
  · unfold linAttnPred vecDot oneStepInContextGD
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have hpt : ∀ b : Fin d,
        (α • (1 : Matrix (Fin d) (Fin d) ℝ)) a b * iclContextSummary X y b =
          if b = a then α * iclContextSummary X y a else 0 := by
      intro b
      by_cases h : b = a
      · subst h; simp
      · have h' : a ≠ b := Ne.symm h
        simp [h, h']
    simp_rw [hpt]
    simp
  · intro b₀
    have hdot : ∀ (i : Fin N) (s : ℝ),
        vecDot (fun b => if b = b₀ then s else 0) (X i) = s * X i b₀ := by
      intro i s
      unfold vecDot
      have hpt : ∀ b : Fin d, (if b = b₀ then s else 0) * X i b =
          if b = b₀ then s * X i b₀ else 0 := by
        intro b; by_cases h : b = b₀
        · subst h; simp
        · simp [h]
      simp_rw [hpt]
      simp
    have hfun : (fun s : ℝ => inContextEmpLoss X y (fun b => if b = b₀ then s else 0)) =
        fun s => (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (s * X i b₀ - y i) ^ 2 := by
      funext s; unfold inContextEmpLoss; simp_rw [hdot]
    rw [hfun]
    have hterm : ∀ i : Fin N,
        HasDerivAt (fun s : ℝ => (s * X i b₀ - y i) ^ 2) (-2 * (y i * X i b₀)) 0 := by
      intro i
      have h1 : HasDerivAt (fun s : ℝ => s * X i b₀ - y i) (X i b₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X i b₀)).sub_const (y i)
      have h2 := h1.pow 2
      have hval : (2 : ℝ) * (0 * X i b₀ - y i) ^ (2 - 1) * X i b₀ = -2 * (y i * X i b₀) := by ring
      rw [← hval]
      exact h2
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
      (fun i _ => hterm i)
    have hmul := hsum.const_mul (1 / (2 * (N : ℝ)))
    have heq : (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (-2 * (y i * X i b₀)) =
        -iclContextSummary X y b₀ := by
      unfold iclContextSummary
      rw [← Finset.mul_sum]
      by_cases hN : (N : ℝ) = 0
      · simp [hN]
      · field_simp [hN]
    rw [← heq]
    exact hmul

/-- Encode an in-context linear regression prompt `(X, y, x_q)` as a length-`(N + 1)` token
sequence in `Fin (N + 1) → ((Fin d → ℝ) × ℝ)` where positions `0 .. N - 1` hold `(x_i, y_i)` and
position `N` holds `(x_q, 0)`. -/
def encodeICLPrompt {d N : ℕ} (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) (xq : Fin d → ℝ) :
    Fin (N + 1) → (Fin d → ℝ) × ℝ :=
  fun pos =>
    if h : pos.val < N then (X ⟨pos.val, h⟩, y ⟨pos.val, h⟩) else (xq, 0)

/-- Decode a length-`(N + 1)` token sequence back into `(X, y, x_q)` and evaluate `linAttnPred W`. -/
def decodeLinAttn {d N : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (seq : Fin (N + 1) → (Fin d → ℝ) × ℝ) : (Fin d → ℝ) × ℝ :=
  let X : Fin N → Fin d → ℝ := fun i => (seq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).1
  let y : Fin N → ℝ := fun i => (seq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).2
  let xq : Fin d → ℝ := (seq (Fin.last N)).1
  (xq, linAttnPred W X y xq)

theorem decodeLinAttn_encode {d N : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) (xq : Fin d → ℝ) :
    (decodeLinAttn W (encodeICLPrompt X y xq)).2 = linAttnPred W X y xq := by
  unfold decodeLinAttn encodeICLPrompt
  dsimp only [Fin.last]
  have hlt : ∀ i : Fin N, i.val < N := fun i => i.isLt
  simp [hlt]


/-- Length-polymorphic causal 1-layer Linear Self-Attention embedded into
`Objects.Architecture.SeqArch [[d, d]] [d + 1] [d + 1]` (`S2-GAP-3`):
ONE fixed weight matrix `W : Tensor ℝ [d, d]` evaluates causally on arbitrary prompt length `L : ℕ`,
where token `i` encodes `(x_i : Fin d → ℝ, y_i : ℝ)` and position `t` outputs
`(x_t, ⟪W *ᵥ ((1 / t) ∑_{i < t} y_i • x_i), x_t⟫)` (with `0` at `t = 0`). -/
def linAttnSeqArch (d : ℕ) : SeqArch [[d, d]] [d + 1] [d + 1] where
  evalSeq pack _ xs :=
    let Wmat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => get2 pack.head a b
    TorchLean.Tensor.Internal.Rep.ofFn fun idx =>
      let t := idx.1
      let c := idx.2.1
      if hc : c.val < d then
        (TorchLean.Tensor.get xs t).getScalar c
      else if ht : t.val = 0 then
        0
      else
        let X : Fin t.val → Fin d → ℝ := fun i a =>
          (TorchLean.Tensor.get xs ⟨i.val, lt_trans i.isLt t.isLt⟩).getScalar ⟨a.val, by omega⟩
        let y : Fin t.val → ℝ := fun i =>
          (TorchLean.Tensor.get xs ⟨i.val, lt_trans i.isLt t.isLt⟩).getScalar ⟨d, by omega⟩
        let xq : Fin d → ℝ := fun a =>
          (TorchLean.Tensor.get xs t).getScalar ⟨a.val, by omega⟩
        linAttnPred Wmat X y xq

/-- **Kernel-Proved Strict Causality on `Objects.Architecture.SeqArch`**:
`linAttnSeqArch d` is provably strictly causal for every dimension `d`. -/
theorem linAttnSeqArch_isStrictlyCausal (d : ℕ) :
    (linAttnSeqArch d).IsStrictlyCausal := by
  intro pack L x y t hpre
  apply TorchLean.Tensor.Internal.Rep.ext
  intro idx
  rcases idx with ⟨c, ⟨⟩⟩
  change (TorchLean.Tensor.get ((linAttnSeqArch d).evalSeq pack L x) t).getScalar c =
      (TorchLean.Tensor.get ((linAttnSeqArch d).evalSeq pack L y) t).getScalar c
  rw [← get2_eq_getScalar_get, ← get2_eq_getScalar_get, get2_eq_apply, get2_eq_apply]
  simp only [linAttnSeqArch, TorchLean.Tensor.Internal.Rep.get_ofFn]
  split_ifs with hc ht
  · rw [hpre t le_rfl]
  · rfl
  · have hX :
        (fun (i : Fin t.val) (a : Fin d) =>
          (TorchLean.Tensor.get x ⟨i.val, lt_trans i.isLt t.isLt⟩).getScalar ⟨a.val, by omega⟩) =
        (fun (i : Fin t.val) (a : Fin d) =>
          (TorchLean.Tensor.get y ⟨i.val, lt_trans i.isLt t.isLt⟩).getScalar ⟨a.val, by omega⟩) := by
      funext i a
      rw [hpre ⟨i.val, lt_trans i.isLt t.isLt⟩ (le_of_lt i.isLt)]
    have hy :
        (fun i : Fin t.val =>
          (TorchLean.Tensor.get x ⟨i.val, lt_trans i.isLt t.isLt⟩).getScalar ⟨d, by omega⟩) =
        (fun i : Fin t.val =>
          (TorchLean.Tensor.get y ⟨i.val, lt_trans i.isLt t.isLt⟩).getScalar ⟨d, by omega⟩) := by
      funext i
      rw [hpre ⟨i.val, lt_trans i.isLt t.isLt⟩ (le_of_lt i.isLt)]
    have hxq :
        (fun a : Fin d => (TorchLean.Tensor.get x t).getScalar ⟨a.val, by omega⟩) =
        (fun a : Fin d => (TorchLean.Tensor.get y t).getScalar ⟨a.val, by omega⟩) := by
      funext a
      rw [hpre t le_rfl]
    rw [hX, hy, hxq]

/-- Canonical two-level **`Objects.Protocol.World.MetaICL`** instantiation (`S2-GAP-6`) for
in-context linear regression over latent tasks `w : Fin d → ℝ` and token space
`V = (Fin d → ℝ) × ℝ`. -/
def linearRegressionMetaICL (d N : ℕ)
    (μ_w : Measure (Fin d → ℝ))
    (taskPrompt : Kernel (Fin d → ℝ) (Fin (N + 1) → (Fin d → ℝ) × ℝ)) :
    World.MetaICL (Fin d → ℝ) ((Fin d → ℝ) × ℝ) (N + 1) 1 where
  metaTaskLaw := μ_w
  taskPrompt := taskPrompt
  taskNextToken := fun w _ =>
    Kernel.deterministic
      (fun s => ((s ⟨N, by omega⟩).1, vecDot w (s ⟨N, by omega⟩).1))
      ((measurable_fst.comp (measurable_pi_apply _)).prodMk
        (by
          unfold vecDot
          exact Finset.measurable_sum _ fun a _ =>
            Measurable.mul measurable_const
              (measurable_pi_apply a |>.comp (measurable_fst.comp (measurable_pi_apply _)))))

/-- Compose `linearRegressionMetaICL` with `Objects.CoupledSetup` (`World.MetaICL.toCoupledSetup`,
`S2-GAP-6`) for replace-one meta-task stability analysis over `B` meta-training prompts. -/
def linearRegressionCoupledSetup (d N B : ℕ)
    (μ_w : Measure (Fin d → ℝ))
    (taskPrompt : Kernel (Fin d → ℝ) (Fin (N + 1) → (Fin d → ℝ) × ℝ))
    (target : Kernel (Fin (N + 1) → (Fin d → ℝ) × ℝ) ℝ)
    (coupledData : Measure ((Fin B → (Fin (N + 1) → (Fin d → ℝ) × ℝ) × ℝ) ×
      (Fin B → (Fin (N + 1) → (Fin d → ℝ) × ℝ) × ℝ)))
    (hleft : coupledData.map Prod.fst =
      StatLean.StatisticalLearning.sampleLaw
        ((linearRegressionMetaICL d N μ_w taskPrompt).toWorld target).dataLaw B)
    (train : (Fin B → (Fin (N + 1) → (Fin d → ℝ) × ℝ) × ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    CoupledSetup (Fin (N + 1) → (Fin d → ℝ) × ℝ) ℝ ℝ (Matrix (Fin d) (Fin d) ℝ)
      (Matrix (Fin d) (Fin d) ℝ) ℕ
      (Fin B → (Fin (N + 1) → (Fin d → ℝ) × ℝ) × ℝ) Unit :=
  (linearRegressionMetaICL d N μ_w taskPrompt).toCoupledSetup
    target
    (StatLean.StatisticalLearning.sampleLaw
      ((linearRegressionMetaICL d N μ_w taskPrompt).toWorld target).dataLaw B)
    (fun W seq => (decodeLinAttn W seq).2)
    { init := Measure.dirac 0
      stateLaw := fun S t => if t = 0 then Measure.dirac 0 else Measure.dirac (train S)
      stateLaw_zero := fun _ => rfl
      params := id }
    (fun o y => (((o - y) ^ 2 : ℝ) : EReal))
    coupledData
    hleft
    ReplaceOneNeighbor
    (Measure.dirac ())
    (fun _ S => train S)

end ModelAndContext

/-! ## Section 2: Exact Closed-Form ICL Population MSE & Bayes-Optimal 1-Step GD Predictor -/

section PopulationMSE

/-- Structural parameter bundle `(d, N, κ₄, σ²)` for isotropic fourth-moment ICL linear regression:
`d ≥ 1`, `N ≥ 1`, fourth-moment kurtosis `κ₄ ≥ 1` (`κ₄ = 3` for Gaussian, `κ₄ = 1` for Rademacher),
and label noise variance `σ² ≥ 0`. -/
structure ICLRegime where
  d : ℕ
  N : ℕ
  κ₄ : ℝ
  σ₂ : ℝ
  hd : 1 ≤ d
  hN : 1 ≤ N
  hκ : 1 ≤ κ₄
  hσ : 0 ≤ σ₂

/-- Effective quadratic curvature coefficient `c_eff = (N + d + κ₄ - 2 + σ²) / N ≥ 1`. -/
def ICLRegime.cEff (R : ICLRegime) : ℝ :=
  ((R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2 + R.σ₂) / (R.N : ℝ)

/-- Optimal diagonal weight `α* = 1 / c_eff = N / (N + d + κ₄ - 2 + σ²)`. -/
def ICLRegime.alphaStar (R : ICLRegime) : ℝ :=
  (R.N : ℝ) / ((R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2 + R.σ₂)

/-- Bayes-optimal 1-layer Linear Self-Attention matrix `W* = α* • I_d`. -/
def ICLRegime.WStar (R : ICLRegime) : Matrix (Fin R.d) (Fin R.d) ℝ :=
  R.alphaStar • (1 : Matrix (Fin R.d) (Fin R.d) ℝ)

/-- Closed-form population quadratic ICL MSE `c_eff * ‖W‖_F² - 2 * tr(W) + d`. -/
def ICLRegime.quadLoss (R : ICLRegime) (W : Matrix (Fin R.d) (Fin R.d) ℝ) : ℝ :=
  R.cEff * frobNormSq W - 2 * Matrix.trace W + (R.d : ℝ)

/-- Exact minimum population MSE `d * (d + κ₄ - 2 + σ²) / (N + d + κ₄ - 2 + σ²)`. -/
def ICLRegime.optMSE (R : ICLRegime) : ℝ :=
  (R.d : ℝ) * ((R.d : ℝ) + R.κ₄ - 2 + R.σ₂) / ((R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2 + R.σ₂)

theorem ICLRegime.cEff_ge_one (R : ICLRegime) : 1 ≤ R.cEff := by
  unfold ICLRegime.cEff
  have hNpos : (0 : ℝ) < (R.N : ℝ) := Nat.cast_pos.mpr (by have := R.hN; omega)
  have hd1 : (1 : ℝ) ≤ (R.d : ℝ) := by exact_mod_cast R.hd
  rw [one_le_div hNpos]
  linarith [R.hκ, R.hσ]

theorem ICLRegime.cEff_pos (R : ICLRegime) : 0 < R.cEff :=
  lt_of_lt_of_le zero_lt_one R.cEff_ge_one

theorem ICLRegime.denom_pos (R : ICLRegime) :
    0 < (R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2 + R.σ₂ := by
  have hNpos : (0 : ℝ) < (R.N : ℝ) := Nat.cast_pos.mpr (by have := R.hN; omega)
  have hd1 : (1 : ℝ) ≤ (R.d : ℝ) := by exact_mod_cast R.hd
  linarith [R.hκ, R.hσ]

theorem ICLRegime.alphaStar_mul_cEff (R : ICLRegime) : R.alphaStar * R.cEff = 1 := by
  unfold ICLRegime.alphaStar ICLRegime.cEff
  have hNne : (R.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := R.hN; omega)
  have hDne : (R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2 + R.σ₂ ≠ 0 := ne_of_gt R.denom_pos
  field_simp [hNne, hDne]

/-- Exact 4-factor product probability space carrying isotropic `(w, X, ξ, x_q)` for `ICLRegime R`. -/
structure IsotropicICLMeasure (R : ICLRegime) where
  μ_w : Measure (Fin R.d → ℝ)
  μ_X : Measure (Fin R.N → Fin R.d → ℝ)
  μ_ξ : Measure (Fin R.N → ℝ)
  μ_q : Measure (Fin R.d → ℝ)
  prob_w : IsProbabilityMeasure μ_w
  prob_X : IsProbabilityMeasure μ_X
  prob_ξ : IsProbabilityMeasure μ_ξ
  prob_q : IsProbabilityMeasure μ_q
  int_w1 : ∀ c, Integrable (fun w => w c) μ_w
  int_w2 : ∀ c₁ c₂, Integrable (fun w => w c₁ * w c₂) μ_w
  int_q2 : ∀ a₁ a₂, Integrable (fun xq => xq a₁ * xq a₂) μ_q
  int_ξ1 : ∀ i, Integrable (fun ξ => ξ i) μ_ξ
  int_ξ2 : ∀ i₁ i₂, Integrable (fun ξ => ξ i₁ * ξ i₂) μ_ξ
  int_X1 : ∀ i b, Integrable (fun X => X i b) μ_X
  int_X2 : ∀ i b₁ b₂, Integrable (fun X => X i b₁ * X i b₂) μ_X
  int_X3 : ∀ i₁ i₂ b₁ b₂ c, Integrable (fun X => X i₁ b₁ * X i₁ c * X i₂ b₂) μ_X
  int_X4 : ∀ i₁ i₂ b₁ b₂ c₁ c₂,
    Integrable (fun X => X i₁ b₁ * X i₁ c₁ * X i₂ b₂ * X i₂ c₂) μ_X
  cov_w : ∀ c₁ c₂, ∫ w, w c₁ * w c₂ ∂μ_w = if c₁ = c₂ then 1 else 0
  cov_q : ∀ a₁ a₂, ∫ xq, xq a₁ * xq a₂ ∂μ_q = if a₁ = a₂ then 1 else 0
  mean_ξ : ∀ i, ∫ ξ, ξ i ∂μ_ξ = 0
  cov_ξ : ∀ i₁ i₂, ∫ ξ, ξ i₁ * ξ i₂ ∂μ_ξ = if i₁ = i₂ then R.σ₂ else 0
  cov_X : ∀ i b₁ b₂, ∫ X, X i b₁ * X i b₂ ∂μ_X = if b₁ = b₂ then 1 else 0
  fourth_X : ∀ i j b₁ b₂,
    ∫ X, (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂) ∂μ_X =
      if b₁ = b₂ then (if i = j then (R.d : ℝ) - 1 + R.κ₄ else 1) else 0

/-- Joint product probability measure `μ_w ⊗ μ_X ⊗ μ_ξ ⊗ μ_q` for an `IsotropicICLMeasure R`. -/
def IsotropicICLMeasure.jointLaw {R : ICLRegime} (M : IsotropicICLMeasure R) :
    Measure ((Fin R.d → ℝ) × (Fin R.N → Fin R.d → ℝ) × (Fin R.N → ℝ) × (Fin R.d → ℝ)) :=
  M.μ_w.prod (M.μ_X.prod (M.μ_ξ.prod M.μ_q))

/-- Genuine measure-theoretic ICL population MSE `E[(f_W(X, y, x_q) - ⟪w, x_q⟫)²]` defined as the
Bochner integral over `M.jointLaw`. -/
def iclPopMSE {R : ICLRegime} (M : IsotropicICLMeasure R)
    (W : Matrix (Fin R.d) (Fin R.d) ℝ) : ℝ :=
  ∫ z, (linAttnPred W z.2.1 (fun i => vecDot z.1 (z.2.1 i) + z.2.2.1 i) z.2.2.2 -
        vecDot z.1 z.2.2.2) ^ 2 ∂M.jointLaw

private lemma integral_prod4_mul {Ω₁ Ω₂ Ω₃ Ω₄ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [MeasurableSpace Ω₄]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (μ₃ : Measure Ω₃) (μ₄ : Measure Ω₄)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄]
    (f₁ : Ω₁ → ℝ) (f₂ : Ω₂ → ℝ) (f₃ : Ω₃ → ℝ) (f₄ : Ω₄ → ℝ) :
    ∫ z, f₁ z.1 * f₂ z.2.1 * f₃ z.2.2.1 * f₄ z.2.2.2 ∂(μ₁.prod (μ₂.prod (μ₃.prod μ₄))) =
      (∫ x, f₁ x ∂μ₁) * (∫ x, f₂ x ∂μ₂) * (∫ x, f₃ x ∂μ₃) * (∫ x, f₄ x ∂μ₄) := by
  have hrewrite :
      (fun z : Ω₁ × Ω₂ × Ω₃ × Ω₄ => f₁ z.1 * f₂ z.2.1 * f₃ z.2.2.1 * f₄ z.2.2.2) =
        fun z => f₁ z.1 * (f₂ z.2.1 * (f₃ z.2.2.1 * f₄ z.2.2.2)) := by
    funext z; ring
  rw [hrewrite, MeasureTheory.integral_prod_mul (μ := μ₁) (ν := μ₂.prod (μ₃.prod μ₄)) f₁
    (fun z => f₂ z.1 * (f₃ z.2.1 * f₄ z.2.2)),
    MeasureTheory.integral_prod_mul (μ := μ₂) (ν := μ₃.prod μ₄) f₂ (fun z => f₃ z.1 * f₄ z.2),
    MeasureTheory.integral_prod_mul (μ := μ₃) (ν := μ₄) f₃ f₄]
  ring

private lemma integrable_prod4_mul {Ω₁ Ω₂ Ω₃ Ω₄ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [MeasurableSpace Ω₄]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (μ₃ : Measure Ω₃) (μ₄ : Measure Ω₄)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄]
    {f₁ : Ω₁ → ℝ} {f₂ : Ω₂ → ℝ} {f₃ : Ω₃ → ℝ} {f₄ : Ω₄ → ℝ}
    (h₁ : Integrable f₁ μ₁) (h₂ : Integrable f₂ μ₂)
    (h₃ : Integrable f₃ μ₃) (h₄ : Integrable f₄ μ₄) :
    Integrable (fun z : Ω₁ × Ω₂ × Ω₃ × Ω₄ => f₁ z.1 * f₂ z.2.1 * f₃ z.2.2.1 * f₄ z.2.2.2)
      (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) := by
  have h34 : Integrable (fun z : Ω₃ × Ω₄ => f₃ z.1 * f₄ z.2) (μ₃.prod μ₄) :=
    h₃.mul_prod h₄
  have h234 : Integrable (fun z : Ω₂ × Ω₃ × Ω₄ => f₂ z.1 * (f₃ z.2.1 * f₄ z.2.2))
      (μ₂.prod (μ₃.prod μ₄)) :=
    h₂.mul_prod h34
  have h1234 : Integrable (fun z : Ω₁ × Ω₂ × Ω₃ × Ω₄ =>
      f₁ z.1 * (f₂ z.2.1 * (f₃ z.2.2.1 * f₄ z.2.2.2))) (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) :=
    h₁.mul_prod h234
  refine h1234.congr (Filter.Eventually.of_forall fun z => by ring)

/-- **Theorem 2A (Exact Closed-Form ICL Population MSE):**
For ANY `IsotropicICLMeasure R` (covering Gaussian `κ₄ = 3`, Rademacher `κ₄ = 1`, and arbitrary
isotropic 4th-moment covariate laws) and ANY weight matrix `W : Matrix (Fin R.d) (Fin R.d) ℝ`:
`iclPopMSE M W = ((N + d + κ₄ - 2 + σ²) / N) * frobNormSq W - 2 * Matrix.trace W + d`. -/
theorem iclPopMSE_eq_quadLoss {R : ICLRegime} (M : IsotropicICLMeasure R)
    (W : Matrix (Fin R.d) (Fin R.d) ℝ) :
    iclPopMSE M W = R.quadLoss W := by
  let _ := M.prob_w
  let _ := M.prob_X
  let _ := M.prob_ξ
  let _ := M.prob_q
  have hNne : (R.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := R.hN; omega)
  let Emat : (Fin R.N → Fin R.d → ℝ) → Fin R.d → Fin R.d → ℝ := fun X a c =>
    (∑ b : Fin R.d, W a b * ((1 / (R.N : ℝ)) * ∑ i : Fin R.N, X i c * X i b)) -
      (if a = c then 1 else 0)
  let Cmat : (Fin R.N → Fin R.d → ℝ) → Fin R.d → Fin R.N → ℝ := fun X a i =>
    (1 / (R.N : ℝ)) * ∑ b : Fin R.d, W a b * X i b
  -- Step 1: Pointwise algebraic decomposition into Signal² + 2 * Signal * Noise + Noise²
  have hpoint : ∀ z : (Fin R.d → ℝ) × (Fin R.N → Fin R.d → ℝ) × (Fin R.N → ℝ) × (Fin R.d → ℝ),
      (linAttnPred W z.2.1 (fun i => vecDot z.1 (z.2.1 i) + z.2.2.1 i) z.2.2.2 -
        vecDot z.1 z.2.2.2) ^ 2 =
      (∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ c₂ : Fin R.d,
        (z.1 c₁ * z.1 c₂) * (Emat z.2.1 a₁ c₁ * Emat z.2.1 a₂ c₂) * (1 : ℝ) *
          (z.2.2.2 a₁ * z.2.2.2 a₂)) +
      (2 * ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ i₂ : Fin R.N,
        (z.1 c₁) * (Emat z.2.1 a₁ c₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₂) *
          (z.2.2.2 a₁ * z.2.2.2 a₂)) +
      (∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ i₁ : Fin R.N, ∑ i₂ : Fin R.N,
        (1 : ℝ) * (Cmat z.2.1 a₁ i₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₁ * z.2.2.1 i₂) *
          (z.2.2.2 a₁ * z.2.2.2 a₂)) := by
    rintro ⟨w, X, ξ, xq⟩
    have hres : ∀ a : Fin R.d,
        (∑ b : Fin R.d, W a b * iclContextSummary X (fun i => vecDot w (X i) + ξ i) b) - w a =
        (∑ c : Fin R.d, Emat X a c * w c) + (∑ i : Fin R.N, Cmat X a i * ξ i) := by
      intro a
      unfold iclContextSummary vecDot Emat Cmat
      have hsplit :
          (∑ b : Fin R.d, W a b * ((1 / (R.N : ℝ)) *
              ∑ i : Fin R.N, ((∑ c : Fin R.d, w c * X i c) + ξ i) * X i b)) =
          (∑ c : Fin R.d, (∑ b : Fin R.d, W a b * ((1 / (R.N : ℝ)) *
              ∑ i : Fin R.N, X i c * X i b)) * w c) +
          (∑ i : Fin R.N, ((1 / (R.N : ℝ)) * ∑ b : Fin R.d, W a b * X i b) * ξ i) := by
        have hinner : ∀ b : Fin R.d,
            W a b * ((1 / (R.N : ℝ)) * ∑ i : Fin R.N, ((∑ c : Fin R.d, w c * X i c) + ξ i) * X i b) =
            (∑ c : Fin R.d, (W a b * ((1 / (R.N : ℝ)) * ∑ i : Fin R.N, X i c * X i b)) * w c) +
            (∑ i : Fin R.N, ((1 / (R.N : ℝ)) * (W a b * X i b)) * ξ i) := by
          intro b
          have h1 : (∑ i : Fin R.N, ((∑ c : Fin R.d, w c * X i c) + ξ i) * X i b) =
              (∑ c : Fin R.d, (∑ i : Fin R.N, X i c * X i b) * w c) +
              (∑ i : Fin R.N, X i b * ξ i) := by
            have hpt : ∀ i : Fin R.N,
                ((∑ c : Fin R.d, w c * X i c) + ξ i) * X i b =
                (∑ c : Fin R.d, (X i c * X i b) * w c) + X i b * ξ i := by
              intro i; rw [add_mul, Finset.sum_mul]
              congr 1
              · refine Finset.sum_congr rfl fun c _ => by ring
              · ring
            simp_rw [hpt, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
          rw [h1, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun c _ => by ring
          · refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hinner, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hwa : w a = ∑ c : Fin R.d, (if a = c then (1 : ℝ) else 0) * w c := by
        have hpt : ∀ c : Fin R.d, (if a = c then (1 : ℝ) else 0) * w c =
            if c = a then w a else 0 := by
          intro c; by_cases h : c = a
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [hpt]; simp
      rw [hsplit]
      have hsub : (∑ c : Fin R.d, ((∑ b : Fin R.d, W a b * ((1 / (R.N : ℝ)) *
            ∑ i : Fin R.N, X i c * X i b)) - (if a = c then 1 else 0)) * w c) =
          (∑ c : Fin R.d, (∑ b : Fin R.d, W a b * ((1 / (R.N : ℝ)) *
            ∑ i : Fin R.N, X i c * X i b)) * w c) - w a := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← hwa]
      linarith
    have hdiff : linAttnPred W X (fun i => vecDot w (X i) + ξ i) xq - vecDot w xq =
        (∑ a : Fin R.d, (∑ c : Fin R.d, Emat X a c * w c) * xq a) +
        (∑ a : Fin R.d, (∑ i : Fin R.N, Cmat X a i * ξ i) * xq a) := by
      unfold linAttnPred vecDot
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ a : Fin R.d,
          (∑ b : Fin R.d, W a b * iclContextSummary X (fun i => vecDot w (X i) + ξ i) b) * xq a -
            w a * xq a =
          (∑ c : Fin R.d, Emat X a c * w c) * xq a + (∑ i : Fin R.N, Cmat X a i * ξ i) * xq a := by
        intro a
        rw [← sub_mul, hres a, add_mul]
      calc
        (∑ a : Fin R.d,
            ((∑ b : Fin R.d, W a b * iclContextSummary X (fun i => vecDot w (X i) + ξ i) b) * xq a -
              w a * xq a))
            = ∑ a : Fin R.d,
                ((∑ c : Fin R.d, Emat X a c * w c) * xq a + (∑ i : Fin R.N, Cmat X a i * ξ i) * xq a) :=
              Finset.sum_congr rfl fun a _ => hpt a
        _ = (∑ a : Fin R.d, (∑ c : Fin R.d, Emat X a c * w c) * xq a) +
              (∑ a : Fin R.d, (∑ i : Fin R.N, Cmat X a i * ξ i) * xq a) :=
              Finset.sum_add_distrib
    rw [hdiff]
    set S1 := ∑ a : Fin R.d, (∑ c : Fin R.d, Emat X a c * w c) * xq a
    set S2 := ∑ a : Fin R.d, (∑ i : Fin R.N, Cmat X a i * ξ i) * xq a
    have hsq : (S1 + S2) ^ 2 = S1 * S1 + 2 * (S1 * S2) + S2 * S2 := by ring
    rw [hsq]
    have hS1S1 : S1 * S1 = ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ c₂ : Fin R.d,
        (w c₁ * w c₂) * (Emat X a₁ c₁ * Emat X a₂ c₂) * (1 : ℝ) * (xq a₁ * xq a₂) := by
      dsimp only [S1]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
    have hS1S2 : S1 * S2 = ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ i₂ : Fin R.N,
        w c₁ * (Emat X a₁ c₁ * Cmat X a₂ i₂) * ξ i₂ * (xq a₁ * xq a₂) := by
      dsimp only [S1, S2]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun i₂ _ => by ring
    have hS2S2 : S2 * S2 = ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ i₁ : Fin R.N, ∑ i₂ : Fin R.N,
        (1 : ℝ) * (Cmat X a₁ i₁ * Cmat X a₂ i₂) * (ξ i₁ * ξ i₂) * (xq a₁ * xq a₂) := by
      dsimp only [S2]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by ring
    rw [hS1S1, hS1S2, hS2S2]
  -- Step 2: Integrability of Emat*Emat, Emat*Cmat, Cmat*Cmat on μ_X
  have hint_E : ∀ a c, Integrable (fun X => Emat X a c) M.μ_X := fun a c => by
    unfold Emat
    refine (integrable_finsetSum _ fun b _ => ?_).sub (integrable_const _)
    exact ((integrable_finsetSum _ fun i _ => M.int_X2 i c b).const_mul _).const_mul _
  have hint_C : ∀ a i, Integrable (fun X => Cmat X a i) M.μ_X := fun a i => by
    unfold Cmat
    exact (integrable_finsetSum _ fun b _ => (M.int_X1 i b).const_mul _).const_mul _
  have hint_EE : ∀ a₁ a₂ c₁ c₂, Integrable (fun X => Emat X a₁ c₁ * Emat X a₂ c₂) M.μ_X := by
    intro a₁ a₂ c₁ c₂
    have hexp : (fun X => Emat X a₁ c₁ * Emat X a₂ c₂) = fun X =>
        (∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, ∑ i₁ : Fin R.N, ∑ i₂ : Fin R.N,
          (W a₁ b₁ * W a₂ b₂ / (R.N : ℝ) ^ 2) * (X i₁ b₁ * X i₁ c₁ * X i₂ b₂ * X i₂ c₂)) -
        ((if a₂ = c₂ then (1 : ℝ) else 0) * Emat X a₁ c₁ +
         (if a₁ = c₁ then (1 : ℝ) else 0) * Emat X a₂ c₂ +
         (if a₁ = c₁ then (1 : ℝ) else 0) * (if a₂ = c₂ then (1 : ℝ) else 0)) := by
      funext X
      unfold Emat
      set A₁ := ∑ b : Fin R.d, W a₁ b * ((1 / (R.N : ℝ)) * ∑ i : Fin R.N, X i c₁ * X i b)
      set A₂ := ∑ b : Fin R.d, W a₂ b * ((1 / (R.N : ℝ)) * ∑ i : Fin R.N, X i c₂ * X i b)
      have hA : A₁ * A₂ = ∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, ∑ i₁ : Fin R.N, ∑ i₂ : Fin R.N,
          (W a₁ b₁ * W a₂ b₂ / (R.N : ℝ) ^ 2) * (X i₁ b₁ * X i₁ c₁ * X i₂ b₂ * X i₂ c₂) := by
        dsimp only [A₁, A₂]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        have h1 : W a₁ b₁ * ((1 / (R.N : ℝ)) * ∑ i₁ : Fin R.N, X i₁ c₁ * X i₁ b₁) =
            ∑ i₁ : Fin R.N, (W a₁ b₁ / (R.N : ℝ)) * (X i₁ c₁ * X i₁ b₁) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i₁ _ => by ring
        have h2 : W a₂ b₂ * ((1 / (R.N : ℝ)) * ∑ i₂ : Fin R.N, X i₂ c₂ * X i₂ b₂) =
            ∑ i₂ : Fin R.N, (W a₂ b₂ / (R.N : ℝ)) * (X i₂ c₂ * X i₂ b₂) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ => by ring
        rw [h1, h2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => by ring
      rw [← hA]; ring
    rw [hexp]
    refine (integrable_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ =>
      integrable_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun i₂ _ =>
        (M.int_X4 i₁ i₂ b₁ b₂ c₁ c₂).const_mul _).sub ?_
    exact (((hint_E a₁ c₁).const_mul _).add ((hint_E a₂ c₂).const_mul _)).add (integrable_const _)
  have hint_EC : ∀ a₁ a₂ c₁ i₂, Integrable (fun X => Emat X a₁ c₁ * Cmat X a₂ i₂) M.μ_X := by
    intro a₁ a₂ c₁ i₂
    have hexp : (fun X => Emat X a₁ c₁ * Cmat X a₂ i₂) = fun X =>
        (∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, ∑ i₁ : Fin R.N,
          (W a₁ b₁ * W a₂ b₂ / (R.N : ℝ) ^ 2) * (X i₁ b₁ * X i₁ c₁ * X i₂ b₂)) -
        (if a₁ = c₁ then (1 : ℝ) else 0) * Cmat X a₂ i₂ := by
      funext X; unfold Emat Cmat
      rw [sub_mul]; congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have h1 : W a₁ b₁ * ((1 / (R.N : ℝ)) * ∑ i₁ : Fin R.N, X i₁ c₁ * X i₁ b₁) =
          ∑ i₁ : Fin R.N, (W a₁ b₁ / (R.N : ℝ)) * (X i₁ c₁ * X i₁ b₁) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i₁ _ => by ring
      have h2 : (1 / (R.N : ℝ)) * ∑ b₂ : Fin R.d, W a₂ b₂ * X i₂ b₂ =
          ∑ b₂ : Fin R.d, (W a₂ b₂ / (R.N : ℝ)) * X i₂ b₂ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => by ring
    rw [hexp]
    exact (integrable_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ =>
      integrable_finsetSum _ fun i₁ _ => (M.int_X3 i₁ i₂ b₁ b₂ c₁).const_mul _).sub
      ((hint_C a₂ i₂).const_mul _)
  have hint_CC : ∀ a₁ a₂ i₁ i₂, Integrable (fun X => Cmat X a₁ i₁ * Cmat X a₂ i₂) M.μ_X := by
    intro a₁ a₂ i₁ i₂
    have hdiag : ∀ (a₁ a₂ : Fin R.d) (i₁ i₂ : Fin R.N),
        Integrable (fun X => Cmat X a₁ i₁ * Cmat X a₂ i₂) M.μ_X := by
      intro a₁ a₂ i₁ i₂
      -- Wait: `i₁ ≠ i₂` uses `int_X2` only when `i₁ = i₂`, so use `int_X4`? No: for `X i₁ b₁ * X i₂ b₂`
      -- we can integrate `X i₁ b₁ * X i₂ b₂`? Wait: `int_X2` only had same `i`, let's check!
      -- Wait: `|X i₁ b₁ * X i₂ b₂| ≤ (1/2) * (X i₁ b₁)² + (1/2) * (X i₂ b₂)²`!
      have hpair : ∀ b₁ b₂, Integrable (fun X => X i₁ b₁ * X i₂ b₂) M.μ_X := by
        intro b₁ b₂
        have hdom : Integrable (fun X => (1 / 2 : ℝ) * (X i₁ b₁ * X i₁ b₁) +
            (1 / 2 : ℝ) * (X i₂ b₂ * X i₂ b₂)) M.μ_X :=
          ((M.int_X2 i₁ b₁ b₁).const_mul _).add ((M.int_X2 i₂ b₂ b₂).const_mul _)
        refine hdom.mono' ((M.int_X1 i₁ b₁).aestronglyMeasurable.mul (M.int_X1 i₂ b₂).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun X => ?_)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (X i₁ b₁ - X i₂ b₂), sq_nonneg (X i₁ b₁ + X i₂ b₂)]
      have hexp : (fun X => Cmat X a₁ i₁ * Cmat X a₂ i₂) = fun X =>
          ∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, (W a₁ b₁ * W a₂ b₂ / (R.N : ℝ) ^ 2) * (X i₁ b₁ * X i₂ b₂) := by
        funext X; unfold Cmat
        rw [mul_mul_mul_comm, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      rw [hexp]
      exact integrable_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ =>
        (hpair b₁ b₂).const_mul _
    exact hdiag a₁ a₂ i₁ i₂
  -- Step 3: Integrate each of the 3 separated sums via `integral_prod4_mul`
  have hint_T1 : Integrable (fun z : (Fin R.d → ℝ) × (Fin R.N → Fin R.d → ℝ) × (Fin R.N → ℝ) × (Fin R.d → ℝ) =>
      ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ c₂ : Fin R.d,
        (z.1 c₁ * z.1 c₂) * (Emat z.2.1 a₁ c₁ * Emat z.2.1 a₂ c₂) * (1 : ℝ) *
          (z.2.2.2 a₁ * z.2.2.2 a₂)) M.jointLaw :=
    integrable_finsetSum _ fun a₁ _ => integrable_finsetSum _ fun a₂ _ =>
      integrable_finsetSum _ fun c₁ _ => integrable_finsetSum _ fun c₂ _ =>
        integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
          (M.int_w2 c₁ c₂) (hint_EE a₁ a₂ c₁ c₂) (integrable_const 1) (M.int_q2 a₁ a₂)
  have hint_T2 : Integrable (fun z : (Fin R.d → ℝ) × (Fin R.N → Fin R.d → ℝ) × (Fin R.N → ℝ) × (Fin R.d → ℝ) =>
      2 * ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ i₂ : Fin R.N,
        (z.1 c₁) * (Emat z.2.1 a₁ c₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₂) *
          (z.2.2.2 a₁ * z.2.2.2 a₂)) M.jointLaw :=
    (integrable_finsetSum _ fun a₁ _ => integrable_finsetSum _ fun a₂ _ =>
      integrable_finsetSum _ fun c₁ _ => integrable_finsetSum _ fun i₂ _ =>
        integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
          (M.int_w1 c₁) (hint_EC a₁ a₂ c₁ i₂) (M.int_ξ1 i₂) (M.int_q2 a₁ a₂)).const_mul 2
  have hint_T3 : Integrable (fun z : (Fin R.d → ℝ) × (Fin R.N → Fin R.d → ℝ) × (Fin R.N → ℝ) × (Fin R.d → ℝ) =>
      ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ i₁ : Fin R.N, ∑ i₂ : Fin R.N,
        (1 : ℝ) * (Cmat z.2.1 a₁ i₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₁ * z.2.2.1 i₂) *
          (z.2.2.2 a₁ * z.2.2.2 a₂)) M.jointLaw :=
    integrable_finsetSum _ fun a₁ _ => integrable_finsetSum _ fun a₂ _ =>
      integrable_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun i₂ _ =>
        integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
          (integrable_const 1) (hint_CC a₁ a₂ i₁ i₂) (M.int_ξ2 i₁ i₂) (M.int_q2 a₁ a₂)
  have hint_T12 : Integrable (fun z : (Fin R.d → ℝ) × (Fin R.N → Fin R.d → ℝ) × (Fin R.N → ℝ) × (Fin R.d → ℝ) =>
      (∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ c₂ : Fin R.d,
        (z.1 c₁ * z.1 c₂) * (Emat z.2.1 a₁ c₁ * Emat z.2.1 a₂ c₂) * (1 : ℝ) *
          (z.2.2.2 a₁ * z.2.2.2 a₂)) +
      (2 * ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ i₂ : Fin R.N,
        (z.1 c₁) * (Emat z.2.1 a₁ c₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₂) *
          (z.2.2.2 a₁ * z.2.2.2 a₂))) M.jointLaw :=
    hint_T1.add hint_T2
  unfold iclPopMSE
  simp_rw [hpoint]
  rw [integral_add hint_T12 hint_T3, integral_add hint_T1 hint_T2]
  -- Evaluate Term 2 (cross term = 0 since E[ξ] = 0)
  have hT2 : ∫ z, 2 * ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ i₂ : Fin R.N,
      (z.1 c₁) * (Emat z.2.1 a₁ c₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₂) *
        (z.2.2.2 a₁ * z.2.2.2 a₂) ∂M.jointLaw = 0 := by
    rw [integral_const_mul]
    have hzero : ∫ z, ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ i₂ : Fin R.N,
        (z.1 c₁) * (Emat z.2.1 a₁ c₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₂) *
          (z.2.2.2 a₁ * z.2.2.2 a₂) ∂M.jointLaw = 0 := by
      unfold IsotropicICLMeasure.jointLaw
      rw [integral_finsetSum _ fun a₁ _ => integrable_finsetSum _ fun a₂ _ =>
        integrable_finsetSum _ fun c₁ _ => integrable_finsetSum _ fun i₂ _ =>
          integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
            (M.int_w1 c₁) (hint_EC a₁ a₂ c₁ i₂) (M.int_ξ1 i₂) (M.int_q2 a₁ a₂)]
      refine Finset.sum_eq_zero fun a₁ _ => ?_
      rw [integral_finsetSum _ fun a₂ _ => integrable_finsetSum _ fun c₁ _ =>
        integrable_finsetSum _ fun i₂ _ =>
          integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
            (M.int_w1 c₁) (hint_EC a₁ a₂ c₁ i₂) (M.int_ξ1 i₂) (M.int_q2 a₁ a₂)]
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      rw [integral_finsetSum _ fun c₁ _ => integrable_finsetSum _ fun i₂ _ =>
        integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
          (M.int_w1 c₁) (hint_EC a₁ a₂ c₁ i₂) (M.int_ξ1 i₂) (M.int_q2 a₁ a₂)]
      refine Finset.sum_eq_zero fun c₁ _ => ?_
      rw [integral_finsetSum _ fun i₂ _ =>
        integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
          (M.int_w1 c₁) (hint_EC a₁ a₂ c₁ i₂) (M.int_ξ1 i₂) (M.int_q2 a₁ a₂)]
      refine Finset.sum_eq_zero fun i₂ _ => ?_
      rw [integral_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q (fun w => w c₁)
        (fun X => Emat X a₁ c₁ * Cmat X a₂ i₂) (fun ξ => ξ i₂) (fun xq => xq a₁ * xq a₂),
        M.mean_ξ i₂]
      ring
    rw [hzero, mul_zero]
  -- Evaluate Term 3 (noise variance term = (σ² / N) * frobNormSq W)
  have hT3 : ∫ z, ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ i₁ : Fin R.N, ∑ i₂ : Fin R.N,
      (1 : ℝ) * (Cmat z.2.1 a₁ i₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₁ * z.2.2.1 i₂) *
        (z.2.2.2 a₁ * z.2.2.2 a₂) ∂M.jointLaw = (R.σ₂ / (R.N : ℝ)) * frobNormSq W := by
    have hsplit : ∀ a₁ a₂ i₁ i₂,
        ∫ z, (1 : ℝ) * (Cmat z.2.1 a₁ i₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₁ * z.2.2.1 i₂) *
          (z.2.2.2 a₁ * z.2.2.2 a₂) ∂M.jointLaw =
        (∫ X, Cmat X a₁ i₁ * Cmat X a₂ i₂ ∂M.μ_X) *
          (if i₁ = i₂ then R.σ₂ else 0) * (if a₁ = a₂ then 1 else 0) := by
      intro a₁ a₂ i₁ i₂
      rw [IsotropicICLMeasure.jointLaw,
        integral_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q (fun _ => (1 : ℝ))
          (fun X => Cmat X a₁ i₁ * Cmat X a₂ i₂) (fun ξ => ξ i₁ * ξ i₂) (fun xq => xq a₁ * xq a₂),
        integral_const, smul_eq_mul, mul_one,
        Measure.real, measure_univ, ENNReal.toReal_one, one_mul, M.cov_ξ, M.cov_q]
    unfold IsotropicICLMeasure.jointLaw at hsplit ⊢
    rw [integral_finsetSum _ fun a₁ _ => integrable_finsetSum _ fun a₂ _ =>
      integrable_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun i₂ _ =>
        integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
          (integrable_const 1) (hint_CC a₁ a₂ i₁ i₂) (M.int_ξ2 i₁ i₂) (M.int_q2 a₁ a₂)]
    have hrow : ∀ a₁ : Fin R.d,
        (∫ z, ∑ a₂ : Fin R.d, ∑ i₁ : Fin R.N, ∑ i₂ : Fin R.N,
          (1 : ℝ) * (Cmat z.2.1 a₁ i₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₁ * z.2.2.1 i₂) *
            (z.2.2.2 a₁ * z.2.2.2 a₂) ∂(M.μ_w.prod (M.μ_X.prod (M.μ_ξ.prod M.μ_q)))) =
        (R.σ₂ / (R.N : ℝ)) * ∑ b : Fin R.d, (W a₁ b) ^ 2 := by
      intro a₁
      rw [integral_finsetSum _ fun a₂ _ => integrable_finsetSum _ fun i₁ _ =>
        integrable_finsetSum _ fun i₂ _ =>
          integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
            (integrable_const 1) (hint_CC a₁ a₂ i₁ i₂) (M.int_ξ2 i₁ i₂) (M.int_q2 a₁ a₂)]
      have ha₂ : ∀ a₂ : Fin R.d,
          (∫ z, ∑ i₁ : Fin R.N, ∑ i₂ : Fin R.N,
            (1 : ℝ) * (Cmat z.2.1 a₁ i₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₁ * z.2.2.1 i₂) *
              (z.2.2.2 a₁ * z.2.2.2 a₂) ∂(M.μ_w.prod (M.μ_X.prod (M.μ_ξ.prod M.μ_q)))) =
          if a₂ = a₁ then R.σ₂ * ∑ i : Fin R.N, ∫ X, Cmat X a₁ i * Cmat X a₁ i ∂M.μ_X else 0 := by
        intro a₂
        rw [integral_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun i₂ _ =>
          integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
            (integrable_const 1) (hint_CC a₁ a₂ i₁ i₂) (M.int_ξ2 i₁ i₂) (M.int_q2 a₁ a₂)]
        have hi₁ : ∀ i₁ : Fin R.N,
            (∫ z, ∑ i₂ : Fin R.N,
              (1 : ℝ) * (Cmat z.2.1 a₁ i₁ * Cmat z.2.1 a₂ i₂) * (z.2.2.1 i₁ * z.2.2.1 i₂) *
                (z.2.2.2 a₁ * z.2.2.2 a₂) ∂(M.μ_w.prod (M.μ_X.prod (M.μ_ξ.prod M.μ_q)))) =
            if a₂ = a₁ then R.σ₂ * ∫ X, Cmat X a₁ i₁ * Cmat X a₁ i₁ ∂M.μ_X else 0 := by
          intro i₁
          rw [integral_finsetSum _ fun i₂ _ =>
            integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
              (integrable_const 1) (hint_CC a₁ a₂ i₁ i₂) (M.int_ξ2 i₁ i₂) (M.int_q2 a₁ a₂)]
          simp_rw [hsplit]
          by_cases ha : a₂ = a₁
          · subst ha
            simp only [↓reduceIte, mul_one]
            have hpt : ∀ i₂ : Fin R.N,
                (∫ X, Cmat X a₂ i₁ * Cmat X a₂ i₂ ∂M.μ_X) * (if i₁ = i₂ then R.σ₂ else 0) =
                if i₂ = i₁ then R.σ₂ * ∫ X, Cmat X a₂ i₁ * Cmat X a₂ i₁ ∂M.μ_X else 0 := by
              intro i₂; by_cases hi : i₂ = i₁
              · subst hi; simp [mul_comm]
              · simp [hi, Ne.symm hi]
            simp_rw [hpt]; simp
          · have ha' : a₁ ≠ a₂ := Ne.symm ha
            simp [ha, ha']
        simp_rw [hi₁]
        by_cases ha : a₂ = a₁
        · subst ha; simp [Finset.mul_sum]
        · simp [ha]
      simp_rw [ha₂]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hCsq : ∀ i : Fin R.N,
          ∫ X, Cmat X a₁ i * Cmat X a₁ i ∂M.μ_X =
            (1 / (R.N : ℝ) ^ 2) * ∑ b : Fin R.d, (W a₁ b) ^ 2 := by
        intro i
        have hexp : (fun X => Cmat X a₁ i * Cmat X a₁ i) = fun X =>
            ∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d,
              (W a₁ b₁ * W a₁ b₂ / (R.N : ℝ) ^ 2) * (X i b₁ * X i b₂) := by
          funext X; unfold Cmat
          rw [mul_mul_mul_comm, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
        rw [hexp, integral_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ =>
          (M.int_X2 i b₁ b₂).const_mul _]
        have hb₁ : ∀ b₁ : Fin R.d,
            (∫ X, ∑ b₂ : Fin R.d, (W a₁ b₁ * W a₁ b₂ / (R.N : ℝ) ^ 2) * (X i b₁ * X i b₂) ∂M.μ_X) =
            (W a₁ b₁) ^ 2 / (R.N : ℝ) ^ 2 := by
          intro b₁
          rw [integral_finsetSum _ fun b₂ _ => (M.int_X2 i b₁ b₂).const_mul _]
          have hb₂ : ∀ b₂ : Fin R.d,
              (∫ X, (W a₁ b₁ * W a₁ b₂ / (R.N : ℝ) ^ 2) * (X i b₁ * X i b₂) ∂M.μ_X) =
              if b₂ = b₁ then (W a₁ b₁) ^ 2 / (R.N : ℝ) ^ 2 else 0 := by
            intro b₂
            rw [integral_const_mul, M.cov_X]
            by_cases hb : b₂ = b₁
            · subst hb; simp [sq]
            · simp [hb, Ne.symm hb]
          simp_rw [hb₂]; simp
        simp_rw [hb₁, ← Finset.sum_div]
        ring
      simp_rw [hCsq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNne]
    simp_rw [hrow, ← Finset.mul_sum]
    rfl
  -- Evaluate Term 1 (signal term = ((N + d + κ₄ - 2) / N) * frobNormSq W - 2 * tr(W) + d)
  have hT1 : ∫ z, ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ c₂ : Fin R.d,
      (z.1 c₁ * z.1 c₂) * (Emat z.2.1 a₁ c₁ * Emat z.2.1 a₂ c₂) * (1 : ℝ) *
        (z.2.2.2 a₁ * z.2.2.2 a₂) ∂M.jointLaw =
      (((R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2) / (R.N : ℝ)) * frobNormSq W -
        2 * Matrix.trace W + (R.d : ℝ) := by
    have hsplit : ∀ a₁ a₂ c₁ c₂,
        ∫ z, (z.1 c₁ * z.1 c₂) * (Emat z.2.1 a₁ c₁ * Emat z.2.1 a₂ c₂) * (1 : ℝ) *
          (z.2.2.2 a₁ * z.2.2.2 a₂) ∂M.jointLaw =
        (if c₁ = c₂ then 1 else 0) * (∫ X, Emat X a₁ c₁ * Emat X a₂ c₂ ∂M.μ_X) *
          (if a₁ = a₂ then 1 else 0) := by
      intro a₁ a₂ c₁ c₂
      rw [IsotropicICLMeasure.jointLaw,
        integral_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q (fun w => w c₁ * w c₂)
          (fun X => Emat X a₁ c₁ * Emat X a₂ c₂) (fun _ => (1 : ℝ)) (fun xq => xq a₁ * xq a₂),
        M.cov_w, M.cov_q,
        integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one,
        mul_one]
    have hdiag :
        (∫ z, ∑ a₁ : Fin R.d, ∑ a₂ : Fin R.d, ∑ c₁ : Fin R.d, ∑ c₂ : Fin R.d,
          (z.1 c₁ * z.1 c₂) * (Emat z.2.1 a₁ c₁ * Emat z.2.1 a₂ c₂) * (1 : ℝ) *
            (z.2.2.2 a₁ * z.2.2.2 a₂) ∂M.jointLaw) =
        ∑ a : Fin R.d, ∑ c : Fin R.d, ∫ X, Emat X a c * Emat X a c ∂M.μ_X := by
      unfold IsotropicICLMeasure.jointLaw at hsplit ⊢
      rw [integral_finsetSum _ fun a₁ _ => integrable_finsetSum _ fun a₂ _ =>
        integrable_finsetSum _ fun c₁ _ => integrable_finsetSum _ fun c₂ _ =>
          integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
            (M.int_w2 c₁ c₂) (hint_EE a₁ a₂ c₁ c₂) (integrable_const 1) (M.int_q2 a₁ a₂)]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [integral_finsetSum _ fun a₂ _ => integrable_finsetSum _ fun c₁ _ =>
        integrable_finsetSum _ fun c₂ _ =>
          integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
            (M.int_w2 c₁ c₂) (hint_EE a₁ a₂ c₁ c₂) (integrable_const 1) (M.int_q2 a₁ a₂)]
      have ha₂ : ∀ a₂ : Fin R.d,
          (∫ z, ∑ c₁ : Fin R.d, ∑ c₂ : Fin R.d,
            (z.1 c₁ * z.1 c₂) * (Emat z.2.1 a₁ c₁ * Emat z.2.1 a₂ c₂) * (1 : ℝ) *
              (z.2.2.2 a₁ * z.2.2.2 a₂) ∂(M.μ_w.prod (M.μ_X.prod (M.μ_ξ.prod M.μ_q)))) =
          if a₂ = a₁ then ∑ c : Fin R.d, ∫ X, Emat X a₁ c * Emat X a₁ c ∂M.μ_X else 0 := by
        intro a₂
        rw [integral_finsetSum _ fun c₁ _ => integrable_finsetSum _ fun c₂ _ =>
          integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
            (M.int_w2 c₁ c₂) (hint_EE a₁ a₂ c₁ c₂) (integrable_const 1) (M.int_q2 a₁ a₂)]
        by_cases ha : a₂ = a₁
        · subst ha
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          rw [integral_finsetSum _ fun c₂ _ =>
            integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
              (M.int_w2 c₁ c₂) (hint_EE a₂ a₂ c₁ c₂) (integrable_const 1) (M.int_q2 a₂ a₂)]
          simp_rw [hsplit]
          trans ∑ c₂ : Fin R.d, (if c₂ = c₁ then ∫ X, Emat X a₂ c₁ * Emat X a₂ c₁ ∂M.μ_X else 0)
          · refine Finset.sum_congr rfl fun c₂ _ => ?_
            by_cases hc : c₂ = c₁
            · subst hc; simp
            · simp [hc, Ne.symm hc]
          · simp
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun c₁ _ => ?_
          rw [integral_finsetSum _ fun c₂ _ =>
            integrable_prod4_mul M.μ_w M.μ_X M.μ_ξ M.μ_q
              (M.int_w2 c₁ c₂) (hint_EE a₁ a₂ c₁ c₂) (integrable_const 1) (M.int_q2 a₁ a₂)]
          refine Finset.sum_eq_zero fun c₂ _ => ?_
          rw [hsplit]
          simp [Ne.symm ha]
      simp_rw [ha₂]; simp
    rw [hdiag]
    -- Compute `∑ c, ∫ X, (Emat X a c)² ∂μ_X` for each row `a : Fin R.d`
    have hrow : ∀ a : Fin R.d,
        (∑ c : Fin R.d, ∫ X, Emat X a c * Emat X a c ∂M.μ_X) =
        (((R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2) / (R.N : ℝ)) * (∑ b : Fin R.d, (W a b) ^ 2) -
          2 * W a a + 1 := by
      intro a
      rw [← integral_finsetSum _ fun c _ => hint_EE a a c c]
      have hpt : (fun X => ∑ c : Fin R.d, Emat X a c * Emat X a c) = fun X =>
          (∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, ∑ i : Fin R.N, ∑ j : Fin R.N,
            (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) * (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂)) -
          (2 * ∑ b : Fin R.d, ∑ i : Fin R.N, (W a b / (R.N : ℝ)) * (X i a * X i b)) + (1 : ℝ) := by
        funext X
        have h1 : ∀ c : Fin R.d, Emat X a c * Emat X a c =
            (∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, ∑ i : Fin R.N, ∑ j : Fin R.N,
              (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) * (X i b₁ * X i c * X j c * X j b₂)) -
            2 * (if a = c then (1 : ℝ) else 0) *
              (∑ b : Fin R.d, ∑ i : Fin R.N, (W a b / (R.N : ℝ)) * (X i c * X i b)) +
            (if a = c then 1 else 0) := by
          intro c
          unfold Emat
          set S := ∑ b : Fin R.d, W a b * ((1 / (R.N : ℝ)) * ∑ i : Fin R.N, X i c * X i b)
          have hS_lin : S = ∑ b : Fin R.d, ∑ i : Fin R.N, (W a b / (R.N : ℝ)) * (X i c * X i b) := by
            dsimp only [S]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hS_sq : S * S = ∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, ∑ i : Fin R.N, ∑ j : Fin R.N,
              (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) * (X i b₁ * X i c * X j c * X j b₂) := by
            rw [hS_lin, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₂ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [← hS_lin, ← hS_sq]
          by_cases hac : a = c
          · simp [hac]; ring
          · simp [hac]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        · congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          · have hsel : ∀ c : Fin R.d,
                2 * (if a = c then (1 : ℝ) else 0) *
                  (∑ b : Fin R.d, ∑ i : Fin R.N, (W a b / (R.N : ℝ)) * (X i c * X i b)) =
                if c = a then 2 * ∑ b : Fin R.d, ∑ i : Fin R.N, (W a b / (R.N : ℝ)) * (X i a * X i b)
                else 0 := by
              intro c; by_cases h : c = a
              · subst h; simp
              · simp [h, Ne.symm h]
            simp_rw [hsel]; simp
        · have hsel1 : ∀ c : Fin R.d, (if a = c then (1 : ℝ) else 0) = if c = a then 1 else 0 := by
            intro c; by_cases h : c = a
            · subst h; simp
            · simp [h, Ne.symm h]
          simp_rw [hsel1]; simp
      rw [hpt]
      have hint_quad : Integrable (fun X =>
          ∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, ∑ i : Fin R.N, ∑ j : Fin R.N,
            (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) * (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂)) M.μ_X :=
        integrable_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ =>
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            (integrable_finsetSum _ fun c _ => by
              have hcomm : (fun X : Fin R.N → Fin R.d → ℝ => X i b₁ * X i c * X j c * X j b₂) =
                  fun X : Fin R.N → Fin R.d → ℝ => X i b₁ * X i c * X j b₂ * X j c := by funext X; ring
              rw [hcomm]; exact M.int_X4 i j b₁ b₂ c c).const_mul _
      have hint_lin : Integrable (fun X =>
          2 * ∑ b : Fin R.d, ∑ i : Fin R.N, (W a b / (R.N : ℝ)) * (X i a * X i b)) M.μ_X :=
        (integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun i _ =>
          (M.int_X2 i a b).const_mul _).const_mul 2
      have hint_ql : Integrable (fun X : Fin R.N → Fin R.d → ℝ =>
          (∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, ∑ i : Fin R.N, ∑ j : Fin R.N,
            (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) * (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂)) -
          2 * ∑ b : Fin R.d, ∑ i : Fin R.N, (W a b / (R.N : ℝ)) * (X i a * X i b)) M.μ_X :=
        hint_quad.sub hint_lin
      rw [integral_add hint_ql (integrable_const 1),
        integral_sub hint_quad hint_lin, integral_const, smul_eq_mul, mul_one,
        Measure.real, measure_univ, ENNReal.toReal_one]
      have hlin_val : ∫ X, 2 * ∑ b : Fin R.d, ∑ i : Fin R.N,
          (W a b / (R.N : ℝ)) * (X i a * X i b) ∂M.μ_X = 2 * W a a := by
        rw [integral_const_mul, integral_finsetSum _ fun b _ =>
          integrable_finsetSum _ fun i _ => (M.int_X2 i a b).const_mul _]
        have hb : ∀ b : Fin R.d,
            (∫ X, ∑ i : Fin R.N, (W a b / (R.N : ℝ)) * (X i a * X i b) ∂M.μ_X) =
            if b = a then W a a else 0 := by
          intro b
          rw [integral_finsetSum _ fun i _ => (M.int_X2 i a b).const_mul _]
          have hi : ∀ i : Fin R.N,
              (∫ X, (W a b / (R.N : ℝ)) * (X i a * X i b) ∂M.μ_X) =
              if b = a then W a a / (R.N : ℝ) else 0 := by
            intro i
            rw [integral_const_mul, M.cov_X]
            by_cases h : b = a
            · subst h; simp
            · simp [h, Ne.symm h]
          simp_rw [hi]
          by_cases h : b = a
          · subst h
            simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNne]
          · simp [h]
        simp_rw [hb]; simp
      have hquad_val :
          ∫ X, ∑ b₁ : Fin R.d, ∑ b₂ : Fin R.d, ∑ i : Fin R.N, ∑ j : Fin R.N,
            (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) * (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂) ∂M.μ_X =
          (((R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2) / (R.N : ℝ)) * ∑ b : Fin R.d, (W a b) ^ 2 := by
        have hint_inner : ∀ b₁ b₂ i j, Integrable
            (fun X => (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) *
              (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂)) M.μ_X := fun b₁ b₂ i j =>
          (integrable_finsetSum _ fun c _ => by
            have hcomm : (fun X : Fin R.N → Fin R.d → ℝ => X i b₁ * X i c * X j c * X j b₂) =
                fun X : Fin R.N → Fin R.d → ℝ => X i b₁ * X i c * X j b₂ * X j c := by funext X; ring
            rw [hcomm]; exact M.int_X4 i j b₁ b₂ c c).const_mul _
        rw [integral_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ =>
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_inner b₁ b₂ i j]
        have hb₁ : ∀ b₁ : Fin R.d,
            (∫ X, ∑ b₂ : Fin R.d, ∑ i : Fin R.N, ∑ j : Fin R.N,
              (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) *
                (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂) ∂M.μ_X) =
            (((R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2) / (R.N : ℝ)) * (W a b₁) ^ 2 := by
          intro b₁
          rw [integral_finsetSum _ fun b₂ _ => integrable_finsetSum _ fun i _ =>
            integrable_finsetSum _ fun j _ => hint_inner b₁ b₂ i j]
          have hb₂ : ∀ b₂ : Fin R.d,
              (∫ X, ∑ i : Fin R.N, ∑ j : Fin R.N,
                (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) *
                  (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂) ∂M.μ_X) =
              if b₂ = b₁ then
                (((R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2) / (R.N : ℝ)) * (W a b₁) ^ 2
              else 0 := by
            intro b₂
            rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_inner b₁ b₂ i j]
            have hi : ∀ i : Fin R.N,
                (∫ X, ∑ j : Fin R.N, (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) *
                  (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂) ∂M.μ_X) =
                if b₂ = b₁ then
                  ((W a b₁) ^ 2 / (R.N : ℝ) ^ 2) * ((R.N : ℝ) + (R.d : ℝ) + R.κ₄ - 2)
                else 0 := by
              intro i
              rw [integral_finsetSum _ fun j _ => hint_inner b₁ b₂ i j]
              have hj : ∀ j : Fin R.N,
                  (∫ X, (W a b₁ * W a b₂ / (R.N : ℝ) ^ 2) *
                    (∑ c : Fin R.d, X i b₁ * X i c * X j c * X j b₂) ∂M.μ_X) =
                  if b₂ = b₁ then
                    ((W a b₁) ^ 2 / (R.N : ℝ) ^ 2) *
                      (if j = i then (R.d : ℝ) - 1 + R.κ₄ else 1)
                  else 0 := by
                intro j
                rw [integral_const_mul, M.fourth_X]
                by_cases hb : b₂ = b₁
                · subst hb
                  simp only [↓reduceIte, sq]
                  by_cases hij : j = i
                  · subst hij; simp
                  · simp [hij, Ne.symm hij]
                · simp [hb, Ne.symm hb]
              simp_rw [hj]
              by_cases hb : b₂ = b₁
              · subst hb
                simp only [↓reduceIte, ← Finset.mul_sum]
                congr 1
                have hsplit_j : (∑ j : Fin R.N, if j = i then (R.d : ℝ) - 1 + R.κ₄ else 1) =
                    (∑ j : Fin R.N, (1 : ℝ)) +
                      ∑ j : Fin R.N, if j = i then (R.d : ℝ) + R.κ₄ - 2 else 0 := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                rw [hsplit_j]
                simp [Finset.sum_const, Fintype.card_fin]
                ring
              · simp [hb]
            simp_rw [hi]
            by_cases hb : b₂ = b₁
            · subst hb
              simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNne]
            · simp [hb]
          simp_rw [hb₂]; simp
        simp_rw [hb₁, ← Finset.mul_sum]
      rw [hquad_val, hlin_val]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  rw [hT1, hT2, hT3, add_zero]
  unfold ICLRegime.quadLoss ICLRegime.cEff
  field_simp [hNne]
  ring

/-- Pure algebraic completion-of-squares for `ICLRegime.quadLoss` around `R.WStar`. -/
theorem ICLRegime.quadLoss_eq_optMSE_add (R : ICLRegime) (W : Matrix (Fin R.d) (Fin R.d) ℝ) :
    R.quadLoss W = R.optMSE + R.cEff * frobNormSq (W - R.WStar) := by
  have hD_pos := R.denom_pos
  have hNne : (R.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := R.hN; omega)
  have hdiff_norm :
      frobNormSq (W - R.WStar) =
        frobNormSq W - 2 * R.alphaStar * Matrix.trace W + (R.d : ℝ) * R.alphaStar ^ 2 := by
    unfold frobNormSq ICLRegime.WStar Matrix.trace Matrix.diag
    simp only [Matrix.sub_apply]
    have hrow : ∀ a : Fin R.d,
        (∑ b : Fin R.d, (W a b - (R.alphaStar • (1 : Matrix (Fin R.d) (Fin R.d) ℝ)) a b) ^ 2) =
        (∑ b : Fin R.d, (W a b) ^ 2) - 2 * R.alphaStar * W a a + R.alphaStar ^ 2 := by
      intro a
      have hpt : ∀ b : Fin R.d,
          (W a b - (R.alphaStar • (1 : Matrix (Fin R.d) (Fin R.d) ℝ)) a b) ^ 2 =
          (W a b) ^ 2 + (if b = a then -2 * R.alphaStar * W a a + R.alphaStar ^ 2 else 0) := by
        intro b
        by_cases h : b = a
        · subst h; simp; ring
        · simp [h, Ne.symm h]
      simp_rw [hpt, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdiff_norm]
  unfold ICLRegime.quadLoss ICLRegime.optMSE ICLRegime.cEff ICLRegime.alphaStar
  field_simp [hNne, hD_pos.ne']
  ring

/-- **Theorem 2B (Exact Completion of Squares & Unique Bayes-Optimal 1-Step In-Context GD Predictor):**
For EVERY `IsotropicICLMeasure R` and EVERY `W : Matrix (Fin R.d) (Fin R.d) ℝ`:
1. `iclPopMSE M W = R.optMSE + R.cEff * frobNormSq (W - R.WStar)`.
2. `iclPopMSE M R.WStar = R.optMSE ≤ iclPopMSE M W` for all `W`.
3. `iclPopMSE M W = R.optMSE ↔ W = R.WStar` (strict uniqueness of the global minimizer
   `W* = (N / (N + d + κ₄ - 2 + σ²)) • I_d`, specializing to `(N / (N + d + 1 + σ²)) • I_d` at
   Gaussian kurtosis `κ₄ = 3`). -/
theorem iclPopMSE_completion_and_unique_minimizer {R : ICLRegime} (M : IsotropicICLMeasure R)
    (W : Matrix (Fin R.d) (Fin R.d) ℝ) :
    iclPopMSE M W = R.optMSE + R.cEff * frobNormSq (W - R.WStar) ∧
    iclPopMSE M R.WStar = R.optMSE ∧
    R.optMSE ≤ iclPopMSE M W ∧
    (iclPopMSE M W = R.optMSE ↔ W = R.WStar) := by
  have hc_pos := R.cEff_pos
  have hmse : iclPopMSE M W = R.optMSE + R.cEff * frobNormSq (W - R.WStar) := by
    rw [iclPopMSE_eq_quadLoss M W, R.quadLoss_eq_optMSE_add W]
  have hopt : iclPopMSE M R.WStar = R.optMSE := by
    rw [iclPopMSE_eq_quadLoss M R.WStar, R.quadLoss_eq_optMSE_add R.WStar,
      sub_self, (frobNormSq_matrix_eq_zero_iff 0).mpr rfl, mul_zero, add_zero]
  have hle : R.optMSE ≤ iclPopMSE M W := by
    rw [hmse]
    linarith [mul_nonneg hc_pos.le (frobNormSq_nonneg (W - R.WStar))]
  have huniq : iclPopMSE M W = R.optMSE ↔ W = R.WStar := by
    rw [hmse]
    constructor
    · intro h
      have h0 : R.cEff * frobNormSq (W - R.WStar) = 0 := by linarith
      have hfn0 : frobNormSq (W - R.WStar) = 0 := (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
      exact sub_eq_zero.mp ((frobNormSq_matrix_eq_zero_iff _).mp hfn0)
    · rintro rfl
      rw [sub_self, (frobNormSq_matrix_eq_zero_iff 0).mpr rfl, mul_zero, add_zero]
  exact ⟨hmse, hopt, hle, huniq⟩

/-- Exact Gaussian-kurtosis specialization (`κ₄ = 3`): `W* = (N / (N + d + 1 + σ²)) • I_d` and
`optMSE = d * (d + 1 + σ²) / (N + d + 1 + σ²)`. -/
theorem iclPopMSE_gaussian_kurtosis_minimizer {R : ICLRegime} (hκ : R.κ₄ = 3)
    (M : IsotropicICLMeasure R) :
    R.WStar = (((R.N : ℝ) / ((R.N : ℝ) + (R.d : ℝ) + 1 + R.σ₂)) •
      (1 : Matrix (Fin R.d) (Fin R.d) ℝ)) ∧
    iclPopMSE M R.WStar =
      (R.d : ℝ) * ((R.d : ℝ) + 1 + R.σ₂) / ((R.N : ℝ) + (R.d : ℝ) + 1 + R.σ₂) := by
  refine ⟨?_, ?_⟩
  · unfold ICLRegime.WStar ICLRegime.alphaStar
    rw [hκ]; ring_nf
  · rw [(iclPopMSE_completion_and_unique_minimizer M R.WStar).2.1]
    unfold ICLRegime.optMSE
    rw [hκ]; ring_nf

end PopulationMSE

/-! ## Section 3: Exact `HasDerivAt` Gradients, Zero-Init Multi-Step GD & Scaling Law -/

section PopulationGDDynamics

/-- Exact population gradient matrix `∇_W L_ICL(W) = 2 * c_eff • W - 2 • I_d`. -/
def ICLRegime.popGrad (R : ICLRegime) (W : Matrix (Fin R.d) (Fin R.d) ℝ) :
    Matrix (Fin R.d) (Fin R.d) ℝ :=
  (2 * R.cEff) • W - (2 : ℝ) • (1 : Matrix (Fin R.d) (Fin R.d) ℝ)

/-- **Theorem 3A (Exact Calculus `HasDerivAt` of `iclPopMSE` w.r.t. Every Matrix Entry `W a₀ b₀`):**
for every `IsotropicICLMeasure R`, every `W`, and every entry `(a₀, b₀) : Fin d × Fin d`, the
exact partial derivative of `iclPopMSE M` equals `(R.popGrad W) a₀ b₀`. -/
theorem iclPopMSE_hasDerivAt_entry {R : ICLRegime} (M : IsotropicICLMeasure R)
    (W : Matrix (Fin R.d) (Fin R.d) ℝ) (a₀ b₀ : Fin R.d) :
    HasDerivAt (fun s : ℝ => iclPopMSE M (updateEntry W a₀ b₀ s))
      (R.popGrad W a₀ b₀) (W a₀ b₀) := by
  have hfun : (fun s : ℝ => iclPopMSE M (updateEntry W a₀ b₀ s)) =
      fun s => R.quadLoss W + R.cEff * (s ^ 2 - (W a₀ b₀) ^ 2) -
        (if a₀ = b₀ then (2 : ℝ) else 0) * (s - W a₀ b₀) := by
    funext s
    rw [iclPopMSE_eq_quadLoss M (updateEntry W a₀ b₀ s)]
    unfold ICLRegime.quadLoss
    have hfrob : frobNormSq (updateEntry W a₀ b₀ s) =
        frobNormSq W + (s ^ 2 - (W a₀ b₀) ^ 2) := by
      unfold frobNormSq
      have hsub :
          (∑ a : Fin R.d, ∑ b : Fin R.d, (updateEntry W a₀ b₀ s a b) ^ 2) -
            (∑ a : Fin R.d, ∑ b : Fin R.d, (W a b) ^ 2) =
          s ^ 2 - (W a₀ b₀) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have hrow : ∀ a : Fin R.d,
            (∑ b : Fin R.d, (updateEntry W a₀ b₀ s a b) ^ 2) - (∑ b : Fin R.d, (W a b) ^ 2) =
            if a = a₀ then s ^ 2 - (W a₀ b₀) ^ 2 else 0 := by
          intro a
          rw [← Finset.sum_sub_distrib]
          have hpt : ∀ b : Fin R.d, (updateEntry W a₀ b₀ s a b) ^ 2 - (W a b) ^ 2 =
              if b = b₀ then (if a = a₀ then s ^ 2 - (W a₀ b₀) ^ 2 else 0) else 0 := by
            intro b; unfold updateEntry; simp only [Matrix.of_apply]
            by_cases ha : a = a₀ <;> by_cases hb : b = b₀
            · subst ha; subst hb; simp
            · simp [ha, hb]
            · simp [ha, hb]
            · simp [ha, hb]
          simp_rw [hpt]; simp
        simp_rw [hrow]; simp
      linarith
    have htr : Matrix.trace (updateEntry W a₀ b₀ s) =
        Matrix.trace W + (if a₀ = b₀ then 1 else 0) * (s - W a₀ b₀) := by
      unfold Matrix.trace Matrix.diag
      have hsub : (∑ a : Fin R.d, updateEntry W a₀ b₀ s a a) - (∑ a : Fin R.d, W a a) =
          (if a₀ = b₀ then 1 else 0) * (s - W a₀ b₀) := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ a : Fin R.d, updateEntry W a₀ b₀ s a a - W a a =
            if a = a₀ then (if a₀ = b₀ then s - W a₀ b₀ else 0) else 0 := by
          intro a; unfold updateEntry; simp only [Matrix.of_apply]
          by_cases ha : a = a₀
          · subst ha; by_cases hab : a = b₀ <;> simp [hab]
          · simp [ha]
        simp_rw [hpt]; simp
      linarith
    rw [hfrob, htr]
    by_cases hab : a₀ = b₀ <;> simp [hab] <;> ring
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => R.cEff * (s ^ 2 - (W a₀ b₀) ^ 2))
      (2 * R.cEff * W a₀ b₀) (W a₀ b₀) := by
    have hp := ((hasDerivAt_id (W a₀ b₀)).pow 2).sub_const ((W a₀ b₀) ^ 2)
    have hm := hp.const_mul R.cEff
    have hval : R.cEff * (2 * W a₀ b₀ ^ (2 - 1) * 1) = 2 * R.cEff * W a₀ b₀ := by ring
    rw [← hval]
    exact hm
  have h2 : HasDerivAt (fun s : ℝ => (if a₀ = b₀ then (2 : ℝ) else 0) * (s - W a₀ b₀))
      (if a₀ = b₀ then 2 else 0) (W a₀ b₀) := by
    simpa using ((hasDerivAt_id (W a₀ b₀)).sub_const (W a₀ b₀)).const_mul
      (if a₀ = b₀ then (2 : ℝ) else 0)
  have hcomb := (h1.const_add (R.quadLoss W)).sub h2
  have hgrad : 2 * R.cEff * W a₀ b₀ - (if a₀ = b₀ then (2 : ℝ) else 0) = R.popGrad W a₀ b₀ := by
    unfold ICLRegime.popGrad
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [← hgrad]
  exact hcomb

/-- Exact calculus `HasDerivAt` for the coupled `(P, Q)` factorization `W = P * Q` with respect to
any entry `P a₀ k₀`: `(∇_P L_ICL(P Q))_{a₀, k₀} = (∇_W L_ICL(P Q) * Qᵀ)_{a₀, k₀}`. -/
theorem iclPopMSE_PQ_hasDerivAt_P {R : ICLRegime} (M : IsotropicICLMeasure R)
    (P Q : Matrix (Fin R.d) (Fin R.d) ℝ) (a₀ k₀ : Fin R.d) :
    HasDerivAt (fun s : ℝ => iclPopMSE M (updateEntry P a₀ k₀ s * Q))
      (∑ b : Fin R.d, R.popGrad (P * Q) a₀ b * Q k₀ b) (P a₀ k₀) := by
  have hmul : ∀ (s : ℝ) (a b : Fin R.d),
      (updateEntry P a₀ k₀ s * Q) a b =
        (P * Q) a b + (if a = a₀ then (s - P a₀ k₀) * Q k₀ b else 0) := by
    intro s a b
    simp only [Matrix.mul_apply]
    have hdiff :
        (∑ k : Fin R.d, updateEntry P a₀ k₀ s a k * Q k b) - (∑ k : Fin R.d, P a k * Q k b) =
        if a = a₀ then (s - P a₀ k₀) * Q k₀ b else 0 := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ k : Fin R.d, updateEntry P a₀ k₀ s a k * Q k b - P a k * Q k b =
          if k = k₀ then (if a = a₀ then (s - P a₀ k₀) * Q k₀ b else 0) else 0 := by
        intro k; unfold updateEntry; simp only [Matrix.of_apply]
        by_cases ha : a = a₀ <;> by_cases hk : k = k₀
        · subst ha; subst hk; simp; ring
        · simp [ha, hk]
        · simp [ha, hk]
        · simp [ha, hk]
      simp_rw [hpt]; simp
    linarith
  have hfun : (fun s : ℝ => iclPopMSE M (updateEntry P a₀ k₀ s * Q)) =
      fun s => R.cEff * (∑ a : Fin R.d, ∑ b : Fin R.d,
          ((P * Q) a b + (if a = a₀ then (s - P a₀ k₀) * Q k₀ b else 0)) ^ 2) -
        2 * (∑ a : Fin R.d, ((P * Q) a a + (if a = a₀ then (s - P a₀ k₀) * Q k₀ a else 0))) +
        (R.d : ℝ) := by
    funext s
    rw [iclPopMSE_eq_quadLoss]
    unfold ICLRegime.quadLoss frobNormSq Matrix.trace Matrix.diag
    simp_rw [hmul]
  rw [hfun]
  have hd_term : ∀ a b : Fin R.d,
      HasDerivAt (fun s : ℝ => ((P * Q) a b + (if a = a₀ then (s - P a₀ k₀) * Q k₀ b else 0)) ^ 2)
        (if a = a₀ then 2 * (P * Q) a b * Q k₀ b else 0) (P a₀ k₀) := by
    intro a b
    by_cases ha : a = a₀
    · subst ha
      simp only [↓reduceIte]
      have h1 : HasDerivAt (fun s : ℝ => (P * Q) a b + (s - P a k₀) * Q k₀ b) (Q k₀ b) (P a k₀) := by
        simpa using (((hasDerivAt_id (P a k₀)).sub_const (P a k₀)).mul_const (Q k₀ b)).const_add ((P * Q) a b)
      have h2 := h1.pow 2
      have hv : (2 : ℝ) * ((P * Q) a b + (P a k₀ - P a k₀) * Q k₀ b) ^ (2 - 1) * Q k₀ b =
          2 * (P * Q) a b * Q k₀ b := by ring
      rw [← hv]
      exact h2
    · simp only [ha, ↓reduceIte, add_zero]
      exact hasDerivAt_const _ _
  have hd_frob : HasDerivAt
      (fun s : ℝ => ∑ a : Fin R.d, ∑ b : Fin R.d,
        ((P * Q) a b + (if a = a₀ then (s - P a₀ k₀) * Q k₀ b else 0)) ^ 2)
      (∑ b : Fin R.d, 2 * (P * Q) a₀ b * Q k₀ b) (P a₀ k₀) := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hd_term a b
    have hval : (∑ a : Fin R.d, ∑ b : Fin R.d, if a = a₀ then 2 * (P * Q) a b * Q k₀ b else 0) =
        ∑ b : Fin R.d, 2 * (P * Q) a₀ b * Q k₀ b := by
      have hrow : ∀ a : Fin R.d,
          (∑ b : Fin R.d, if a = a₀ then 2 * (P * Q) a b * Q k₀ b else 0) =
          if a = a₀ then ∑ b : Fin R.d, 2 * (P * Q) a₀ b * Q k₀ b else 0 := by
        intro a; by_cases ha : a = a₀
        · subst ha; simp
        · simp [ha]
      simp_rw [hrow]; simp
    simpa [hval] using h
  have hd_tr : HasDerivAt
      (fun s : ℝ => ∑ a : Fin R.d, ((P * Q) a a + (if a = a₀ then (s - P a₀ k₀) * Q k₀ a else 0)))
      (Q k₀ a₀) (P a₀ k₀) := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      show HasDerivAt (fun s : ℝ => (P * Q) a a + (if a = a₀ then (s - P a₀ k₀) * Q k₀ a else 0))
          (if a = a₀ then Q k₀ a else 0) (P a₀ k₀) by
        by_cases ha : a = a₀
        · subst ha
          simp only [↓reduceIte]
          simpa using (((hasDerivAt_id (P a k₀)).sub_const (P a k₀)).mul_const (Q k₀ a)).const_add ((P * Q) a a)
        · simp only [ha, ↓reduceIte, add_zero]; exact hasDerivAt_const _ _
    simpa using h
  have hcomb := ((hd_frob.const_mul R.cEff).sub (hd_tr.const_mul 2)).add_const (R.d : ℝ)
  have hval : R.cEff * (∑ b : Fin R.d, 2 * (P * Q) a₀ b * Q k₀ b) - 2 * Q k₀ a₀ =
      ∑ b : Fin R.d, R.popGrad (P * Q) a₀ b * Q k₀ b := by
    unfold ICLRegime.popGrad
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => by ring
    · have hpt : ∀ b : Fin R.d, (2 * (if a₀ = b then (1 : ℝ) else 0)) * Q k₀ b =
          if b = a₀ then 2 * Q k₀ a₀ else 0 := by
        intro b; by_cases h : b = a₀
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hpt]; simp
  simpa [hval] using hcomb

/-- Single gradient descent step `W ↦ W - η • ∇_W L_ICL(W)` on the ICL population objective. -/
def ICLRegime.popGDStep (R : ICLRegime) (η : ℝ) (W : Matrix (Fin R.d) (Fin R.d) ℝ) :
    Matrix (Fin R.d) (Fin R.d) ℝ :=
  W - η • R.popGrad W

/-- Multi-step gradient descent trajectory initialized at **`W₀ = 0`** (completely task-blind,
zero oracle weights!). -/
def ICLRegime.popGDTraj (R : ICLRegime) (η : ℝ) : ℕ → Matrix (Fin R.d) (Fin R.d) ℝ
  | 0 => 0
  | t + 1 => R.popGDStep η (R.popGDTraj η t)

/-- Exact error contraction identity for zero-initialized multi-step GD:
`W(t) - W* = -((1 - 2 * η * c_eff)^t) • W*`. -/
theorem popGDTraj_sub_WStar (R : ICLRegime) (η : ℝ) (t : ℕ) :
    R.popGDTraj η t - R.WStar = -(((1 - 2 * η * R.cEff) ^ t) • R.WStar) := by
  induction t with
  | zero =>
    simp [ICLRegime.popGDTraj]
  | succ k ih =>
    have hstep : R.popGDStep η (R.popGDTraj η k) - R.WStar =
        (1 - 2 * η * R.cEff) • (R.popGDTraj η k - R.WStar) := by
      ext a b
      unfold ICLRegime.popGDStep ICLRegime.popGrad ICLRegime.WStar
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      have hαc := R.alphaStar_mul_cEff
      by_cases h : a = b
      · simp only [h, ↓reduceIte, mul_one]
        linear_combination -(2 * η) * hαc
      · simp only [h, ↓reduceIte, mul_zero]
        ring
    change R.popGDStep η (R.popGDTraj η k) - R.WStar = _
    rw [hstep, ih, smul_neg, smul_smul, pow_succ']

/-- **Theorem 3B (Exact Zero-Init Multi-Step GD Convergence & Convergence Time `T(ε)`):**
Starting from `W₀ = 0` with step size `0 < η` satisfying `2 * η * c_eff ≤ 1` (strong convexity
modulus `μ = 2 * c_eff`):
1. Exact Frobenius error: `frobNormSq (W(t) - W*) = (1 - 2 * η * c_eff)^(2 * t) * frobNormSq W* ≤ (1 - η * (2 * c_eff))^t * frobNormSq W*`.
2. Excess ICL MSE: `iclPopMSE M (W(t)) - R.optMSE = R.cEff * (1 - 2 * η * c_eff)^(2 * t) * frobNormSq W*`.
3. Explicit convergence time `T(ε)`: for any `ε > 0`, whenever
   `(t : ℝ) ≥ Real.log (frobNormSq R.WStar / ε) / (4 * η * R.cEff)`,
   `frobNormSq (W(t) - W*) ≤ ε` and `iclPopMSE M (W(t)) - R.optMSE ≤ R.cEff * ε`! -/
theorem popGDTraj_convergence {R : ICLRegime} (M : IsotropicICLMeasure R)
    {η : ℝ} (hη0 : 0 < η) (hη1 : 2 * η * R.cEff ≤ 1) (t : ℕ) :
    frobNormSq (R.popGDTraj η t - R.WStar) =
      (1 - 2 * η * R.cEff) ^ (2 * t) * frobNormSq R.WStar ∧
    frobNormSq (R.popGDTraj η t - R.WStar) ≤
      (1 - η * (2 * R.cEff)) ^ t * frobNormSq R.WStar ∧
    iclPopMSE M (R.popGDTraj η t) - R.optMSE =
      R.cEff * (1 - 2 * η * R.cEff) ^ (2 * t) * frobNormSq R.WStar ∧
    (∀ ε : ℝ, 0 < ε →
      Real.log (frobNormSq R.WStar / ε) / (4 * η * R.cEff) ≤ (t : ℝ) →
      frobNormSq (R.popGDTraj η t - R.WStar) ≤ ε ∧
      iclPopMSE M (R.popGDTraj η t) - R.optMSE ≤ R.cEff * ε) := by
  have hc_pos := R.cEff_pos
  have hr_nn : 0 ≤ 1 - 2 * η * R.cEff := by linarith
  have hr_le1 : 1 - 2 * η * R.cEff ≤ 1 := by nlinarith
  have hfrob : frobNormSq (R.popGDTraj η t - R.WStar) =
      (1 - 2 * η * R.cEff) ^ (2 * t) * frobNormSq R.WStar := by
    rw [popGDTraj_sub_WStar, ← neg_one_smul ℝ, smul_smul, frobNormSq_matrix_smul]
    congr 1
    rw [neg_one_mul, neg_sq, ← pow_mul, mul_comm t 2]
  have hpow_le : (1 - 2 * η * R.cEff) ^ (2 * t) ≤ (1 - η * (2 * R.cEff)) ^ t := by
    have heq : 1 - 2 * η * R.cEff = 1 - η * (2 * R.cEff) := by ring
    rw [← heq]
    exact pow_le_pow_of_le_one hr_nn hr_le1 (by omega)
  have hfrob_le : frobNormSq (R.popGDTraj η t - R.WStar) ≤
      (1 - η * (2 * R.cEff)) ^ t * frobNormSq R.WStar := by
    rw [hfrob]
    exact mul_le_mul_of_nonneg_right hpow_le (frobNormSq_nonneg _)
  have hexcess : iclPopMSE M (R.popGDTraj η t) - R.optMSE =
      R.cEff * (1 - 2 * η * R.cEff) ^ (2 * t) * frobNormSq R.WStar := by
    rw [(iclPopMSE_completion_and_unique_minimizer M (R.popGDTraj η t)).1, hfrob]
    ring
  refine ⟨hfrob, hfrob_le, hexcess, fun ε hε ht => ?_⟩
  have hWstar_pos : 0 < frobNormSq R.WStar := by
    unfold ICLRegime.WStar
    rw [frobNormSq_matrix_smul, frobNormSq_one]
    have hd_pos : (0 : ℝ) < (R.d : ℝ) := Nat.cast_pos.mpr (by have := R.hd; omega)
    have hα_pos : 0 < R.alphaStar :=
      div_pos (Nat.cast_pos.mpr (by have := R.hN; omega)) R.denom_pos
    positivity
  have h4ηc_pos : 0 < 4 * η * R.cEff := by positivity
  have hlog_le : Real.log (frobNormSq R.WStar / ε) ≤ (2 * t : ℕ) * (2 * η * R.cEff) := by
    have h1 := (div_le_iff₀ h4ηc_pos).mp ht
    push_cast
    linarith
  have h1m_exp : 1 - 2 * η * R.cEff ≤ Real.exp (-(2 * η * R.cEff)) := by
    have h := Real.add_one_le_exp (-(2 * η * R.cEff))
    linarith
  have hpow_exp : (1 - 2 * η * R.cEff) ^ (2 * t) ≤ Real.exp (-((2 * t : ℕ) * (2 * η * R.cEff))) := by
    calc (1 - 2 * η * R.cEff) ^ (2 * t)
        ≤ (Real.exp (-(2 * η * R.cEff))) ^ (2 * t) := pow_le_pow_left₀ hr_nn h1m_exp (2 * t)
      _ = Real.exp ((2 * t : ℕ) * (-(2 * η * R.cEff))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((2 * t : ℕ) * (2 * η * R.cEff))) := by ring_nf
  have hexp_ratio : Real.exp (-((2 * t : ℕ) * (2 * η * R.cEff))) ≤ ε / frobNormSq R.WStar := by
    calc Real.exp (-((2 * t : ℕ) * (2 * η * R.cEff)))
        ≤ Real.exp (-Real.log (frobNormSq R.WStar / ε)) :=
          Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      _ = ε / frobNormSq R.WStar := by
          rw [Real.exp_neg, Real.exp_log (div_pos hWstar_pos hε), inv_div]
  have hfrob_eps : frobNormSq (R.popGDTraj η t - R.WStar) ≤ ε := by
    rw [hfrob]
    calc (1 - 2 * η * R.cEff) ^ (2 * t) * frobNormSq R.WStar
        ≤ (ε / frobNormSq R.WStar) * frobNormSq R.WStar :=
          mul_le_mul_of_nonneg_right (hpow_exp.trans hexp_ratio) hWstar_pos.le
      _ = ε := div_mul_cancel₀ ε hWstar_pos.ne'
  refine ⟨hfrob_eps, ?_⟩
  rw [hexcess, mul_assoc, ← hfrob]
  exact mul_le_mul_of_nonneg_left hfrob_eps hc_pos.le

/-- Fixed task/covariate/noise base regime `(d, κ₄, σ²)` for asymptotic `N → ∞` scaling laws. -/
structure ICLScaleBase where
  d : ℕ
  κ₄ : ℝ
  σ₂ : ℝ
  hd : 1 ≤ d
  hκ : 1 ≤ κ₄
  hσ : 0 ≤ σ₂

/-- Instantiate `ICLRegime` at context length `N ≥ 1`. -/
def ICLScaleBase.atContextLen (B : ICLScaleBase) (N : ℕ) (hN : 1 ≤ N) : ICLRegime where
  d := B.d
  N := N
  κ₄ := B.κ₄
  σ₂ := B.σ₂
  hd := B.hd
  hN := hN
  hκ := B.hκ
  hσ := B.hσ

/-- Uniform safe GD step size `η = 1 / (2 * (d + κ₄ + σ²))` valid for every `N ≥ 1`. -/
def ICLScaleBase.uniformStep (B : ICLScaleBase) : ℝ :=
  1 / (2 * ((B.d : ℝ) + B.κ₄ + B.σ₂))

/-- **Theorem 3C (Emergent In-Context Scaling Law `L_ICL(W(T(N))) → O(d * (d + κ₄ - 2 + σ²) / N)`):**
Fix covariate dimension `d ≥ 1`, kurtosis `κ₄ ≥ 1`, noise variance `σ² ≥ 0`, and a uniform
`N`-independent step size `η = 1 / (2 * (d + κ₄ + σ²))`. As in-context prompt length `N → ∞`:
1. The Bayes-optimal risk satisfies the exact `1 / N` power law:
   `Tendsto (fun N => (N : ℝ) * optMSE(N)) atTop (𝓝 (d * (d + κ₄ - 2 + σ²)))`
   and `Tendsto (fun N => optMSE(N)) atTop (𝓝 0)`.
2. For ANY step schedule `T : ℕ → ℕ` satisfying `Real.log (d * N) / (4 * η) ≤ T N` (only
   `O(log N)` gradient steps from `W₀ = 0`!), the GD-trained Linear Self-Attention model achieves
   `quadLoss(W(T N)) ≤ (d * (d + κ₄ - 2 + σ²) + (d + κ₄ + σ²)) / N → 0` along `Filter.atTop`! -/

theorem icl_emergent_scaling_law
    (B : ICLScaleBase)
    (T : ℕ → ℕ)
    (hT : ∀ N : ℕ, 1 ≤ N →
      Real.log ((B.d : ℝ) * (N : ℝ)) / (4 * B.uniformStep) ≤ (T N : ℝ)) :
    Filter.Tendsto
        (fun N : ℕ => if hN : 1 ≤ N then (N : ℝ) * (B.atContextLen N hN).optMSE else 0)
        Filter.atTop (𝓝 ((B.d : ℝ) * ((B.d : ℝ) + B.κ₄ - 2 + B.σ₂))) ∧
    Filter.Tendsto
        (fun N : ℕ =>
          if hN : 1 ≤ N then
            (B.atContextLen N hN).quadLoss ((B.atContextLen N hN).popGDTraj B.uniformStep (T N))
          else 0)
        Filter.atTop (𝓝 0) := by
  rcases B with ⟨d, κ₄, σ₂, hd, hκ, hσ⟩
  dsimp only [ICLScaleBase.atContextLen, ICLScaleBase.uniformStep] at hT ⊢
  let C : ℝ := (d : ℝ) + κ₄ - 2 + σ₂
  let Lmax : ℝ := (d : ℝ) + κ₄ + σ₂
  let η : ℝ := 1 / (2 * Lmax)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC_nn : 0 ≤ C := by dsimp [C]; linarith
  have hLmax_pos : 0 < Lmax := by dsimp [Lmax]; linarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  refine ⟨?_, ?_⟩
  · -- Part 1: `N * optMSE(N) = d * C * (N / (N + C)) → d * C`
    have hinv : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + C / (N : ℝ)) Filter.atTop (𝓝 1) := by
      have h0 : Filter.Tendsto (fun N : ℕ => C / (N : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add h0
    have hlim : Filter.Tendsto (fun N : ℕ => ((d : ℝ) * C) / (1 + C / (N : ℝ)))
        Filter.atTop (𝓝 ((d : ℝ) * C)) := by
      have h := (tendsto_const_nhds (x := (d : ℝ) * C)).div hinv (by norm_num)
      rwa [div_one] at h
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    simp only [hN, ↓reduceDIte, ICLRegime.optMSE]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDne : (N : ℝ) + (d : ℝ) + κ₄ - 2 + σ₂ ≠ 0 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hD_eq : (N : ℝ) + (d : ℝ) + κ₄ - 2 + σ₂ = (N : ℝ) + C := by dsimp [C]; ring
    have hNC_ne : (N : ℝ) + C ≠ 0 := by rw [← hD_eq]; exact hDne
    have h1 : (1 : ℝ) + C / (N : ℝ) = ((N : ℝ) + C) / (N : ℝ) := by field_simp [hNne]
    rw [hD_eq, h1]
    field_simp [hNne, hNC_ne]
    rfl
  · -- Part 2: Squeeze `0 ≤ quadLoss(W(T N)) ≤ (d * C + Lmax) / N → 0`
    have hupper : Filter.Tendsto (fun N : ℕ => ((d : ℝ) * C + Lmax) / (N : ℝ))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [hN, ↓reduceDIte]
      let R : ICLRegime := ⟨d, N, κ₄, σ₂, hd, hN, hκ, hσ⟩
      have hW := R.cEff_pos
      have hcomp := R.quadLoss_eq_optMSE_add (R.popGDTraj η (T N))
      rw [hcomp]
      have hopt_nn : 0 ≤ R.optMSE := by
        unfold ICLRegime.optMSE
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC_nn) R.denom_pos.le
      linarith [mul_nonneg hW.le (frobNormSq_nonneg (R.popGDTraj η (T N) - R.WStar))]
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [hN, ↓reduceDIte]
      let R : ICLRegime := ⟨d, N, κ₄, σ₂, hd, hN, hκ, hσ⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hc_ge1 : (1 : ℝ) ≤ R.cEff := R.cEff_ge_one
      have hc_le : R.cEff ≤ Lmax := by
        unfold ICLRegime.cEff
        rw [div_le_iff₀ hNpos]
        dsimp only [R, Lmax]
        nlinarith
      have hη1 : 2 * η * R.cEff ≤ 1 := by
        have h1 : 2 * η * R.cEff ≤ 2 * η * Lmax := mul_le_mul_of_nonneg_left hc_le (by positivity)
        have h2 : 2 * η * Lmax = 1 := by dsimp [η]; field_simp [hLmax_pos.ne']
        linarith
      have hopt_le : R.optMSE ≤ ((d : ℝ) * C) / (N : ℝ) := by
        unfold ICLRegime.optMSE
        exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hC_nn) hNpos (by dsimp [R, C]; linarith)
      have hWstar_le : frobNormSq R.WStar ≤ (d : ℝ) := by
        unfold ICLRegime.WStar
        rw [frobNormSq_matrix_smul, frobNormSq_one]
        have hα_le1 : R.alphaStar ≤ 1 := by
          unfold ICLRegime.alphaStar
          exact (div_le_one R.denom_pos).mpr (by dsimp [R]; linarith)
        have hα_nn : 0 ≤ R.alphaStar := div_nonneg hNpos.le R.denom_pos.le
        have hsq : R.alphaStar ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hWstar_pos : 0 < frobNormSq R.WStar := by
        unfold ICLRegime.WStar
        rw [frobNormSq_matrix_smul, frobNormSq_one]
        have hα_pos : 0 < R.alphaStar := div_pos hNpos R.denom_pos
        positivity
      have hr_nn : 0 ≤ 1 - 2 * η * R.cEff := by linarith
      have h1m_exp : 1 - 2 * η * R.cEff ≤ Real.exp (-(2 * η * R.cEff)) := by
        linarith [Real.add_one_le_exp (-(2 * η * R.cEff))]
      have hT_ge : Real.log (frobNormSq R.WStar * (N : ℝ)) / (4 * η * R.cEff) ≤ (T N : ℝ) := by
        have hlog_le : Real.log (frobNormSq R.WStar * (N : ℝ)) ≤ Real.log ((d : ℝ) * (N : ℝ)) :=
          Real.log_le_log (mul_pos hWstar_pos hNpos) (mul_le_mul_of_nonneg_right hWstar_le hNpos.le)
        have hlog_nn : 0 ≤ Real.log ((d : ℝ) * (N : ℝ)) := Real.log_nonneg (by nlinarith)
        calc Real.log (frobNormSq R.WStar * (N : ℝ)) / (4 * η * R.cEff)
            ≤ Real.log ((d : ℝ) * (N : ℝ)) / (4 * η * R.cEff) :=
              div_le_div_of_nonneg_right hlog_le (by positivity)
          _ ≤ Real.log ((d : ℝ) * (N : ℝ)) / (4 * η) :=
              div_le_div_of_nonneg_left hlog_nn (by positivity) (by nlinarith)
          _ ≤ (T N : ℝ) := hT N hN
      have hfrob_le : frobNormSq (R.popGDTraj η (T N) - R.WStar) ≤ 1 / (N : ℝ) := by
        have hf : frobNormSq (R.popGDTraj η (T N) - R.WStar) =
            (1 - 2 * η * R.cEff) ^ (2 * T N) * frobNormSq R.WStar := by
          rw [popGDTraj_sub_WStar, ← neg_one_smul ℝ, smul_smul, frobNormSq_matrix_smul]
          congr 1; rw [neg_one_mul, neg_sq, ← pow_mul, mul_comm (T N) 2]
        rw [hf]
        have harg : Real.log (frobNormSq R.WStar * (N : ℝ)) ≤ (2 * T N : ℕ) * (2 * η * R.cEff) := by
          have h1 := (div_le_iff₀ (by positivity : 0 < 4 * η * R.cEff)).mp hT_ge
          push_cast; linarith
        have hexp : (1 - 2 * η * R.cEff) ^ (2 * T N) ≤ 1 / (frobNormSq R.WStar * (N : ℝ)) := by
          calc (1 - 2 * η * R.cEff) ^ (2 * T N)
              ≤ (Real.exp (-(2 * η * R.cEff))) ^ (2 * T N) := pow_le_pow_left₀ hr_nn h1m_exp _
            _ = Real.exp (-((2 * T N : ℕ) * (2 * η * R.cEff))) := by
                rw [← Real.exp_nat_mul]; ring_nf
            _ ≤ Real.exp (-Real.log (frobNormSq R.WStar * (N : ℝ))) :=
                Real.exp_le_exp.mpr (neg_le_neg harg)
            _ = 1 / (frobNormSq R.WStar * (N : ℝ)) := by
                rw [Real.exp_neg, Real.exp_log (mul_pos hWstar_pos hNpos), one_div]
        calc (1 - 2 * η * R.cEff) ^ (2 * T N) * frobNormSq R.WStar
            ≤ (1 / (frobNormSq R.WStar * (N : ℝ))) * frobNormSq R.WStar :=
              mul_le_mul_of_nonneg_right hexp hWstar_pos.le
          _ = 1 / (N : ℝ) := by field_simp [hWstar_pos.ne', hNpos.ne']
      have hcomp := R.quadLoss_eq_optMSE_add (R.popGDTraj η (T N))
      rw [hcomp]
      have hterm2 : R.cEff * frobNormSq (R.popGDTraj η (T N) - R.WStar) ≤ Lmax / (N : ℝ) := by
        calc R.cEff * frobNormSq (R.popGDTraj η (T N) - R.WStar)
            ≤ Lmax * (1 / (N : ℝ)) :=
              mul_le_mul hc_le hfrob_le (frobNormSq_nonneg _) hLmax_pos.le
          _ = Lmax / (N : ℝ) := by ring
      have hadd_div : ((d : ℝ) * C) / (N : ℝ) + Lmax / (N : ℝ) = ((d : ℝ) * C + Lmax) / (N : ℝ) := by
        ring
      linarith

end PopulationGDDynamics

/-! ## Section 4: Finite-Meta-Task (`B` Tasks) Empirical Ridge GD & Uniform-Stability Generalization -/

section FiniteMetaTaskEmpiricalGD

/-- A single in-context linear regression prompt `(X, y, x_q, y_q)` for meta-training/evaluation. -/
structure ICLPrompt (d N : ℕ) where
  X : Fin N → Fin d → ℝ
  y : Fin N → ℝ
  xq : Fin d → ℝ
  yq : ℝ

/-- Squared ICL prediction loss `(f_W(X, y, x_q) - y_q)²` on a prompt `z : ICLPrompt d N`. -/
def iclPromptLoss {d N : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (z : ICLPrompt d N) : ℝ :=
  (linAttnPred W z.X z.y z.xq - z.yq) ^ 2

/-- Feature matrix `Φ(z) = x_q ⊗ g(X, y)` of a prompt `z : ICLPrompt d N`. -/
def ICLPrompt.feat {d N : ℕ} (z : ICLPrompt d N) : Matrix (Fin d) (Fin d) ℝ :=
  promptFeatureMatrix z.X z.y z.xq

theorem iclPromptLoss_eq_frobInner {d N : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (z : ICLPrompt d N) :
    iclPromptLoss W z = (frobInner W z.feat - z.yq) ^ 2 := by
  unfold iclPromptLoss ICLPrompt.feat
  rw [linAttnPred_eq_frobInner]

/-- Ridge-regularized empirical ICL objective over `B` finite meta-training prompts `S`:
`L_emp(S, λ, W) = (1 / B) ∑_m (f_W(S m) - (S m).yq)² + (λ / 2) * ‖W‖_F²`. -/
def empRidgeLoss {d N B : ℕ} (S : Fin B → ICLPrompt d N) (lam : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ((B : ℝ)⁻¹ * ∑ m : Fin B, iclPromptLoss W (S m)) + (lam / 2) * frobNormSq W

/-- Exact empirical ridge gradient matrix:
`∇_W L_emp(S, λ, W) = (2 / B) ∑_m (⟪W, Φ_m⟫_F - y_{q,m}) • Φ_m + λ • W`. -/
def empRidgeGrad {d N B : ℕ} (S : Fin B → ICLPrompt d N) (lam : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    (2 * (B : ℝ)⁻¹ * ∑ m : Fin B, (frobInner W (S m).feat - (S m).yq) * (S m).feat a b) +
      lam * W a b

/-- Empirical ridge Hessian linear operator `H_S(V) = (2 / B) ∑_m ⟪V, Φ_m⟫_F • Φ_m + λ • V`. -/
def empRidgeHessian {d N B : ℕ} (S : Fin B → ICLPrompt d N) (lam : ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun V := Matrix.of fun a b =>
    (2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobInner V (S m).feat * (S m).feat a b) + lam * V a b
  map_add' V₁ V₂ := by
    ext a b
    have hlin : ∀ m : Fin B,
        frobInner (V₁ + V₂) (S m).feat = frobInner V₁ (S m).feat + frobInner V₂ (S m).feat := by
      intro m; unfold frobInner
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [Matrix.of_apply, Matrix.add_apply, hlin, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c V := by
    ext a b
    have hlin : ∀ m : Fin B,
        frobInner (c • V) (S m).feat = c * frobInner V (S m).feat := by
      intro m; unfold frobInner
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, hlin]
    have hsum : (∑ m : Fin B, c * frobInner V (S m).feat * (S m).feat a b) =
        c * ∑ m : Fin B, frobInner V (S m).feat * (S m).feat a b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum]; ring

/-- Right-hand side linear target matrix `b_S = (2 / B) ∑_m y_{q,m} • Φ_m`. -/
def empRidgeRhs {d N B : ℕ} (S : Fin B → ICLPrompt d N) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, (S m).yq * (S m).feat a b

theorem empRidgeGrad_eq_hessian_sub {d N B : ℕ} (S : Fin B → ICLPrompt d N) (lam : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    empRidgeGrad S lam W = empRidgeHessian S lam W - empRidgeRhs S := by
  ext a b
  unfold empRidgeGrad empRidgeHessian empRidgeRhs
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.of_apply]
  have hsub : (∑ m : Fin B, (frobInner W (S m).feat - (S m).yq) * (S m).feat a b) =
      (∑ m : Fin B, frobInner W (S m).feat * (S m).feat a b) -
        ∑ m : Fin B, (S m).yq * (S m).feat a b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsub]; ring

/-- Quadratic form identity: `⟪H_S V, V⟫_F = (2 / B) ∑_m ⟪V, Φ_m⟫_F² + λ ‖V‖_F²`. -/
theorem frobInner_empRidgeHessian_self {d N B : ℕ} (S : Fin B → ICLPrompt d N) (lam : ℝ)
    (V : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (empRidgeHessian S lam V) V =
      2 * (B : ℝ)⁻¹ * (∑ m : Fin B, (frobInner V (S m).feat) ^ 2) + lam * frobNormSq V := by
  unfold frobInner empRidgeHessian frobNormSq
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · have hswap :
        (∑ a : Fin d, ∑ b : Fin d,
          (2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobInner V (S m).feat * (S m).feat a b) * V a b) =
        2 * (B : ℝ)⁻¹ * ∑ m : Fin B,
          frobInner V (S m).feat * (∑ a : Fin d, ∑ b : Fin d, V a b * (S m).feat a b) := by
      have hfactor :
          (∑ a : Fin d, ∑ b : Fin d,
            (2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobInner V (S m).feat * (S m).feat a b) * V a b) =
          (2 * (B : ℝ)⁻¹) * ∑ a : Fin d, ∑ b : Fin d, ∑ m : Fin B,
            frobInner V (S m).feat * (V a b * (S m).feat a b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfactor]
      congr 1
      calc
        (∑ a : Fin d, ∑ b : Fin d, ∑ m : Fin B,
            frobInner V (S m).feat * (V a b * (S m).feat a b))
            = ∑ a : Fin d, ∑ m : Fin B, ∑ b : Fin d,
                frobInner V (S m).feat * (V a b * (S m).feat a b) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ m : Fin B, ∑ a : Fin d, ∑ b : Fin d,
                frobInner V (S m).feat * (V a b * (S m).feat a b) := Finset.sum_comm
        _ = ∑ m : Fin B, frobInner V (S m).feat * (∑ a : Fin d, ∑ b : Fin d, V a b * (S m).feat a b) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by
      unfold frobInner; ring
  · simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Exact quadratic expansion of `empRidgeLoss`:
`L_emp(S, λ, W + Δ) = L_emp(S, λ, W) + ⟪∇L_emp(S, λ, W), Δ⟫_F + (1 / 2) * ⟪H_S Δ, Δ⟫_F`. -/
theorem empRidgeLoss_quadratic_expansion {d N B : ℕ} (S : Fin B → ICLPrompt d N) (lam : ℝ)
    (W Δ : Matrix (Fin d) (Fin d) ℝ) :
    empRidgeLoss S lam (W + Δ) =
      empRidgeLoss S lam W + frobInner (empRidgeGrad S lam W) Δ +
        (1 / 2 : ℝ) * frobInner (empRidgeHessian S lam Δ) Δ := by
  rw [frobInner_empRidgeHessian_self]
  unfold empRidgeLoss
  have hloss : ∀ m : Fin B, iclPromptLoss (W + Δ) (S m) =
      iclPromptLoss W (S m) +
        2 * (frobInner W (S m).feat - (S m).yq) * frobInner Δ (S m).feat +
        (frobInner Δ (S m).feat) ^ 2 := by
    intro m
    rw [iclPromptLoss_eq_frobInner, iclPromptLoss_eq_frobInner]
    have hadd : frobInner (W + Δ) (S m).feat = frobInner W (S m).feat + frobInner Δ (S m).feat := by
      unfold frobInner; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd]; ring
  have hfrob_add : frobNormSq (W + Δ) = frobNormSq W + 2 * frobInner W Δ + frobNormSq Δ := by
    unfold frobNormSq frobInner
    have hrow : ∀ a : Fin d,
        (∑ b : Fin d, ((W + Δ) a b) ^ 2) =
        (∑ b : Fin d, (W a b) ^ 2) + 2 * (∑ b : Fin d, W a b * Δ a b) + ∑ b : Fin d, (Δ a b) ^ 2 := by
      intro a
      have hpt : ∀ b : Fin d, ((W + Δ) a b) ^ 2 = (W a b) ^ 2 + 2 * (W a b * Δ a b) + (Δ a b) ^ 2 := by
        intro b; simp only [Matrix.add_apply]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hgrad_inner : frobInner (empRidgeGrad S lam W) Δ =
      2 * (B : ℝ)⁻¹ * (∑ m : Fin B, (frobInner W (S m).feat - (S m).yq) * frobInner Δ (S m).feat) +
        lam * frobInner W Δ := by
    unfold frobInner empRidgeGrad
    simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · have hfactor :
          (∑ a : Fin d, ∑ b : Fin d,
            (2 * (B : ℝ)⁻¹ * ∑ m : Fin B, (frobInner W (S m).feat - (S m).yq) * (S m).feat a b) * Δ a b) =
          (2 * (B : ℝ)⁻¹) * ∑ a : Fin d, ∑ b : Fin d, ∑ m : Fin B,
            (frobInner W (S m).feat - (S m).yq) * (Δ a b * (S m).feat a b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfactor]
      congr 1
      calc
        (∑ a : Fin d, ∑ b : Fin d, ∑ m : Fin B,
            (frobInner W (S m).feat - (S m).yq) * (Δ a b * (S m).feat a b))
            = ∑ a : Fin d, ∑ m : Fin B, ∑ b : Fin d,
                (frobInner W (S m).feat - (S m).yq) * (Δ a b * (S m).feat a b) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ m : Fin B, ∑ a : Fin d, ∑ b : Fin d,
                (frobInner W (S m).feat - (S m).yq) * (Δ a b * (S m).feat a b) := Finset.sum_comm
        _ = ∑ m : Fin B, (frobInner W (S m).feat - (S m).yq) * frobInner Δ (S m).feat := by
              refine Finset.sum_congr rfl fun m _ => ?_
              unfold frobInner
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    · simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [hloss, Finset.sum_add_distrib]
  rw [hfrob_add, hgrad_inner]
  have h2sum : (∑ m : Fin B, 2 * (frobInner W (S m).feat - (S m).yq) * frobInner Δ (S m).feat) =
      2 * ∑ m : Fin B, (frobInner W (S m).feat - (S m).yq) * frobInner Δ (S m).feat := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [h2sum]; ring

/-- **Theorem 4A (Exact Calculus `HasDerivAt` of Finite-`B` Empirical Ridge ICL Loss):**
for EVERY finite meta-training dataset `S : Fin B → ICLPrompt d N`, ridge penalty `lam`, matrix
`W`, and entry `(a₀, b₀)`, the partial derivative of `empRidgeLoss S lam` equals
`(empRidgeGrad S lam W) a₀ b₀`. -/
theorem empRidgeLoss_hasDerivAt_entry {d N B : ℕ} (S : Fin B → ICLPrompt d N) (lam : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (a₀ b₀ : Fin d) :
    HasDerivAt (fun s : ℝ => empRidgeLoss S lam (updateEntry W a₀ b₀ s))
      (empRidgeGrad S lam W a₀ b₀) (W a₀ b₀) := by
  let E₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => if a = a₀ ∧ b = b₀ then 1 else 0
  have hupd : ∀ s : ℝ, updateEntry W a₀ b₀ s = W + (s - W a₀ b₀) • E₀ := by
    intro s; ext a b
    unfold updateEntry E₀
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    by_cases h : a = a₀ ∧ b = b₀
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  have hinner_E0 : ∀ M : Matrix (Fin d) (Fin d) ℝ, frobInner M E₀ = M a₀ b₀ := by
    intro M; unfold frobInner E₀
    simp only [Matrix.of_apply]
    have hrow : ∀ a : Fin d, (∑ b : Fin d, M a b * (if a = a₀ ∧ b = b₀ then (1 : ℝ) else 0)) =
        if a = a₀ then M a₀ b₀ else 0 := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        simp only [↓reduceIte]
        trans ∑ b : Fin d, (if b = b₀ then M a b₀ else 0)
        · refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b = b₀
          · subst hb; simp
          · simp [hb]
        · simp
      · simp [ha]
    simp_rw [hrow]; simp
  have hfun : (fun s : ℝ => empRidgeLoss S lam (updateEntry W a₀ b₀ s)) =
      fun s => empRidgeLoss S lam W + (s - W a₀ b₀) * empRidgeGrad S lam W a₀ b₀ +
        ((1 / 2 : ℝ) * frobInner (empRidgeHessian S lam E₀) E₀) * (s - W a₀ b₀) ^ 2 := by
    funext s
    rw [hupd s, empRidgeLoss_quadratic_expansion]
    have h1 : frobInner (empRidgeGrad S lam W) ((s - W a₀ b₀) • E₀) =
        (s - W a₀ b₀) * empRidgeGrad S lam W a₀ b₀ := by
      unfold frobInner
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hfac : (∑ a : Fin d, ∑ b : Fin d, empRidgeGrad S lam W a b * ((s - W a₀ b₀) * E₀ a b)) =
          (s - W a₀ b₀) * frobInner (empRidgeGrad S lam W) E₀ := by
        unfold frobInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hfac, hinner_E0]
    have h2 : frobInner (empRidgeHessian S lam ((s - W a₀ b₀) • E₀)) ((s - W a₀ b₀) • E₀) =
        (s - W a₀ b₀) ^ 2 * frobInner (empRidgeHessian S lam E₀) E₀ := by
      rw [map_smul]
      unfold frobInner
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2]; ring
  rw [hfun]
  have hd1 : HasDerivAt (fun s : ℝ => (s - W a₀ b₀) * empRidgeGrad S lam W a₀ b₀)
      (empRidgeGrad S lam W a₀ b₀) (W a₀ b₀) := by
    simpa using ((hasDerivAt_id (W a₀ b₀)).sub_const (W a₀ b₀)).mul_const (empRidgeGrad S lam W a₀ b₀)
  have hd2 : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ) * frobInner (empRidgeHessian S lam E₀) E₀) *
      (s - W a₀ b₀) ^ 2) 0 (W a₀ b₀) := by
    have hp := ((hasDerivAt_id (W a₀ b₀)).sub_const (W a₀ b₀)).pow 2
    have hm := hp.const_mul ((1 / 2 : ℝ) * frobInner (empRidgeHessian S lam E₀) E₀)
    simpa using hm
  have hcomb := (hd1.const_add (empRidgeLoss S lam W)).add hd2
  rwa [add_zero] at hcomb

/-- Strictly positive-definite empirical ridge Hessian is bijective on finite-dimensional
`Matrix (Fin d) (Fin d) ℝ` whenever `0 < lam`. -/
theorem empRidgeHessian_bijective {d N B : ℕ} (S : Fin B → ICLPrompt d N)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Bijective (empRidgeHessian S lam) := by
  have hinj : Function.Injective (empRidgeHessian S lam) := by
    rw [injective_iff_map_eq_zero]
    intro V hV
    have hq := frobInner_empRidgeHessian_self S lam V
    rw [hV] at hq
    have h0 : frobInner (0 : Matrix (Fin d) (Fin d) ℝ) V = 0 := by simp [frobInner]
    rw [h0] at hq
    have hsum_nn : 0 ≤ 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, (frobInner V (S m).feat) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hf0 : frobNormSq V = 0 := by
      nlinarith [frobNormSq_nonneg V]
    exact (frobNormSq_matrix_eq_zero_iff V).mp hf0
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The unique empirical ridge minimizer `W_emp*(S, λ) = H_S⁻¹(b_S)` over `B` finite prompts. -/
def empRidgeMinimizer {d N B : ℕ} (S : Fin B → ICLPrompt d N) {lam : ℝ} (hlam : 0 < lam) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Equiv.ofBijective (empRidgeHessian S lam) (empRidgeHessian_bijective S hlam)).symm
    (empRidgeRhs S)

theorem empRidgeGrad_minimizer {d N B : ℕ} (S : Fin B → ICLPrompt d N)
    {lam : ℝ} (hlam : 0 < lam) :
    empRidgeGrad S lam (empRidgeMinimizer S hlam) = 0 := by
  rw [empRidgeGrad_eq_hessian_sub]
  have happ : empRidgeHessian S lam (empRidgeMinimizer S hlam) = empRidgeRhs S :=
    (Equiv.ofBijective (empRidgeHessian S lam) (empRidgeHessian_bijective S hlam)).apply_symm_apply _
  rw [happ, sub_self]

/-- Exact strong-convexity optimality gap around `empRidgeMinimizer`:
`L_emp(S, λ, W) ≥ L_emp(S, λ, W*) + (λ / 2) * ‖W - W*‖_F²`. -/
theorem empRidgeLoss_ge_minimizer_add_strongConvex {d N B : ℕ} (S : Fin B → ICLPrompt d N)
    {lam : ℝ} (hlam : 0 < lam) (W : Matrix (Fin d) (Fin d) ℝ) :
    empRidgeLoss S lam (empRidgeMinimizer S hlam) +
        (lam / 2) * frobNormSq (W - empRidgeMinimizer S hlam) ≤
      empRidgeLoss S lam W := by
  have hexp := empRidgeLoss_quadratic_expansion S lam (empRidgeMinimizer S hlam)
    (W - empRidgeMinimizer S hlam)
  rw [add_sub_cancel, empRidgeGrad_minimizer, frobInner_empRidgeHessian_self] at hexp
  have h0 : frobInner (0 : Matrix (Fin d) (Fin d) ℝ) (W - empRidgeMinimizer S hlam) = 0 := by
    simp [frobInner]
  rw [h0, add_zero] at hexp
  have hsum_nn : 0 ≤ 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, (frobInner (W - empRidgeMinimizer S hlam) (S m).feat) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Empirical smoothness constant `L_S = λ + (2 / B) * ∑_m ‖Φ_m‖_F²`. -/
def empSmoothness {d N B : ℕ} (S : Fin B → ICLPrompt d N) (lam : ℝ) : ℝ :=
  lam + 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobNormSq (S m).feat

/-- **Elementary Cauchy-Schwarz Operator-Norm Lemma (Zero Spectral Theorem Needed!):**
for every matrix `V`, `‖H_S V‖_F² ≤ empSmoothness S lam * ⟪H_S V, V⟫_F`! -/
theorem frobNormSq_empRidgeHessian_le {d N B : ℕ} (S : Fin B → ICLPrompt d N)
    {lam : ℝ} (hlam : 0 < lam) (V : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq (empRidgeHessian S lam V) ≤
      empSmoothness S lam * frobInner (empRidgeHessian S lam V) V := by
  rw [frobInner_empRidgeHessian_self]
  -- Entrywise Cauchy-Schwarz over `Fin (B + 1)` indexing `{0 = λ term} ∪ {1..B = prompt terms}`
  let cB : ℝ := 2 * (B : ℝ)⁻¹
  have hcB_nn : 0 ≤ cB := by dsimp [cB]; positivity
  let u : Fin d → Fin d → Option (Fin B) → ℝ := fun a b o =>
    match o with
    | none => Real.sqrt lam * V a b
    | some m =>
      if frobNormSq (S m).feat = 0 then 0
      else Real.sqrt cB * (frobInner V (S m).feat / Real.sqrt (frobNormSq (S m).feat)) * (S m).feat a b
  let v : Option (Fin B) → ℝ := fun o =>
    match o with
    | none => Real.sqrt lam
    | some m => Real.sqrt cB * Real.sqrt (frobNormSq (S m).feat)
  have hentry : ∀ a b : Fin d,
      empRidgeHessian S lam V a b = ∑ o : Option (Fin B), v o * u a b o := by
    intro a b
    rw [Fintype.sum_option]
    unfold empRidgeHessian
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, u, v]
    have hnone : Real.sqrt lam * (Real.sqrt lam * V a b) = lam * V a b := by
      rw [← mul_assoc, Real.mul_self_sqrt hlam.le]
    have hsome : ∀ m : Fin B,
        (Real.sqrt cB * Real.sqrt (frobNormSq (S m).feat)) *
          (if frobNormSq (S m).feat = 0 then 0
           else Real.sqrt cB * (frobInner V (S m).feat / Real.sqrt (frobNormSq (S m).feat)) *
             (S m).feat a b) =
        cB * (frobInner V (S m).feat * (S m).feat a b) := by
      intro m
      by_cases hf : frobNormSq (S m).feat = 0
      · have hPhi0 : (S m).feat = 0 := (frobNormSq_matrix_eq_zero_iff _).mp hf
        simp [hPhi0]
      · simp only [hf, ↓reduceIte]
        have hf_pos : 0 < frobNormSq (S m).feat :=
          lt_of_le_of_ne (frobNormSq_nonneg _) (Ne.symm hf)
        have hsq_ne : Real.sqrt (frobNormSq (S m).feat) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
        have hsq_cB : Real.sqrt cB * Real.sqrt cB = cB := Real.mul_self_sqrt hcB_nn
        calc
          (Real.sqrt cB * Real.sqrt (frobNormSq (S m).feat)) *
              (Real.sqrt cB * (frobInner V (S m).feat / Real.sqrt (frobNormSq (S m).feat)) *
                (S m).feat a b)
              = (Real.sqrt cB * Real.sqrt cB) *
                (Real.sqrt (frobNormSq (S m).feat) *
                  (frobInner V (S m).feat / Real.sqrt (frobNormSq (S m).feat))) *
                (S m).feat a b := by ring
          _ = cB * frobInner V (S m).feat * (S m).feat a b := by
                rw [hsq_cB, mul_div_cancel₀ _ hsq_ne]
          _ = cB * (frobInner V (S m).feat * (S m).feat a b) := by ring
    simp_rw [hsome, ← Finset.mul_sum]
    rw [hnone]
    dsimp only [cB]; ring
  have hv_sq : ∑ o : Option (Fin B), (v o) ^ 2 = empSmoothness S lam := by
    rw [Fintype.sum_option]
    unfold empSmoothness
    simp only [v, Real.sq_sqrt hlam.le, mul_pow, Real.sq_sqrt hcB_nn, ← Finset.mul_sum]
    dsimp only [cB]
    congr 2
    refine Finset.sum_congr rfl fun m _ => Real.sq_sqrt (frobNormSq_nonneg _)
  have hu_sq : ∑ a : Fin d, ∑ b : Fin d, ∑ o : Option (Fin B), (u a b o) ^ 2 =
      lam * frobNormSq V + cB * ∑ m : Fin B, (frobInner V (S m).feat) ^ 2 := by
    have hswap : (∑ a : Fin d, ∑ b : Fin d, ∑ o : Option (Fin B), (u a b o) ^ 2) =
        ∑ o : Option (Fin B), ∑ a : Fin d, ∑ b : Fin d, (u a b o) ^ 2 := by
      calc (∑ a : Fin d, ∑ b : Fin d, ∑ o : Option (Fin B), (u a b o) ^ 2)
          = ∑ a : Fin d, ∑ o : Option (Fin B), ∑ b : Fin d, (u a b o) ^ 2 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ o : Option (Fin B), ∑ a : Fin d, ∑ b : Fin d, (u a b o) ^ 2 := Finset.sum_comm
    rw [hswap, Fintype.sum_option]
    congr 1
    · unfold frobNormSq
      simp only [u, mul_pow, Real.sq_sqrt hlam.le, ← Finset.mul_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hf : frobNormSq (S m).feat = 0
      · have hPhi0 : (S m).feat = 0 := (frobNormSq_matrix_eq_zero_iff _).mp hf
        have hi0 : frobInner V (S m).feat = 0 := by simp [frobInner, hPhi0]
        simp [u, hf, hi0]
      · have hf_pos : 0 < frobNormSq (S m).feat :=
          lt_of_le_of_ne (frobNormSq_nonneg _) (Ne.symm hf)
        have hterm : ∀ a b : Fin d, (u a b (some m)) ^ 2 =
            (cB * (frobInner V (S m).feat) ^ 2 / frobNormSq (S m).feat) * ((S m).feat a b) ^ 2 := by
          intro a b
          simp only [u, hf, ↓reduceIte, mul_pow, div_pow, Real.sq_sqrt hcB_nn]
          rw [Real.sq_sqrt (frobNormSq_nonneg ((S m).feat : Fin d → Fin d → ℝ))]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        change (cB * (frobInner V (S m).feat) ^ 2 / frobNormSq (S m).feat) *
            frobNormSq (S m).feat = cB * (frobInner V (S m).feat) ^ 2
        exact div_mul_cancel₀ _ hf_pos.ne'
  unfold frobNormSq
  calc
    (∑ a : Fin d, ∑ b : Fin d, (empRidgeHessian S lam V a b) ^ 2)
        ≤ ∑ a : Fin d, ∑ b : Fin d,
            (∑ o : Option (Fin B), (v o) ^ 2) * (∑ o : Option (Fin B), (u a b o) ^ 2) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [hentry a b]
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (u a b)
    _ = (∑ o : Option (Fin B), (v o) ^ 2) *
          (∑ a : Fin d, ∑ b : Fin d, ∑ o : Option (Fin B), (u a b o) ^ 2) := by
          simp_rw [← Finset.mul_sum]
    _ = empSmoothness S lam *
          (2 * (B : ℝ)⁻¹ * (∑ m : Fin B, (frobInner V (S m).feat) ^ 2) + lam * frobNormSq V) := by
          rw [hv_sq, hu_sq]
          dsimp only [cB]
          ring

/-- Zero-initialized multi-step empirical ridge GD trajectory over `B` finite prompts. -/
def empRidgeGDTraj {d N B : ℕ} (S : Fin B → ICLPrompt d N) (lam η : ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 0
  | t + 1 => empRidgeGDTraj S lam η t - η • empRidgeGrad S lam (empRidgeGDTraj S lam η t)

/-- **Theorem 4B (Zero-Initialized Finite-`B` Empirical Ridge GD Geometric Convergence):**
for ANY dataset `S : Fin B → ICLPrompt d N`, ridge `lam > 0`, and step size `0 < η` with
`η * empSmoothness S lam ≤ 1`, starting from `W₀ = 0`:
`frobNormSq (empRidgeGDTraj S lam η t - empRidgeMinimizer S hlam) ≤ (1 - η * lam)^t * frobNormSq (empRidgeMinimizer S hlam)`. -/
theorem empRidgeGDTraj_convergence {d N B : ℕ} (S : Fin B → ICLPrompt d N)
    {lam η : ℝ} (hlam : 0 < lam) (hη0 : 0 < η) (hηL : η * empSmoothness S lam ≤ 1) (t : ℕ) :
    frobNormSq (empRidgeGDTraj S lam η t - empRidgeMinimizer S hlam) ≤
      (1 - η * lam) ^ t * frobNormSq (empRidgeMinimizer S hlam) := by
  have h1step : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      frobNormSq ((W - η • empRidgeGrad S lam W) - empRidgeMinimizer S hlam) ≤
        (1 - η * lam) * frobNormSq (W - empRidgeMinimizer S hlam) := by
    intro W
    set Δ := W - empRidgeMinimizer S hlam
    have hgrad_Δ : empRidgeGrad S lam W = empRidgeHessian S lam Δ := by
      have h1 := empRidgeGrad_eq_hessian_sub S lam W
      have h2 := empRidgeGrad_eq_hessian_sub S lam (empRidgeMinimizer S hlam)
      rw [empRidgeGrad_minimizer] at h2
      have hrhs : empRidgeRhs S = empRidgeHessian S lam (empRidgeMinimizer S hlam) :=
        (sub_eq_zero.mp h2.symm).symm
      rw [h1, hrhs, ← map_sub]
    have hnext : (W - η • empRidgeGrad S lam W) - empRidgeMinimizer S hlam =
        Δ - η • empRidgeHessian S lam Δ := by
      rw [hgrad_Δ]; ext a b; simp [Δ]; ring
    rw [hnext]
    have hexp : frobNormSq (Δ - η • empRidgeHessian S lam Δ) =
        frobNormSq Δ - 2 * η * frobInner (empRidgeHessian S lam Δ) Δ +
          η ^ 2 * frobNormSq (empRidgeHessian S lam Δ) := by
      unfold frobNormSq frobInner
      have hrow : ∀ a : Fin d,
          (∑ b : Fin d, ((Δ - η • empRidgeHessian S lam Δ) a b) ^ 2) =
          (∑ b : Fin d, (Δ a b) ^ 2) -
            2 * η * (∑ b : Fin d, empRidgeHessian S lam Δ a b * Δ a b) +
            η ^ 2 * ∑ b : Fin d, (empRidgeHessian S lam Δ a b) ^ 2 := by
        intro a
        have hpt : ∀ b : Fin d, ((Δ - η • empRidgeHessian S lam Δ) a b) ^ 2 =
            (Δ a b) ^ 2 - 2 * η * (empRidgeHessian S lam Δ a b * Δ a b) +
              η ^ 2 * (empRidgeHessian S lam Δ a b) ^ 2 := by
          intro b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp]
    have hop := frobNormSq_empRidgeHessian_le S hlam Δ
    have hq_lb : lam * frobNormSq Δ ≤ frobInner (empRidgeHessian S lam Δ) Δ := by
      rw [frobInner_empRidgeHessian_self]
      have hnn : 0 ≤ 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, (frobInner Δ (S m).feat) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    have hq_nn : 0 ≤ frobInner (empRidgeHessian S lam Δ) Δ :=
      le_trans (mul_nonneg hlam.le (frobNormSq_nonneg _)) hq_lb
    have hη2 : η ^ 2 * frobNormSq (empRidgeHessian S lam Δ) ≤
        η * frobInner (empRidgeHessian S lam Δ) Δ := by
      calc η ^ 2 * frobNormSq (empRidgeHessian S lam Δ)
          ≤ η ^ 2 * (empSmoothness S lam * frobInner (empRidgeHessian S lam Δ) Δ) :=
            mul_le_mul_of_nonneg_left hop (sq_nonneg η)
        _ = (η * empSmoothness S lam) * (η * frobInner (empRidgeHessian S lam Δ) Δ) := by ring
        _ ≤ 1 * (η * frobInner (empRidgeHessian S lam Δ) Δ) :=
            mul_le_mul_of_nonneg_right hηL (mul_nonneg hη0.le hq_nn)
        _ = η * frobInner (empRidgeHessian S lam Δ) Δ := one_mul _
    nlinarith
  induction t with
  | zero =>
    simp [empRidgeGDTraj, frobNormSq]
  | succ k ih =>
    have hηlam_le1 : η * lam ≤ 1 := by
      have hlam_le : lam ≤ empSmoothness S lam := by
        unfold empSmoothness
        have hnn : 0 ≤ 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobNormSq (S m).feat :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
        linarith
      exact (mul_le_mul_of_nonneg_left hlam_le hη0.le).trans hηL
    calc frobNormSq (empRidgeGDTraj S lam η (k + 1) - empRidgeMinimizer S hlam)
        ≤ (1 - η * lam) * frobNormSq (empRidgeGDTraj S lam η k - empRidgeMinimizer S hlam) :=
          h1step _
      _ ≤ (1 - η * lam) * ((1 - η * lam) ^ k * frobNormSq (empRidgeMinimizer S hlam)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - η * lam) ^ (k + 1) * frobNormSq (empRidgeMinimizer S hlam) := by
          rw [pow_succ', mul_assoc]

/-- Bounded prompt-space specification `(R_Φ, R_y)` for uniform stability and generalization. -/
structure BoundedPromptSpace (d N : ℕ) (Z : Type*) where
  toPrompt : Z → ICLPrompt d N
  R_Φ : ℝ
  R_y : ℝ
  hRΦ : 0 ≤ R_Φ
  hRy : 0 ≤ R_y
  feat_le : ∀ z : Z, frobNormSq (toPrompt z).feat ≤ R_Φ ^ 2
  target_le : ∀ z : Z, |(toPrompt z).yq| ≤ R_y

/-- Parameter norm bound `R_W = √(2 / λ) * R_y` for the ridge minimizer on a bounded prompt space. -/
def BoundedPromptSpace.radiusW {d N : ℕ} {Z : Type*} (bp : BoundedPromptSpace d N Z) (lam : ℝ) : ℝ :=
  Real.sqrt (2 / lam) * bp.R_y

/-- Loss Lipschitz constant `L_loss = 2 * (R_Φ * R_W + R_y) * R_Φ` on the ridge solution ball. -/
def BoundedPromptSpace.lossLip {d N : ℕ} {Z : Type*} (bp : BoundedPromptSpace d N Z) (lam : ℝ) : ℝ :=
  2 * (bp.R_Φ * bp.radiusW lam + bp.R_y) * bp.R_Φ

theorem empRidgeMinimizer_frobNormSq_le {d N B : ℕ} {Z : Type*} (hB : 1 ≤ B)
    (bp : BoundedPromptSpace d N Z) (S : Fin B → Z) {lam : ℝ} (hlam : 0 < lam) :
    frobNormSq (empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam) ≤ (bp.radiusW lam) ^ 2 := by
  let Sp : Fin B → ICLPrompt d N := fun m => bp.toPrompt (S m)
  have hopt := empRidgeLoss_ge_minimizer_add_strongConvex Sp hlam 0
  have hloss0 : empRidgeLoss Sp lam 0 ≤ bp.R_y ^ 2 := by
    unfold empRidgeLoss
    have h0 : frobNormSq (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := (frobNormSq_matrix_eq_zero_iff 0).mpr rfl
    rw [h0, mul_zero, add_zero]
    have hterm : ∀ m : Fin B, iclPromptLoss 0 (Sp m) ≤ bp.R_y ^ 2 := by
      intro m
      rw [iclPromptLoss_eq_frobInner]
      have hi0 : frobInner (0 : Matrix (Fin d) (Fin d) ℝ) (Sp m).feat = 0 := by simp [frobInner]
      rw [hi0, zero_sub, neg_sq]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bp.target_le (S m)) 2
    have hsum : (∑ m : Fin B, iclPromptLoss 0 (Sp m)) ≤ (B : ℝ) * bp.R_y ^ 2 := by
      calc (∑ m : Fin B, iclPromptLoss 0 (Sp m))
          ≤ ∑ _m : Fin B, bp.R_y ^ 2 := Finset.sum_le_sum fun m _ => hterm m
        _ = (B : ℝ) * bp.R_y ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (B : ℝ)⁻¹ * ∑ m : Fin B, iclPromptLoss 0 (Sp m)
        ≤ (B : ℝ)⁻¹ * ((B : ℝ) * bp.R_y ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = bp.R_y ^ 2 := by field_simp [hBne]
  have hloss_nn : 0 ≤ empRidgeLoss Sp lam (empRidgeMinimizer Sp hlam) := by
    unfold empRidgeLoss
    have h1 : 0 ≤ (B : ℝ)⁻¹ * ∑ m : Fin B, iclPromptLoss (empRidgeMinimizer Sp hlam) (Sp m) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : 0 ≤ (lam / 2) * frobNormSq (empRidgeMinimizer Sp hlam) :=
      mul_nonneg (by positivity) (frobNormSq_nonneg _)
    linarith
  have hsub0 : frobNormSq ((0 - empRidgeMinimizer Sp hlam : Matrix (Fin d) (Fin d) ℝ) : Fin d → Fin d → ℝ) =
      frobNormSq (empRidgeMinimizer Sp hlam : Fin d → Fin d → ℝ) := by
    unfold frobNormSq; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub, neg_sq]
  rw [hsub0] at hopt
  have hle_ry : (lam / 2) * frobNormSq (empRidgeMinimizer Sp hlam) ≤ bp.R_y ^ 2 := by linarith
  unfold BoundedPromptSpace.radiusW
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hle_ry (show (0 : ℝ) ≤ 2 / lam by positivity)
  have hcancel : (2 / lam) * ((lam / 2) * frobNormSq (empRidgeMinimizer Sp hlam)) =
      frobNormSq (empRidgeMinimizer Sp hlam) := by
    field_simp [hlam.ne']
  linarith

/-- Pointwise loss Lipschitz bound on the ridge ball `‖W‖_F ≤ R_W`. -/
theorem iclPromptLoss_lipschitz_on_ball {d N : ℕ} {Z : Type*}
    (bp : BoundedPromptSpace d N Z) (lam : ℝ)
    {W₁ W₂ : Matrix (Fin d) (Fin d) ℝ}
    (hW₁ : frobNormSq W₁ ≤ (bp.radiusW lam) ^ 2)
    (hW₂ : frobNormSq W₂ ≤ (bp.radiusW lam) ^ 2)
    (z : Z) :
    |iclPromptLoss W₁ (bp.toPrompt z) - iclPromptLoss W₂ (bp.toPrompt z)| ≤
      bp.lossLip lam * Real.sqrt (frobNormSq (W₁ - W₂)) := by
  rw [iclPromptLoss_eq_frobInner, iclPromptLoss_eq_frobInner]
  have hRW_nn : 0 ≤ bp.radiusW lam := mul_nonneg (Real.sqrt_nonneg _) bp.hRy
  have hΦ_le : Real.sqrt (frobNormSq (bp.toPrompt z).feat) ≤ bp.R_Φ :=
    (Real.sqrt_le_left bp.hRΦ).mpr (bp.feat_le z)
  have hcs_abs : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      |frobInner A (bp.toPrompt z).feat| ≤ Real.sqrt (frobNormSq A) * bp.R_Φ := by
    intro A
    have hcs := frobInner_cauchy_schwarz A (bp.toPrompt z).feat
    have h1 : |frobInner A (bp.toPrompt z).feat| ≤
        Real.sqrt (frobNormSq A * frobNormSq (bp.toPrompt z).feat) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_mul (frobNormSq_nonneg A)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hΦ_le (Real.sqrt_nonneg _))
  have hres_le : ∀ W : Matrix (Fin d) (Fin d) ℝ, frobNormSq W ≤ (bp.radiusW lam) ^ 2 →
      |frobInner W (bp.toPrompt z).feat - (bp.toPrompt z).yq| ≤ bp.R_Φ * bp.radiusW lam + bp.R_y := by
    intro W hW
    have hW_sqrt : Real.sqrt (frobNormSq W) ≤ bp.radiusW lam :=
      (Real.sqrt_le_left hRW_nn).mpr hW
    calc |frobInner W (bp.toPrompt z).feat - (bp.toPrompt z).yq|
        ≤ |frobInner W (bp.toPrompt z).feat| + |(bp.toPrompt z).yq| := abs_sub _ _
      _ ≤ Real.sqrt (frobNormSq W) * bp.R_Φ + bp.R_y := add_le_add (hcs_abs W) (bp.target_le z)
      _ ≤ bp.radiusW lam * bp.R_Φ + bp.R_y := by
          linarith [mul_le_mul_of_nonneg_right hW_sqrt bp.hRΦ]
      _ = bp.R_Φ * bp.radiusW lam + bp.R_y := by ring
  have hdiff_in : frobInner W₁ (bp.toPrompt z).feat - frobInner W₂ (bp.toPrompt z).feat =
      frobInner (W₁ - W₂) (bp.toPrompt z).feat := by
    unfold frobInner; simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hsq_diff : (frobInner W₁ (bp.toPrompt z).feat - (bp.toPrompt z).yq) ^ 2 -
      (frobInner W₂ (bp.toPrompt z).feat - (bp.toPrompt z).yq) ^ 2 =
      ((frobInner W₁ (bp.toPrompt z).feat - (bp.toPrompt z).yq) +
        (frobInner W₂ (bp.toPrompt z).feat - (bp.toPrompt z).yq)) *
      frobInner (W₁ - W₂) (bp.toPrompt z).feat := by
    rw [← hdiff_in]; ring
  rw [hsq_diff, abs_mul]
  have hsum_abs : |(frobInner W₁ (bp.toPrompt z).feat - (bp.toPrompt z).yq) +
      (frobInner W₂ (bp.toPrompt z).feat - (bp.toPrompt z).yq)| ≤
      2 * (bp.R_Φ * bp.radiusW lam + bp.R_y) := by
    calc |(frobInner W₁ (bp.toPrompt z).feat - (bp.toPrompt z).yq) +
            (frobInner W₂ (bp.toPrompt z).feat - (bp.toPrompt z).yq)|
        ≤ |frobInner W₁ (bp.toPrompt z).feat - (bp.toPrompt z).yq| +
          |frobInner W₂ (bp.toPrompt z).feat - (bp.toPrompt z).yq| := abs_add_le _ _
      _ ≤ (bp.R_Φ * bp.radiusW lam + bp.R_y) + (bp.R_Φ * bp.radiusW lam + bp.R_y) :=
          add_le_add (hres_le W₁ hW₁) (hres_le W₂ hW₂)
      _ = 2 * (bp.R_Φ * bp.radiusW lam + bp.R_y) := by ring
  have hlip_nn : 0 ≤ 2 * (bp.R_Φ * bp.radiusW lam + bp.R_y) := by
    have := mul_nonneg bp.hRΦ hRW_nn; linarith [bp.hRy]
  unfold BoundedPromptSpace.lossLip
  calc |(frobInner W₁ (bp.toPrompt z).feat - (bp.toPrompt z).yq) +
          (frobInner W₂ (bp.toPrompt z).feat - (bp.toPrompt z).yq)| *
        |frobInner (W₁ - W₂) (bp.toPrompt z).feat|
      ≤ (2 * (bp.R_Φ * bp.radiusW lam + bp.R_y)) * (Real.sqrt (frobNormSq (W₁ - W₂)) * bp.R_Φ) :=
        mul_le_mul hsum_abs (hcs_abs (W₁ - W₂)) (abs_nonneg _) hlip_nn
    _ = 2 * (bp.R_Φ * bp.radiusW lam + bp.R_y) * bp.R_Φ * Real.sqrt (frobNormSq (W₁ - W₂)) := by
        ring


/-- **Theorem 4C (Exact `O(1 / (λ * B))` Uniform Replace-One Stability of Ridge ICL ERM):**
on any bounded prompt space `bp`, replacing ANY single meta-training prompt in `S` shifts the
ridge empirical minimizer by at most `2 * L_loss / (λ * B)` in Frobenius norm and shifts its loss
on any test prompt by at most `2 * L_loss² / (λ * B)` (`Assumptions.Joint.UniformReplaceOneStable`)! -/
theorem empRidgeMinimizer_uniformReplaceOneStable {d N B : ℕ} {Z : Type*} (hB : 1 ≤ B)
    (bp : BoundedPromptSpace d N Z) {lam : ℝ} (hlam : 0 < lam) :
    UniformReplaceOneStable
      (fun S : Fin B → Z => empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam)
      (fun W z => iclPromptLoss W (bp.toPrompt z))
      (2 * (bp.lossLip lam) ^ 2 / (lam * (B : ℝ))) := by
  intro S m₀ z' z
  let S₁ : Fin B → ICLPrompt d N := fun m => bp.toPrompt (S m)
  let S₂ : Fin B → ICLPrompt d N := fun m => bp.toPrompt (Function.update S m₀ z' m)
  let W₁ := empRidgeMinimizer S₁ hlam
  let W₂ := empRidgeMinimizer S₂ hlam
  have hW₁_rad := empRidgeMinimizer_frobNormSq_le hB bp S hlam
  have hW₂_rad := empRidgeMinimizer_frobNormSq_le hB bp (Function.update S m₀ z') hlam
  have hsc₁ := empRidgeLoss_ge_minimizer_add_strongConvex S₁ hlam W₂
  have hsc₂ := empRidgeLoss_ge_minimizer_add_strongConvex S₂ hlam W₁
  have hsym : frobNormSq (W₂ - W₁) = frobNormSq (W₁ - W₂) := by
    unfold frobNormSq; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      simp only [Matrix.sub_apply]; ring
  rw [hsym] at hsc₁
  -- Adding strong convexity at `S₁` and `S₂` cancels all prompts `m ≠ m₀`!
  have hdiff_cancel :
      (empRidgeLoss S₁ lam W₂ - empRidgeLoss S₁ lam W₁) +
        (empRidgeLoss S₂ lam W₁ - empRidgeLoss S₂ lam W₂) =
      (B : ℝ)⁻¹ * ((iclPromptLoss W₂ (bp.toPrompt (S m₀)) - iclPromptLoss W₁ (bp.toPrompt (S m₀))) +
        (iclPromptLoss W₁ (bp.toPrompt z') - iclPromptLoss W₂ (bp.toPrompt z'))) := by
    unfold empRidgeLoss
    have hsum_eq :
        ((∑ m : Fin B, iclPromptLoss W₂ (S₁ m)) - (∑ m : Fin B, iclPromptLoss W₁ (S₁ m))) +
        ((∑ m : Fin B, iclPromptLoss W₁ (S₂ m)) - (∑ m : Fin B, iclPromptLoss W₂ (S₂ m))) =
        (iclPromptLoss W₂ (bp.toPrompt (S m₀)) - iclPromptLoss W₁ (bp.toPrompt (S m₀))) +
        (iclPromptLoss W₁ (bp.toPrompt z') - iclPromptLoss W₂ (bp.toPrompt z')) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hpt : ∀ m : Fin B,
          (iclPromptLoss W₂ (S₁ m) - iclPromptLoss W₁ (S₁ m)) +
            (iclPromptLoss W₁ (S₂ m) - iclPromptLoss W₂ (S₂ m)) =
          if m = m₀ then
            (iclPromptLoss W₂ (bp.toPrompt (S m₀)) - iclPromptLoss W₁ (bp.toPrompt (S m₀))) +
              (iclPromptLoss W₁ (bp.toPrompt z') - iclPromptLoss W₂ (bp.toPrompt z'))
          else 0 := by
        intro m
        by_cases hm : m = m₀
        · subst hm; simp [S₁, S₂, Function.update_self]
        · simp only [hm, ↓reduceIte, S₁, S₂, Function.update_of_ne hm]; ring
      simp_rw [hpt]; simp
    calc ((B : ℝ)⁻¹ * ∑ m : Fin B, iclPromptLoss W₂ (S₁ m) + lam / 2 * frobNormSq W₂ -
            ((B : ℝ)⁻¹ * ∑ m : Fin B, iclPromptLoss W₁ (S₁ m) + lam / 2 * frobNormSq W₁)) +
          ((B : ℝ)⁻¹ * ∑ m : Fin B, iclPromptLoss W₁ (S₂ m) + lam / 2 * frobNormSq W₁ -
            ((B : ℝ)⁻¹ * ∑ m : Fin B, iclPromptLoss W₂ (S₂ m) + lam / 2 * frobNormSq W₂))
        = (B : ℝ)⁻¹ * (((∑ m : Fin B, iclPromptLoss W₂ (S₁ m)) -
              (∑ m : Fin B, iclPromptLoss W₁ (S₁ m))) +
            ((∑ m : Fin B, iclPromptLoss W₁ (S₂ m)) -
              (∑ m : Fin B, iclPromptLoss W₂ (S₂ m)))) := by ring
      _ = _ := by rw [hsum_eq]
  have hlip₁ := iclPromptLoss_lipschitz_on_ball bp lam hW₁_rad hW₂_rad (S m₀)
  have hlip₂ := iclPromptLoss_lipschitz_on_ball bp lam hW₁_rad hW₂_rad z'
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_sq : lam * frobNormSq (W₁ - W₂) ≤
      (2 * bp.lossLip lam / (B : ℝ)) * Real.sqrt (frobNormSq (W₁ - W₂)) := by
    have h1 : lam * frobNormSq (W₁ - W₂) ≤
        (empRidgeLoss S₁ lam W₂ - empRidgeLoss S₁ lam W₁) +
          (empRidgeLoss S₂ lam W₁ - empRidgeLoss S₂ lam W₂) := by linarith
    rw [hdiff_cancel] at h1
    have h2 : (iclPromptLoss W₂ (bp.toPrompt (S m₀)) - iclPromptLoss W₁ (bp.toPrompt (S m₀))) +
        (iclPromptLoss W₁ (bp.toPrompt z') - iclPromptLoss W₂ (bp.toPrompt z')) ≤
        2 * bp.lossLip lam * Real.sqrt (frobNormSq (W₁ - W₂)) := by
      have ha₁ : iclPromptLoss W₂ (bp.toPrompt (S m₀)) - iclPromptLoss W₁ (bp.toPrompt (S m₀)) ≤
          bp.lossLip lam * Real.sqrt (frobNormSq (W₁ - W₂)) := by
        rw [abs_sub_comm] at hlip₁; exact (abs_le.mp hlip₁).2
      have ha₂ : iclPromptLoss W₁ (bp.toPrompt z') - iclPromptLoss W₂ (bp.toPrompt z') ≤
          bp.lossLip lam * Real.sqrt (frobNormSq (W₁ - W₂)) := (abs_le.mp hlip₂).2
      linarith
    calc lam * frobNormSq (W₁ - W₂)
        ≤ (B : ℝ)⁻¹ * (2 * bp.lossLip lam * Real.sqrt (frobNormSq (W₁ - W₂))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (2 * bp.lossLip lam / (B : ℝ)) * Real.sqrt (frobNormSq (W₁ - W₂)) := by ring
  have hparam_stab : Real.sqrt (frobNormSq (W₁ - W₂)) ≤ 2 * bp.lossLip lam / (lam * (B : ℝ)) := by
    by_cases h0 : Real.sqrt (frobNormSq (W₁ - W₂)) = 0
    · rw [h0]
      have hlip_nn : 0 ≤ bp.lossLip lam := by
        unfold BoundedPromptSpace.lossLip BoundedPromptSpace.radiusW
        have := mul_nonneg (Real.sqrt_nonneg (2 / lam)) bp.hRy
        have := mul_nonneg bp.hRΦ this
        exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [bp.hRy])) bp.hRΦ
      positivity
    · have hpos : 0 < Real.sqrt (frobNormSq (W₁ - W₂)) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hlam_sq' : (lam * Real.sqrt (frobNormSq (W₁ - W₂))) * Real.sqrt (frobNormSq (W₁ - W₂)) ≤
          (2 * bp.lossLip lam / (B : ℝ)) * Real.sqrt (frobNormSq (W₁ - W₂)) := by
        calc (lam * Real.sqrt (frobNormSq (W₁ - W₂))) * Real.sqrt (frobNormSq (W₁ - W₂))
            = lam * (Real.sqrt (frobNormSq (W₁ - W₂)) * Real.sqrt (frobNormSq (W₁ - W₂))) := by ring
          _ = lam * frobNormSq (W₁ - W₂) := by
                rw [Real.mul_self_sqrt (frobNormSq_nonneg ((W₁ - W₂ : Matrix (Fin d) (Fin d) ℝ) : Fin d → Fin d → ℝ))]
          _ ≤ (2 * bp.lossLip lam / (B : ℝ)) * Real.sqrt (frobNormSq (W₁ - W₂)) := hlam_sq
      have hcancel : lam * Real.sqrt (frobNormSq (W₁ - W₂)) ≤ 2 * bp.lossLip lam / (B : ℝ) :=
        le_of_mul_le_mul_right hlam_sq' hpos
      rw [le_div_iff₀ (mul_pos hlam hBpos)]
      have hBmul := (le_div_iff₀ hBpos).mp hcancel
      linarith
  have hlip_z := iclPromptLoss_lipschitz_on_ball bp lam hW₁_rad hW₂_rad z
  have hlip_nn : 0 ≤ bp.lossLip lam := by
    unfold BoundedPromptSpace.lossLip BoundedPromptSpace.radiusW
    have := mul_nonneg (Real.sqrt_nonneg (2 / lam)) bp.hRy
    have := mul_nonneg bp.hRΦ this
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [bp.hRy])) bp.hRΦ
  calc |iclPromptLoss W₁ (bp.toPrompt z) - iclPromptLoss W₂ (bp.toPrompt z)|
      ≤ bp.lossLip lam * Real.sqrt (frobNormSq (W₁ - W₂)) := hlip_z
    _ ≤ bp.lossLip lam * (2 * bp.lossLip lam / (lam * (B : ℝ))) :=
        mul_le_mul_of_nonneg_left hparam_stab hlip_nn
    _ = 2 * (bp.lossLip lam) ^ 2 / (lam * (B : ℝ)) := by ring


/-! ### General Measurable-Space Measurability & Integrability for Ridge ICL GD -/

/-- Entrywise measurability of `k`-step empirical ridge GD on ANY measurable prompt space `Z`. -/
theorem measurable_empRidgeGDTraj_entry {d N B : ℕ} {Z : Type*} [MeasurableSpace Z]
    (bp : BoundedPromptSpace d N Z)
    (hmeas_feat : ∀ a b : Fin d, Measurable (fun z : Z => (bp.toPrompt z).feat a b))
    (hmeas_yq : Measurable (fun z : Z => (bp.toPrompt z).yq))
    (lam η : ℝ) :
    ∀ (k : ℕ) (a b : Fin d),
      Measurable (fun S : Fin B → Z => empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η k a b) := by
  intro k
  induction k with
  | zero =>
      intro a b
      simp [empRidgeGDTraj]
  | succ k ih =>
      intro a b
      have hgrad : Measurable (fun S : Fin B → Z =>
          empRidgeGrad (fun m => bp.toPrompt (S m)) lam
            (empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η k) a b) := by
        have hrew : (fun S : Fin B → Z =>
            empRidgeGrad (fun m => bp.toPrompt (S m)) lam
              (empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η k) a b) =
            fun S =>
              (2 * (B : ℝ)⁻¹) *
                (∑ m : Fin B,
                  ((∑ a' : Fin d, ∑ b' : Fin d,
                      empRidgeGDTraj (fun m' => bp.toPrompt (S m')) lam η k a' b' *
                        (bp.toPrompt (S m)).feat a' b') -
                    (bp.toPrompt (S m)).yq) * (bp.toPrompt (S m)).feat a b) +
              lam * empRidgeGDTraj (fun m' => bp.toPrompt (S m')) lam η k a b := by
          funext S
          unfold empRidgeGrad frobInner
          simp only [Matrix.of_apply]
        rw [hrew]
        refine Measurable.add ?_ ((ih a b).const_mul lam)
        refine Measurable.const_mul ?_ (2 * (B : ℝ)⁻¹)
        refine Finset.measurable_sum Finset.univ fun m _ => Measurable.mul ?_
          ((hmeas_feat a b).comp (measurable_pi_apply m))
        refine Measurable.sub ?_ (hmeas_yq.comp (measurable_pi_apply m))
        refine Finset.measurable_sum Finset.univ fun a' _ =>
          Finset.measurable_sum Finset.univ fun b' _ =>
            (ih a' b').mul ((hmeas_feat a' b').comp (measurable_pi_apply m))
      have hstep : (fun S : Fin B → Z =>
          empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η (k + 1) a b) =
          fun S => empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η k a b -
            η * empRidgeGrad (fun m => bp.toPrompt (S m)) lam
              (empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η k) a b := by
        funext S
        simp [empRidgeGDTraj, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hstep]
      exact (ih a b).sub (hgrad.const_mul η)

/-- **Automatic Measurability of `empRidgeMinimizer` on Arbitrary Measurable Spaces:**
obtained as the pointwise limit (`measurable_of_tendsto_metrizable`) of the measurable GD
trajectory `empRidgeGDTraj` at uniform step size `η₀ = (lam + 2 * R_Φ²)⁻¹`! -/
theorem measurable_empRidgeMinimizer_entry {d N B : ℕ} {Z : Type*} [MeasurableSpace Z]
    (hB : 1 ≤ B) (bp : BoundedPromptSpace d N Z)
    (hmeas_feat : ∀ a b : Fin d, Measurable (fun z : Z => (bp.toPrompt z).feat a b))
    (hmeas_yq : Measurable (fun z : Z => (bp.toPrompt z).yq))
    {lam : ℝ} (hlam : 0 < lam) (a b : Fin d) :
    Measurable (fun S : Fin B → Z => empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam a b) := by
  let L_unif : ℝ := lam + 2 * bp.R_Φ ^ 2
  have hLunif_pos : 0 < L_unif := by positivity
  let η₀ : ℝ := L_unif⁻¹
  have hη₀_pos : 0 < η₀ := inv_pos.mpr hLunif_pos
  have hη₀_L : η₀ * L_unif ≤ 1 := by
    simp only [η₀, inv_mul_cancel₀ hLunif_pos.ne', le_refl]
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nn : 0 ≤ 1 - η₀ * lam := by
    have hle : lam ≤ L_unif := by dsimp [L_unif]; linarith [sq_nonneg bp.R_Φ]
    have h1 : η₀ * lam ≤ 1 := (mul_le_mul_of_nonneg_left hle hη₀_pos.le).trans hη₀_L
    linarith
  have hq_lt : 1 - η₀ * lam < 1 := by linarith [mul_pos hη₀_pos hlam]
  refine measurable_of_tendsto_metrizable
    (fun k => measurable_empRidgeGDTraj_entry bp hmeas_feat hmeas_yq lam η₀ k a b)
    (tendsto_pi_nhds.mpr fun S => ?_)
  have hL_le : empSmoothness (fun m => bp.toPrompt (S m)) lam ≤ L_unif := by
    unfold empSmoothness
    have hsum : (∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat) ≤ (B : ℝ) * bp.R_Φ ^ 2 := by
      calc (∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat)
          ≤ ∑ _m : Fin B, bp.R_Φ ^ 2 := Finset.sum_le_sum fun m _ => bp.feat_le (S m)
        _ = (B : ℝ) * bp.R_Φ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
    have h1 : 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat ≤ 2 * bp.R_Φ ^ 2 := by
      calc 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat
          ≤ 2 * (B : ℝ)⁻¹ * ((B : ℝ) * bp.R_Φ ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * bp.R_Φ ^ 2 := by field_simp [hBpos.ne']
    dsimp [L_unif]; linarith
  have hηLS : η₀ * empSmoothness (fun m => bp.toPrompt (S m)) lam ≤ 1 :=
    (mul_le_mul_of_nonneg_left hL_le hη₀_pos.le).trans hη₀_L
  have hRW_nn : 0 ≤ bp.radiusW lam := mul_nonneg (Real.sqrt_nonneg _) bp.hRy
  have hWstar_rad := empRidgeMinimizer_frobNormSq_le hB bp S hlam
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun k => Real.sqrt ((1 - η₀ * lam) ^ k) * bp.radiusW lam)
    (fun _ => norm_nonneg _) (fun k => ?_) ?_
  · have hconv := empRidgeGDTraj_convergence (fun m => bp.toPrompt (S m)) hlam hη₀_pos hηLS k
    have hentry_sq :
        (empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η₀ k a b -
          empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam a b) ^ 2 ≤
        frobNormSq (empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η₀ k -
          empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam) := by
      unfold frobNormSq
      have hrow :
          (empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η₀ k a b -
            empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam a b) ^ 2 ≤
          ∑ b' : Fin d,
            ((empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η₀ k -
              empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam) a b') ^ 2 := by
        simpa only [Matrix.sub_apply] using
          Finset.single_le_sum (s := Finset.univ)
            (f := fun b' : Fin d =>
              ((empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η₀ k -
                empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam) a b') ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have htot :
          (∑ b' : Fin d,
            ((empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η₀ k -
              empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam) a b') ^ 2) ≤
          ∑ a' : Fin d, ∑ b' : Fin d,
            ((empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η₀ k -
              empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam) a' b') ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      exact hrow.trans htot
    have hsq_le :
        ‖empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η₀ k a b -
          empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam a b‖ ^ 2 ≤
        (1 - η₀ * lam) ^ k * (bp.radiusW lam) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      exact hentry_sq.trans (hconv.trans (mul_le_mul_of_nonneg_left hWstar_rad (pow_nonneg hq_nn k)))
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (pow_nonneg hq_nn k), Real.sqrt_sq hRW_nn] at hsqrt
  · have hpow : Tendsto (fun k : ℕ => (1 - η₀ * lam) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    have hsq : Tendsto (fun k : ℕ => Real.sqrt ((1 - η₀ * lam) ^ k)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hpow
    rw [Real.sqrt_zero] at hsq
    simpa [zero_mul] using hsq.mul_const (bp.radiusW lam)

/-- Joint measurability of `(S, z) ↦ iclPromptLoss (W S) (bp.toPrompt z)` whenever `W` has
measurable entries and `bp.toPrompt` is measurable. -/
private lemma measurable_iclPromptLoss_prod {d N B : ℕ} {Z : Type*} [MeasurableSpace Z]
    (bp : BoundedPromptSpace d N Z)
    (hmeas_feat : ∀ a b : Fin d, Measurable (fun z : Z => (bp.toPrompt z).feat a b))
    (hmeas_yq : Measurable (fun z : Z => (bp.toPrompt z).yq))
    (W : (Fin B → Z) → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ a b : Fin d, Measurable (fun S : Fin B → Z => W S a b)) :
    Measurable (fun p : (Fin B → Z) × Z => iclPromptLoss (W p.1) (bp.toPrompt p.2)) := by
  have hrew : (fun p : (Fin B → Z) × Z => iclPromptLoss (W p.1) (bp.toPrompt p.2)) =
      fun p => ((∑ a : Fin d, ∑ b : Fin d, W p.1 a b * (bp.toPrompt p.2).feat a b) -
        (bp.toPrompt p.2).yq) ^ 2 := by
    funext p
    rw [iclPromptLoss_eq_frobInner]
    rfl
  rw [hrew]
  refine Measurable.pow_const ?_ 2
  refine Measurable.sub ?_ (hmeas_yq.comp measurable_snd)
  refine Finset.measurable_sum Finset.univ fun a _ =>
    Finset.measurable_sum Finset.univ fun b _ =>
      ((hW a b).comp measurable_fst).mul ((hmeas_feat a b).comp measurable_snd)

/-- Uniform pointwise loss bound on any Frobenius ball `frobNormSq W ≤ R²`. -/
private lemma iclPromptLoss_le_of_frobNormSq_le {d N : ℕ} {Z : Type*}
    (bp : BoundedPromptSpace d N Z) {W : Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hW : frobNormSq W ≤ R ^ 2) (z : Z) :
    |iclPromptLoss W (bp.toPrompt z)| ≤ (R * bp.R_Φ + bp.R_y) ^ 2 := by
  rw [iclPromptLoss_eq_frobInner, abs_of_nonneg (sq_nonneg _)]
  have hcs := frobInner_cauchy_schwarz W (bp.toPrompt z).feat
  have hprod : frobNormSq W * frobNormSq (bp.toPrompt z).feat ≤ (R * bp.R_Φ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul hW (bp.feat_le z) (frobNormSq_nonneg _) (sq_nonneg R)
  have hinner : |frobInner W (bp.toPrompt z).feat| ≤ R * bp.R_Φ := by
    have hsq : |frobInner W (bp.toPrompt z).feat| ^ 2 ≤ (R * bp.R_Φ) ^ 2 := by
      rw [sq_abs]; exact hcs.trans hprod
    have hnn : 0 ≤ R * bp.R_Φ := mul_nonneg hR bp.hRΦ
    nlinarith [abs_nonneg (frobInner W (bp.toPrompt z).feat)]
  have habs : |frobInner W (bp.toPrompt z).feat - (bp.toPrompt z).yq| ≤ R * bp.R_Φ + bp.R_y :=
    (abs_sub _ _).trans (add_le_add hinner (bp.target_le z))
  have hsq : |frobInner W (bp.toPrompt z).feat - (bp.toPrompt z).yq| ^ 2 ≤
      (R * bp.R_Φ + bp.R_y) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa [sq_abs] using hsq

/-- **Theorem 4D-General (General Measure-Theoretic Finite-`B`, Finite-`T` Zero-Init Empirical GD
Excess ICL Risk Bound — ZERO `[Fintype Z]` Restriction!):**
On **ANY measurable space `(Z, MeasurableSpace Z)`** (including continuous Gaussian/Euclidean prompt
spaces!), for `B ≥ 1` i.i.d. meta-training prompts `S ~ P^⊗B` with measurable bounded prompt map
`bp`, ridge `lam > 0`, uniform step size `0 < η` with `η * (lam + 2 * R_Φ²) ≤ 1`, and ANY comparator
`W_ref`: after `T` steps of zero-initialized empirical ridge GD, the expected population ICL risk
satisfies (via `Theorems.Generalization.StabilityTransfer.uniformStability_expected_genGap_le_general`):
`E_{S ~ P^⊗B}[risk P (W_emp(S, T))] ≤ risk P W_ref + (lam / 2) * ‖W_ref‖_F² + 2 * L_loss² / (lam * B) + L_loss * R_W * √((1 - η * lam)^T)`! -/
theorem finiteMetaTask_empiricalGD_excess_risk_bound_general
    {d N B : ℕ} {Z : Type*} [MeasurableSpace Z]
    (hB : 1 ≤ B) (P : Measure Z) [IsProbabilityMeasure P]
    (bp : BoundedPromptSpace d N Z)
    (hmeas_feat : ∀ a b : Fin d, Measurable (fun z : Z => (bp.toPrompt z).feat a b))
    (hmeas_yq : Measurable (fun z : Z => (bp.toPrompt z).yq))
    {lam η : ℝ} (hlam : 0 < lam) (hη0 : 0 < η)
    (hηL : η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1) (T : ℕ)
    (W_ref : Matrix (Fin d) (Fin d) ℝ) :
    ∫ S, StatLean.StatisticalLearning.risk P
          (fun W z => iclPromptLoss W (bp.toPrompt z))
          (empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η T)
        ∂(StatLean.StatisticalLearning.sampleLaw P B) ≤
      StatLean.StatisticalLearning.risk P
          (fun W z => iclPromptLoss W (bp.toPrompt z)) W_ref +
        (lam / 2) * frobNormSq W_ref +
        2 * (bp.lossLip lam) ^ 2 / (lam * (B : ℝ)) +
        bp.lossLip lam * bp.radiusW lam * Real.sqrt ((1 - η * lam) ^ T) := by
  let loss : Matrix (Fin d) (Fin d) ℝ → Z → ℝ := fun W z => iclPromptLoss W (bp.toPrompt z)
  let W_star : (Fin B → Z) → Matrix (Fin d) (Fin d) ℝ :=
    fun S => empRidgeMinimizer (fun m => bp.toPrompt (S m)) hlam
  let W_T : (Fin B → Z) → Matrix (Fin d) (Fin d) ℝ :=
    fun S => empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η T
  let β_stab : ℝ := 2 * (bp.lossLip lam) ^ 2 / (lam * (B : ℝ))
  let optGap : ℝ := bp.lossLip lam * bp.radiusW lam * Real.sqrt ((1 - η * lam) ^ T)
  let μB : Measure (Fin B → Z) := StatLean.StatisticalLearning.sampleLaw P B
  have : IsProbabilityMeasure μB := by
    unfold μB StatLean.StatisticalLearning.sampleLaw; infer_instance
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRW_nn : 0 ≤ bp.radiusW lam := mul_nonneg (Real.sqrt_nonneg _) bp.hRy
  let B_ball : ℝ := (bp.radiusW lam * bp.R_Φ + bp.R_y) ^ 2
  let B_ref : ℝ := (Real.sqrt (frobNormSq W_ref) * bp.R_Φ + bp.R_y) ^ 2
  have hlip_nn : 0 ≤ bp.lossLip lam := by
    unfold BoundedPromptSpace.lossLip BoundedPromptSpace.radiusW
    have := mul_nonneg (Real.sqrt_nonneg (2 / lam)) bp.hRy
    have := mul_nonneg bp.hRΦ this
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [bp.hRy])) bp.hRΦ
  -- Measurability of `(S, z) ↦ loss (W_star S) z`, `loss (W_T S) z`, `loss W_ref z`
  have hmeas_Wstar : Measurable (fun p : (Fin B → Z) × Z => loss (W_star p.1) p.2) :=
    measurable_iclPromptLoss_prod bp hmeas_feat hmeas_yq W_star
      (fun a b => measurable_empRidgeMinimizer_entry hB bp hmeas_feat hmeas_yq hlam a b)
  have hmeas_WT : Measurable (fun p : (Fin B → Z) × Z => loss (W_T p.1) p.2) :=
    measurable_iclPromptLoss_prod bp hmeas_feat hmeas_yq W_T
      (fun a b => measurable_empRidgeGDTraj_entry bp hmeas_feat hmeas_yq lam η T a b)
  have hmeas_Wref : Measurable (fun p : (Fin B → Z) × Z => loss W_ref p.2) :=
    measurable_iclPromptLoss_prod bp hmeas_feat hmeas_yq (fun _ => W_ref)
      (fun _ _ => measurable_const)
  have hWstar_bdd : ∀ S z, |loss (W_star S) z| ≤ B_ball := fun S z =>
    iclPromptLoss_le_of_frobNormSq_le bp hRW_nn (empRidgeMinimizer_frobNormSq_le hB bp S hlam) z
  have hWref_bdd : ∀ z, |loss W_ref z| ≤ B_ref := fun z =>
    iclPromptLoss_le_of_frobNormSq_le bp (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (frobNormSq_nonneg W_ref)]) z
  -- Step 1: General-Space Bousquet-Elisseeff stability bound via `StabilityTransfer`!
  have hint_prod_star : Integrable (fun p : (Fin B → Z) × Z => loss (W_star p.1) p.2) (μB.prod P) :=
    Integrable.of_bound hmeas_Wstar.aestronglyMeasurable B_ball
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hWstar_bdd p.1 p.2)
  have hint_emp_star : ∀ i : Fin B, Integrable (fun S : Fin B → Z => loss (W_star S) (S i)) μB :=
    fun i => Integrable.of_bound
      (hmeas_Wstar.comp (measurable_id.prodMk (measurable_pi_apply i))).aestronglyMeasurable B_ball
      (Filter.Eventually.of_forall fun S => by rw [Real.norm_eq_abs]; exact hWstar_bdd S (S i))
  have hBE := uniformStability_expected_genGap_le_general hB P W_star loss
    (empRidgeMinimizer_uniformReplaceOneStable hB bp hlam) hint_prod_star hint_emp_star
  have hgen_le :
      ∫ S, (StatLean.StatisticalLearning.risk P loss (W_star S) -
          StatLean.StatisticalLearning.empRisk loss S (W_star S)) ∂μB ≤ β_stab :=
    (abs_le.mp hBE).2
  -- Step 2: Uniform smoothness + GD optimization error bound & monotone ball containment `frobNormSq (W_T S) ≤ R_W²`
  have hWT_rad_all : ∀ S : Fin B → Z, frobNormSq (W_T S) ≤ (bp.radiusW lam) ^ 2 := by
    intro S
    have hL_le : empSmoothness (fun m => bp.toPrompt (S m)) lam ≤ lam + 2 * bp.R_Φ ^ 2 := by
      unfold empSmoothness
      have hsum : (∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat) ≤ (B : ℝ) * bp.R_Φ ^ 2 := by
        calc (∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat)
            ≤ ∑ _m : Fin B, bp.R_Φ ^ 2 := Finset.sum_le_sum fun m _ => bp.feat_le (S m)
          _ = (B : ℝ) * bp.R_Φ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
      have h1 : 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat ≤ 2 * bp.R_Φ ^ 2 := by
        calc 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat
            ≤ 2 * (B : ℝ)⁻¹ * ((B : ℝ) * bp.R_Φ ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 2 * bp.R_Φ ^ 2 := by field_simp [hBpos.ne']
      linarith
    have hηLS : η * empSmoothness (fun m => bp.toPrompt (S m)) lam ≤ 1 :=
      (mul_le_mul_of_nonneg_left hL_le hη0.le).trans hηL
    have hmono : ∀ k : ℕ,
        empRidgeLoss (fun m => bp.toPrompt (S m)) lam
            (empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η k) ≤
          empRidgeLoss (fun m => bp.toPrompt (S m)) lam 0 := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ j ih =>
        let Sp := fun m => bp.toPrompt (S m)
        let Wj := empRidgeGDTraj Sp lam η j
        let g := empRidgeGrad Sp lam Wj
        have hdesc : empRidgeLoss Sp lam (Wj - η • g) ≤ empRidgeLoss Sp lam Wj := by
          have hexp := empRidgeLoss_quadratic_expansion Sp lam Wj (-(η • g))
          have hsub_eq : Wj + -(η • g) = Wj - η • g := sub_eq_add_neg _ _
          rw [hsub_eq] at hexp
          have h1 : frobInner g (-(η • g)) = -η * frobNormSq g := by
            unfold frobInner frobNormSq
            simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          have h2 : frobInner (empRidgeHessian Sp lam (-(η • g))) (-(η • g)) ≤
              η ^ 2 * empSmoothness Sp lam * frobNormSq g := by
            rw [map_neg, map_smul]
            have hfac : frobInner (-(η • empRidgeHessian Sp lam g)) (-(η • g)) =
                η ^ 2 * frobInner (empRidgeHessian Sp lam g) g := by
              unfold frobInner
              simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [hfac, frobInner_empRidgeHessian_self]
            have hcs_m : ∀ m : Fin B,
                (frobInner g (Sp m).feat) ^ 2 ≤ frobNormSq g * frobNormSq (Sp m).feat :=
              fun m => frobInner_cauchy_schwarz g (Sp m).feat
            have hbound : 2 * (B : ℝ)⁻¹ * (∑ m : Fin B, (frobInner g (Sp m).feat) ^ 2) +
                lam * frobNormSq g ≤ empSmoothness Sp lam * frobNormSq g := by
              unfold empSmoothness
              have hs : (∑ m : Fin B, (frobInner g (Sp m).feat) ^ 2) ≤
                  frobNormSq g * ∑ m : Fin B, frobNormSq (Sp m).feat := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ => hcs_m m
              have hm := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 * (B : ℝ)⁻¹ by positivity)
              linarith
            calc η ^ 2 * (2 * (B : ℝ)⁻¹ * (∑ m : Fin B, (frobInner g (Sp m).feat) ^ 2) +
                  lam * frobNormSq g)
                ≤ η ^ 2 * (empSmoothness Sp lam * frobNormSq g) :=
                  mul_le_mul_of_nonneg_left hbound (sq_nonneg η)
              _ = η ^ 2 * empSmoothness Sp lam * frobNormSq g := by ring
          have hstep_le : -η * frobNormSq g + (1 / 2 : ℝ) * (η ^ 2 * empSmoothness Sp lam * frobNormSq g) ≤ 0 := by
            have hfg := frobNormSq_nonneg g
            have hη2L : η ^ 2 * empSmoothness Sp lam ≤ η := by nlinarith [hη0, hηLS]
            nlinarith
          linarith
        exact hdesc.trans ih
    have hlossT := hmono T
    have hloss0 : empRidgeLoss (fun m => bp.toPrompt (S m)) lam 0 ≤ bp.R_y ^ 2 := by
      unfold empRidgeLoss
      have h0 : frobNormSq (0 : Matrix (Fin d) (Fin d) ℝ) = 0 :=
        (frobNormSq_matrix_eq_zero_iff 0).mpr rfl
      rw [h0, mul_zero, add_zero]
      have hsum : (∑ m : Fin B, iclPromptLoss 0 (bp.toPrompt (S m))) ≤ (B : ℝ) * bp.R_y ^ 2 := by
        calc (∑ m : Fin B, iclPromptLoss 0 (bp.toPrompt (S m)))
            ≤ ∑ _m : Fin B, bp.R_y ^ 2 := Finset.sum_le_sum fun m _ => by
              rw [iclPromptLoss_eq_frobInner]
              have hi0 : frobInner (0 : Matrix (Fin d) (Fin d) ℝ) (bp.toPrompt (S m)).feat = 0 := by
                simp [frobInner]
              rw [hi0, zero_sub, neg_sq]
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bp.target_le (S m)) 2
          _ = (B : ℝ) * bp.R_y ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
      calc (B : ℝ)⁻¹ * ∑ m : Fin B, iclPromptLoss 0 (bp.toPrompt (S m))
          ≤ (B : ℝ)⁻¹ * ((B : ℝ) * bp.R_y ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = bp.R_y ^ 2 := by field_simp [hBpos.ne']
    have hnn_emp : 0 ≤ (B : ℝ)⁻¹ * ∑ m : Fin B, iclPromptLoss (W_T S) (bp.toPrompt (S m)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hlam_wt : (lam / 2) * frobNormSq (W_T S) ≤ bp.R_y ^ 2 := by
      have hlossT_le : empRidgeLoss (fun m => bp.toPrompt (S m)) lam (W_T S) ≤ bp.R_y ^ 2 :=
        hlossT.trans hloss0
      unfold empRidgeLoss at hlossT_le
      linarith
    unfold BoundedPromptSpace.radiusW
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hlam_wt (show (0 : ℝ) ≤ 2 / lam by positivity)
    have hcancel : (2 / lam) * ((lam / 2) * frobNormSq (W_T S)) = frobNormSq (W_T S) := by
      field_simp [hlam.ne']
    linarith
  have hWT_bdd : ∀ S z, |loss (W_T S) z| ≤ B_ball := fun S z =>
    iclPromptLoss_le_of_frobNormSq_le bp hRW_nn (hWT_rad_all S) z
  have hopt_pt : ∀ S : Fin B → Z,
      StatLean.StatisticalLearning.risk P loss (W_T S) -
        StatLean.StatisticalLearning.risk P loss (W_star S) ≤ optGap := by
    intro S
    have hL_le : empSmoothness (fun m => bp.toPrompt (S m)) lam ≤ lam + 2 * bp.R_Φ ^ 2 := by
      unfold empSmoothness
      have hsum : (∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat) ≤ (B : ℝ) * bp.R_Φ ^ 2 := by
        calc (∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat)
            ≤ ∑ _m : Fin B, bp.R_Φ ^ 2 := Finset.sum_le_sum fun m _ => bp.feat_le (S m)
          _ = (B : ℝ) * bp.R_Φ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
      have h1 : 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat ≤ 2 * bp.R_Φ ^ 2 := by
        calc 2 * (B : ℝ)⁻¹ * ∑ m : Fin B, frobNormSq (bp.toPrompt (S m)).feat
            ≤ 2 * (B : ℝ)⁻¹ * ((B : ℝ) * bp.R_Φ ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 2 * bp.R_Φ ^ 2 := by field_simp [hBpos.ne']
      linarith
    have hηLS : η * empSmoothness (fun m => bp.toPrompt (S m)) lam ≤ 1 :=
      (mul_le_mul_of_nonneg_left hL_le hη0.le).trans hηL
    have hconv := empRidgeGDTraj_convergence (fun m => bp.toPrompt (S m)) hlam hη0 hηLS T
    have hWstar_rad := empRidgeMinimizer_frobNormSq_le hB bp S hlam
    have hηlam_le1 : η * lam ≤ 1 := by
      have : lam ≤ lam + 2 * bp.R_Φ ^ 2 := by linarith [sq_nonneg bp.R_Φ]
      exact (mul_le_mul_of_nonneg_left this hη0.le).trans hηL
    have hdist_sq : frobNormSq (W_T S - W_star S) ≤ (1 - η * lam) ^ T * (bp.radiusW lam) ^ 2 :=
      hconv.trans (mul_le_mul_of_nonneg_left hWstar_rad (pow_nonneg (by linarith) T))
    have hdist : Real.sqrt (frobNormSq (W_T S - W_star S)) ≤
        bp.radiusW lam * Real.sqrt ((1 - η * lam) ^ T) := by
      calc Real.sqrt (frobNormSq (W_T S - W_star S))
          ≤ Real.sqrt ((1 - η * lam) ^ T * (bp.radiusW lam) ^ 2) := Real.sqrt_le_sqrt hdist_sq
        _ = Real.sqrt ((1 - η * lam) ^ T) * Real.sqrt ((bp.radiusW lam) ^ 2) :=
            Real.sqrt_mul (pow_nonneg (by linarith) T) _
        _ = bp.radiusW lam * Real.sqrt ((1 - η * lam) ^ T) := by
            rw [Real.sqrt_sq hRW_nn, mul_comm]
    have hpt_z : ∀ z : Z, loss (W_T S) z - loss (W_star S) z ≤ optGap := fun z => by
      have hlip := iclPromptLoss_lipschitz_on_ball bp lam (hWT_rad_all S) hWstar_rad z
      calc loss (W_T S) z - loss (W_star S) z
          ≤ |loss (W_T S) z - loss (W_star S) z| := le_abs_self _
        _ ≤ bp.lossLip lam * Real.sqrt (frobNormSq (W_T S - W_star S)) := hlip
        _ ≤ bp.lossLip lam * (bp.radiusW lam * Real.sqrt ((1 - η * lam) ^ T)) :=
            mul_le_mul_of_nonneg_left hdist hlip_nn
        _ = optGap := by dsimp [optGap]; ring
    unfold StatLean.StatisticalLearning.risk
    have hint1 : Integrable (loss (W_T S)) P :=
      Integrable.of_bound
        (hmeas_WT.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B_ball
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hWT_bdd S z)
    have hint2 : Integrable (loss (W_star S)) P :=
      Integrable.of_bound
        (hmeas_Wstar.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B_ball
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hWstar_bdd S z)
    rw [← integral_sub hint1 hint2]
    calc ∫ z, (loss (W_T S) z - loss (W_star S) z) ∂P
        ≤ ∫ _z, optGap ∂P := integral_mono (hint1.sub hint2) (integrable_const optGap) hpt_z
      _ = optGap := by simp [Measure.real]
  -- Step 3: Pointwise ERM optimality
  have herm_opt : ∀ S : Fin B → Z,
      StatLean.StatisticalLearning.empRisk loss S (W_star S) ≤
        StatLean.StatisticalLearning.empRisk loss S W_ref + (lam / 2) * frobNormSq W_ref := by
    intro S
    have hmin := empRidgeLoss_ge_minimizer_add_strongConvex (fun m => bp.toPrompt (S m)) hlam W_ref
    have hnn1 : 0 ≤ (lam / 2) * frobNormSq (W_star S) := mul_nonneg (by positivity) (frobNormSq_nonneg _)
    have hnn2 : 0 ≤ (lam / 2) * frobNormSq (W_ref - W_star S) := mul_nonneg (by positivity) (frobNormSq_nonneg _)
    unfold empRidgeLoss at hmin
    unfold StatLean.StatisticalLearning.empRisk at ⊢
    dsimp only [W_star, loss] at hmin hnn1 hnn2 ⊢
    linarith
  -- Step 4: Expected empirical risk of fixed `W_ref` equals population risk (via `StabilityTransfer`)
  have hint_prod_ref : Integrable (fun p : (Fin B → Z) × Z => loss W_ref p.2) (μB.prod P) :=
    Integrable.of_bound hmeas_Wref.aestronglyMeasurable B_ref
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hWref_bdd p.2)
  have hint_emp_ref : ∀ i : Fin B, Integrable (fun S : Fin B → Z => loss W_ref (S i)) μB :=
    fun i => Integrable.of_bound
      (hmeas_Wref.comp (measurable_id.prodMk (measurable_pi_apply i))).aestronglyMeasurable B_ref
      (Filter.Eventually.of_forall fun S => by rw [Real.norm_eq_abs]; exact hWref_bdd (S i))
  have h4 : Integrable (fun S => StatLean.StatisticalLearning.empRisk loss S W_ref) μB := by
    unfold StatLean.StatisticalLearning.empRisk
    exact (integrable_finsetSum Finset.univ fun i _ => hint_emp_ref i).const_mul (B : ℝ)⁻¹
  have hexp_ref :
      ∫ S, StatLean.StatisticalLearning.empRisk loss S W_ref ∂μB =
        StatLean.StatisticalLearning.risk P loss W_ref := by
    have hstab0 : UniformReplaceOneStable (fun _ : Fin B → Z => W_ref) loss 0 := by
      intro _ _ _ _; simp
    have h0 := uniformStability_expected_genGap_le_general hB P (fun _ => W_ref) loss
      hstab0 hint_prod_ref hint_emp_ref
    have heq0 : ∫ S, (StatLean.StatisticalLearning.risk P loss W_ref -
        StatLean.StatisticalLearning.empRisk loss S W_ref) ∂μB = 0 :=
      abs_nonpos_iff.mp h0
    have hint_c : Integrable (fun _ : Fin B → Z => StatLean.StatisticalLearning.risk P loss W_ref) μB :=
      integrable_const _
    rw [integral_sub hint_c h4, integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul] at heq0
    linarith
  -- Step 5: Assemble the 3-term telescope on `sampleLaw P B` via general-space Bochner integrability!
  have hint_prod_T : Integrable (fun p : (Fin B → Z) × Z => loss (W_T p.1) p.2) (μB.prod P) :=
    Integrable.of_bound hmeas_WT.aestronglyMeasurable B_ball
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hWT_bdd p.1 p.2)
  have h1 : Integrable (fun S => StatLean.StatisticalLearning.risk P loss (W_T S)) μB := by
    simpa [StatLean.StatisticalLearning.risk] using hint_prod_T.integral_prod_left
  have h2 : Integrable (fun S => StatLean.StatisticalLearning.risk P loss (W_star S)) μB := by
    simpa [StatLean.StatisticalLearning.risk] using hint_prod_star.integral_prod_left
  have h3 : Integrable (fun S => StatLean.StatisticalLearning.empRisk loss S (W_star S)) μB := by
    unfold StatLean.StatisticalLearning.empRisk
    exact (integrable_finsetSum Finset.univ fun i _ => hint_emp_star i).const_mul (B : ℝ)⁻¹
  have hopt_int :
      (∫ S, StatLean.StatisticalLearning.risk P loss (W_T S) ∂μB) -
        (∫ S, StatLean.StatisticalLearning.risk P loss (W_star S) ∂μB) ≤ optGap := by
    rw [← integral_sub h1 h2]
    calc ∫ S, (StatLean.StatisticalLearning.risk P loss (W_T S) -
            StatLean.StatisticalLearning.risk P loss (W_star S)) ∂μB
        ≤ ∫ _S, optGap ∂μB := integral_mono (h1.sub h2) (integrable_const optGap) hopt_pt
      _ = optGap := by simp [μB, Measure.real]
  have hgen_int :
      (∫ S, StatLean.StatisticalLearning.risk P loss (W_star S) ∂μB) -
        (∫ S, StatLean.StatisticalLearning.empRisk loss S (W_star S) ∂μB) ≤ β_stab := by
    rw [← integral_sub h2 h3]; exact hgen_le
  have herm_int :
      (∫ S, StatLean.StatisticalLearning.empRisk loss S (W_star S) ∂μB) ≤
        (∫ S, StatLean.StatisticalLearning.empRisk loss S W_ref ∂μB) +
          (lam / 2) * frobNormSq W_ref := by
    have h4c : Integrable (fun S => StatLean.StatisticalLearning.empRisk loss S W_ref +
        (lam / 2) * frobNormSq W_ref) μB :=
      h4.add (integrable_const _)
    have hle := integral_mono h3 h4c herm_opt
    rw [integral_add h4 (integrable_const _), integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul] at hle
    exact hle
  linarith [hopt_int, hgen_int, herm_int, hexp_ref]

/-- **Theorem 4D-Fintype (Finite-Space Specialization Corollary):**
dominated specialization of `finiteMetaTask_empiricalGD_excess_risk_bound_general` to any finite
discrete prompt space `[Fintype Z] [MeasurableSingletonClass Z]`. -/
theorem finiteMetaTask_empiricalGD_excess_risk_bound
    {d N B : ℕ} {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (hB : 1 ≤ B) (P : Measure Z) [IsProbabilityMeasure P]
    (bp : BoundedPromptSpace d N Z) {lam η : ℝ} (hlam : 0 < lam) (hη0 : 0 < η)
    (hηL : η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1) (T : ℕ)
    (W_ref : Matrix (Fin d) (Fin d) ℝ) :
    ∫ S, StatLean.StatisticalLearning.risk P
          (fun W z => iclPromptLoss W (bp.toPrompt z))
          (empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η T)
        ∂(StatLean.StatisticalLearning.sampleLaw P B) ≤
      StatLean.StatisticalLearning.risk P
          (fun W z => iclPromptLoss W (bp.toPrompt z)) W_ref +
        (lam / 2) * frobNormSq W_ref +
        2 * (bp.lossLip lam) ^ 2 / (lam * (B : ℝ)) +
        bp.lossLip lam * bp.radiusW lam * Real.sqrt ((1 - η * lam) ^ T) :=
  finiteMetaTask_empiricalGD_excess_risk_bound_general hB P bp
    (fun _ _ => measurable_of_countable _) (measurable_of_countable _) hlam hη0 hηL T W_ref

end FiniteMetaTaskEmpiricalGD

/-! ## Section 5: Concrete Non-Vacuous Probability-Measure Witnesses & `d = 4, N = 16, σ² = 0` Witness -/

section ConcreteWitnesses

/-- Uniform probability measure on any nonempty `Fintype α`: `μ {x} = (card α)⁻¹`. -/
def uniformFintypeMeasure (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_uniformFintype (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (uniformFintypeMeasure α) := by
  constructor
  unfold uniformFintypeMeasure
  simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

private lemma integral_uniformFintype {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂(uniformFintypeMeasure α) = ((Fintype.card α : ℝ)⁻¹) * ∑ x : α, f x := by
  have _ : IsProbabilityMeasure (uniformFintypeMeasure α) :=
    isProbabilityMeasure_uniformFintype α
  rw [integral_fintype Integrable.of_finite]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold uniformFintypeMeasure
  simp [Measure.real, Measure.count_singleton', ENNReal.toReal_inv, smul_eq_mul]

/-- 6-point Gauss-Hermite scalar alphabet `{0, 0, 0, 0, +√3, -√3}` matching ALL standard Gaussian
`N(0, 1)` moments up to 4th order (`E[Z] = 0, E[Z²] = 1, E[Z³] = 0, E[Z⁴] = 3`)! -/
def gaussHermite6 (k : Fin 6) : ℝ :=
  if k.val = 4 then Real.sqrt 3
  else if k.val = 5 then -Real.sqrt 3
  else 0

theorem gaussHermite6_moments :
    (∑ k : Fin 6, gaussHermite6 k = 0) ∧
    (∑ k : Fin 6, (gaussHermite6 k) ^ 2 = 6) ∧
    (∑ k : Fin 6, (gaussHermite6 k) ^ 3 = 0) ∧
    (∑ k : Fin 6, (gaussHermite6 k) ^ 4 = 18) := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (-Real.sqrt 3) ^ 3 = -((Real.sqrt 3) ^ 3) := by ring
  have h4 : (Real.sqrt 3) ^ 4 = 9 := by
    calc (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [hsq]
      _ = 9 := by norm_num
  have hm4 : (-Real.sqrt 3) ^ 4 = 9 := by
    calc (-Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [hsq]
      _ = 9 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [Fin.sum_univ_six]; unfold gaussHermite6; norm_num [hsq, h3, h4, hm4])

/-- Pushforward of uniform probability measure on `Fin n → Fin 6` to `Fin n → ℝ` via `gaussHermite6`
(independent coordinates, exact mean `0`, variance `1`, kurtosis `κ₄ = 3`). -/
def ghVecLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  (uniformFintypeMeasure (Fin n → Fin 6)).map (fun s i => gaussHermite6 (s i))

/-- Pushforward of uniform probability measure on `Fin N → Fin d → Fin 6` to `Fin N → Fin d → ℝ`
via `gaussHermite6` (i.i.d. isotropic covariates with exact Gaussian kurtosis `κ₄ = 3`). -/
def ghMatLaw (N d : ℕ) : Measure (Fin N → Fin d → ℝ) :=
  (uniformFintypeMeasure (Fin N → Fin d → Fin 6)).map (fun s i a => gaussHermite6 (s i a))

/-- Zero-noise point-mass measure `δ_0` on `Fin N → ℝ` (noise variance `σ² = 0`). -/
def zeroNoiseLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.dirac (fun _ => 0)

private lemma sum_prod_fin6 {α : Type*} [Fintype α] [DecidableEq α] (f : α → Fin 6 → ℝ) :
    (∑ s : α → Fin 6, ∏ a : α, f a (s a)) = ∏ a : α, ∑ k : Fin 6, f a k :=
  (Fintype.prod_sum f).symm

private lemma ghVec_cov (d : ℕ) (a₁ a₂ : Fin d) :
    ∫ v, v a₁ * v a₂ ∂(ghVecLaw d) = if a₁ = a₂ then 1 else 0 := by
  have hmeas : Measurable (fun s : Fin d → Fin 6 => fun i : Fin d => gaussHermite6 (s i)) :=
    measurable_of_countable _
  have hcont : Continuous (fun v : Fin d → ℝ => v a₁ * v a₂) :=
    (continuous_apply a₁).mul (continuous_apply a₂)
  unfold ghVecLaw
  rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable, integral_uniformFintype]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hmom := gaussHermite6_moments
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte]
    have hprod : (∑ s : Fin d → Fin 6, gaussHermite6 (s a₁) * gaussHermite6 (s a₁)) =
        ∏ a : Fin d, ∑ k : Fin 6, (if a = a₁ then (gaussHermite6 k) ^ 2 else 1) := by
      rw [← sum_prod_fin6]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
    rw [hprod]
    have hterm : ∀ a : Fin d, (∑ k : Fin 6, if a = a₁ then (gaussHermite6 k) ^ 2 else (1 : ℝ)) = 6 := by
      intro a; by_cases h : a = a₁
      · subst h; simp [hmom.2.1]
      · simp [h]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hne : ((6 : ℝ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
    exact inv_mul_cancel₀ hne
  · simp only [ha, ↓reduceIte]
    have hprod : (∑ s : Fin d → Fin 6, gaussHermite6 (s a₁) * gaussHermite6 (s a₂)) =
        ∏ a : Fin d, ∑ k : Fin 6,
          (if a = a₁ then gaussHermite6 k else if a = a₂ then gaussHermite6 k else 1) := by
      rw [← sum_prod_fin6]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₁)]
      simp only [↓reduceIte]
      have ha₂_mem : a₂ ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ ha₂_mem]
      simp only [Ne.symm ha, ↓reduceIte]
      have hrest : ∏ a ∈ (Finset.univ.erase a₁).erase a₂,
          (if a = a₁ then gaussHermite6 (s a) else if a = a₂ then gaussHermite6 (s a) else (1 : ℝ)) = 1 := by
        refine Finset.prod_eq_one fun a ha_mem => ?_
        have hne2 : a ≠ a₂ := (Finset.mem_erase.mp ha_mem).1
        have hne1 : a ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).1
        simp [hne1, hne2]
      rw [hrest, mul_one]
    rw [hprod]
    have hzero_fac : (∑ k : Fin 6,
        if a₁ = a₁ then gaussHermite6 k else if a₁ = a₂ then gaussHermite6 k else (1 : ℝ)) = 0 := by
      simp [hmom.1]
    have hprod0 : (∏ a : Fin d, ∑ k : Fin 6,
        if a = a₁ then gaussHermite6 k else if a = a₂ then gaussHermite6 k else (1 : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a₁) hzero_fac
    rw [hprod0, mul_zero]

/-- Exact 4th-moment expectation of a single `Fin N × Fin d` entry product under `ghMatLaw N d`. -/
private lemma ghMat_integral_eq {N d : ℕ} (g : (Fin N → Fin d → ℝ) → ℝ) (hg : Continuous g) :
    ∫ X, g X ∂(ghMatLaw N d) =
      (((6 : ℝ) ^ (N * d))⁻¹) * ∑ s : Fin N × Fin d → Fin 6, g (fun i a => gaussHermite6 (s (i, a))) := by
  have hmeas : Measurable (fun s : Fin N → Fin d → Fin 6 => fun i a => gaussHermite6 (s i a)) :=
    measurable_of_countable _
  unfold ghMatLaw
  rw [integral_map hmeas.aemeasurable hg.aestronglyMeasurable, integral_uniformFintype]
  have hcard : (Fintype.card (Fin N → Fin d → Fin 6) : ℝ) = (6 : ℝ) ^ (N * d) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm d N, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard]
  congr 1
  exact (Equiv.sum_comp (Equiv.curry (Fin N) (Fin d) (Fin 6))
    (fun s => g (fun i a => gaussHermite6 (s i a)))).symm

/-- Generic factored expectation on `(Fin N × Fin d) → Fin 6` for a single function `p : Fin N × Fin d → Fin 6 → ℝ`. -/
private lemma ghMat_prod_sum {N d : ℕ} (p : Fin N × Fin d → Fin 6 → ℝ) :
    (((6 : ℝ) ^ (N * d))⁻¹) * (∑ s : Fin N × Fin d → Fin 6, ∏ idx : Fin N × Fin d, p idx (s idx)) =
      ∏ idx : Fin N × Fin d, ((6 : ℝ)⁻¹ * ∑ k : Fin 6, p idx k) := by
  rw [sum_prod_fin6 p, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, inv_pow]

/-- **Concrete Non-Vacuous Measure Witness (`κ₄ = 3`, `σ² = 0`, Exact Gaussian 4th Moment!):**
for EVERY `d ≥ 1` and `N ≥ 1`, the 6-point Gauss-Hermite finite product probability measure
satisfies EVERY integrability and 2nd/4th-moment axiom of `IsotropicICLMeasure` with exact
Gaussian kurtosis `κ₄ = 3` and noise variance `σ² = 0`! -/
def gaussHermite6ICLMeasure (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    IsotropicICLMeasure ⟨d, N, 3, 0, hd, hN, by norm_num, le_rfl⟩ := by
  haveI : Nonempty (Fin d → Fin 6) := ⟨fun _ => 0⟩
  haveI : Nonempty (Fin N → Fin d → Fin 6) := ⟨fun _ _ => 0⟩
  haveI : IsProbabilityMeasure (uniformFintypeMeasure (Fin d → Fin 6)) :=
    isProbabilityMeasure_uniformFintype _
  haveI : IsProbabilityMeasure (uniformFintypeMeasure (Fin N → Fin d → Fin 6)) :=
    isProbabilityMeasure_uniformFintype _
  have hmeas_v : Measurable (fun s : Fin d → Fin 6 => fun i : Fin d => gaussHermite6 (s i)) :=
    measurable_of_countable _
  have hmeas_m : Measurable (fun s : Fin N → Fin d → Fin 6 => fun i a => gaussHermite6 (s i a)) :=
    measurable_of_countable _
  have hint_v : ∀ g : (Fin d → ℝ) → ℝ, Continuous g → Integrable g (ghVecLaw d) := fun g hg => by
    unfold ghVecLaw
    rw [integrable_map_measure hg.aestronglyMeasurable hmeas_v.aemeasurable]
    exact Integrable.of_finite
  have hint_m : ∀ g : (Fin N → Fin d → ℝ) → ℝ, Continuous g → Integrable g (ghMatLaw N d) :=
    fun g hg => by
      unfold ghMatLaw
      rw [integrable_map_measure hg.aestronglyMeasurable hmeas_m.aemeasurable]
      exact Integrable.of_finite
  have hmom := gaussHermite6_moments
  -- Core 2-factor matrix moment
  have hcovX : ∀ i b₁ b₂, ∫ X, X i b₁ * X i b₂ ∂(ghMatLaw N d) = if b₁ = b₂ then 1 else 0 := by
    intro i b₁ b₂
    have hcont : Continuous (fun X : Fin N → Fin d → ℝ => X i b₁ * X i b₂) := by fun_prop
    rw [ghMat_integral_eq _ hcont]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte]
      have hrew : (∑ s : Fin N × Fin d → Fin 6, gaussHermite6 (s (i, b₁)) * gaussHermite6 (s (i, b₁))) =
          ∑ s : Fin N × Fin d → Fin 6, ∏ idx : Fin N × Fin d,
            if idx = (i, b₁) then (gaussHermite6 (s idx)) ^ 2 else (1 : ℝ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
      rw [hrew, ghMat_prod_sum (fun idx k => if idx = (i, b₁) then (gaussHermite6 k) ^ 2 else (1 : ℝ))]
      refine Finset.prod_eq_one fun idx _ => ?_
      by_cases h : idx = (i, b₁)
      · subst h; simp [hmom.2.1]
      · simp [h]
    · simp only [hb, ↓reduceIte]
      have hne : (i, b₁) ≠ (i, b₂) := fun h => hb (Prod.mk.inj h).2
      have hrew : (∑ s : Fin N × Fin d → Fin 6, gaussHermite6 (s (i, b₁)) * gaussHermite6 (s (i, b₂))) =
          ∑ s : Fin N × Fin d → Fin 6, ∏ idx : Fin N × Fin d,
            if idx = (i, b₁) then gaussHermite6 (s idx)
            else if idx = (i, b₂) then gaussHermite6 (s idx) else (1 : ℝ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i, b₁))]
        simp only [↓reduceIte]
        have hmem2 : (i, b₂) ∈ Finset.univ.erase (i, b₁) :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hmem2]
        simp only [hne.symm, ↓reduceIte]
        have hrest : ∏ idx ∈ (Finset.univ.erase (i, b₁)).erase (i, b₂),
            (if idx = (i, b₁) then gaussHermite6 (s idx)
             else if idx = (i, b₂) then gaussHermite6 (s idx) else (1 : ℝ)) = 1 := by
          refine Finset.prod_eq_one fun idx hidx => ?_
          have h2 := (Finset.mem_erase.mp hidx).1
          have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
          simp [h1, h2]
        rw [hrest, mul_one]
      rw [hrew, ghMat_prod_sum (fun idx k =>
        if idx = (i, b₁) then gaussHermite6 k
        else if idx = (i, b₂) then gaussHermite6 k else (1 : ℝ))]
      refine Finset.prod_eq_zero (Finset.mem_univ (i, b₁)) ?_
      simp [hmom.1]
  -- Core 4-factor matrix moment
  have h4X : ∀ i j b₁ b₂ c,
      ∫ X, X i b₁ * X i c * X j c * X j b₂ ∂(ghMatLaw N d) =
        if i = j then
          if b₁ = b₂ then (if c = b₁ then 3 else 1) else 0
        else
          if b₁ = c ∧ c = b₂ then 1 else 0 := by
    intro i j b₁ b₂ c
    have hcont : Continuous (fun X : Fin N → Fin d → ℝ => X i b₁ * X i c * X j c * X j b₂) := by
      fun_prop
    rw [ghMat_integral_eq _ hcont]
    -- Write every 4-entry product cleanly as `∏ idx, (gaussHermite6 (s idx)) ^ mult(idx)`!
    let mult : Fin N × Fin d → ℕ := fun idx =>
      (if idx = (i, b₁) then 1 else 0) + (if idx = (i, c) then 1 else 0) +
      (if idx = (j, c) then 1 else 0) + (if idx = (j, b₂) then 1 else 0)
    have hrew : (∑ s : Fin N × Fin d → Fin 6,
        gaussHermite6 (s (i, b₁)) * gaussHermite6 (s (i, c)) *
          gaussHermite6 (s (j, c)) * gaussHermite6 (s (j, b₂))) =
        ∑ s : Fin N × Fin d → Fin 6, ∏ idx : Fin N × Fin d, (gaussHermite6 (s idx)) ^ (mult idx) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hpow_split : ∀ idx : Fin N × Fin d,
          (gaussHermite6 (s idx)) ^ (mult idx) =
          (if idx = (i, b₁) then gaussHermite6 (s idx) else 1) *
          (if idx = (i, c) then gaussHermite6 (s idx) else 1) *
          (if idx = (j, c) then gaussHermite6 (s idx) else 1) *
          (if idx = (j, b₂) then gaussHermite6 (s idx) else 1) := by
        intro idx; dsimp only [mult]
        rw [pow_add, pow_add, pow_add]
        split_ifs <;> simp
      simp_rw [hpow_split, Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hrew, ghMat_prod_sum (fun idx k => (gaussHermite6 k) ^ (mult idx))]
    have hfac : ∀ idx : Fin N × Fin d,
        (6 : ℝ)⁻¹ * ∑ k : Fin 6, (gaussHermite6 k) ^ (mult idx) =
          if mult idx = 0 then 1
          else if mult idx = 2 then 1
          else if mult idx = 4 then 3
          else 0 := by
      intro idx
      have hle4 : mult idx ≤ 4 := by dsimp [mult]; split_ifs <;> omega
      interval_cases hm : mult idx
      · simp
      · simp [hmom.1]
      · simp [hmom.2.1]
      · simp [hmom.2.2.1]
      · simp [hmom.2.2.2]; norm_num
    simp_rw [hfac]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [↓reduceIte]
        by_cases hc : c = b₁
        · subst hc
          simp only [↓reduceIte]
          have h1 : ∀ idx : Fin N × Fin d,
              (if mult idx = 0 then (1 : ℝ) else if mult idx = 2 then 1 else if mult idx = 4 then 3 else 0) =
              if idx = (i, c) then 3 else 1 := by
            intro idx; by_cases h : idx = (i, c)
            · subst h; simp [mult]
            · simp [mult, h]
          simp_rw [h1]
          simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [hc, ↓reduceIte]
          refine Finset.prod_eq_one fun idx _ => ?_
          have hne : (i, b₁) ≠ (i, c) := fun h => hc (Prod.mk.inj h).2.symm
          by_cases h1 : idx = (i, b₁)
          · subst h1; simp [mult, hne]
          · by_cases h2 : idx = (i, c)
            · subst h2; simp [mult, hne.symm]
            · simp [mult, h1, h2]
      · simp only [hb, ↓reduceIte]
        -- Either `b₁ ≠ c` so `mult (i, b₁) = 1`, or `b₁ = c` so `b₂ ≠ c` and `mult (i, b₂) = 1`!
        by_cases hbc : b₁ = c
        · subst hbc
          refine Finset.prod_eq_zero (Finset.mem_univ (i, b₂)) ?_
          have hne : (i, b₂) ≠ (i, b₁) := fun h => hb (Prod.mk.inj h).2.symm
          simp [mult, hne]
        · refine Finset.prod_eq_zero (Finset.mem_univ (i, b₁)) ?_
          have hne1 : (i, b₁) ≠ (i, c) := fun h => hbc (Prod.mk.inj h).2
          have hne2 : (i, b₁) ≠ (i, b₂) := fun h => hb (Prod.mk.inj h).2
          simp [mult, hne1, hne2]
    · simp only [hij, ↓reduceIte]
      have hne_ij : ∀ a b : Fin d, (i, a) ≠ (j, b) := fun _ _ h => hij (Prod.mk.inj h).1
      by_cases hcond : b₁ = c ∧ c = b₂
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        refine Finset.prod_eq_one fun idx _ => ?_
        by_cases h1 : idx = (i, b₁)
        · subst h1; simp [mult, hne_ij b₁ b₁]
        · by_cases h2 : idx = (j, b₁)
          · subst h2; simp [mult, (hne_ij b₁ b₁).symm]
          · simp [mult, h1, h2]
      · simp only [hcond, ↓reduceIte]
        by_cases hbc : b₁ = c
        · have hcb2 : c ≠ b₂ := fun h => hcond ⟨hbc, h⟩
          refine Finset.prod_eq_zero (Finset.mem_univ (j, b₂)) ?_
          have hne1 : (j, b₂) ≠ (i, b₁) := (hne_ij b₁ b₂).symm
          have hne2 : (j, b₂) ≠ (i, c) := (hne_ij c b₂).symm
          have hne3 : (j, b₂) ≠ (j, c) := fun h => hcb2 (Prod.mk.inj h).2.symm
          simp [mult, hne1, hne2, hne3]
        · refine Finset.prod_eq_zero (Finset.mem_univ (i, b₁)) ?_
          have hne1 : (i, b₁) ≠ (i, c) := fun h => hbc (Prod.mk.inj h).2
          have hne2 : (i, b₁) ≠ (j, c) := hne_ij b₁ c
          have hne3 : (i, b₁) ≠ (j, b₂) := hne_ij b₁ b₂
          simp [mult, hne1, hne2, hne3]
  refine
    { μ_w := ghVecLaw d
      μ_X := ghMatLaw N d
      μ_ξ := zeroNoiseLaw N
      μ_q := ghVecLaw d
      prob_w := (Measure.isProbabilityMeasure_map_iff hmeas_v.aemeasurable).mpr inferInstance
      prob_X := (Measure.isProbabilityMeasure_map_iff hmeas_m.aemeasurable).mpr inferInstance
      prob_ξ := by unfold zeroNoiseLaw; infer_instance
      prob_q := (Measure.isProbabilityMeasure_map_iff hmeas_v.aemeasurable).mpr inferInstance
      int_w1 := fun c => hint_v _ (continuous_apply c)
      int_w2 := fun c₁ c₂ => hint_v _ ((continuous_apply c₁).mul (continuous_apply c₂))
      int_q2 := fun a₁ a₂ => hint_v _ ((continuous_apply a₁).mul (continuous_apply a₂))
      int_ξ1 := fun _ => integrable_dirac (by norm_num)
      int_ξ2 := fun _ _ => integrable_dirac (by norm_num)
      int_X1 := fun i b => hint_m _ (by fun_prop)
      int_X2 := fun i b₁ b₂ => hint_m _ (by fun_prop)
      int_X3 := fun i₁ i₂ b₁ b₂ c => hint_m _ (by fun_prop)
      int_X4 := fun i₁ i₂ b₁ b₂ c₁ c₂ => hint_m _ (by fun_prop)
      cov_w := ghVec_cov d
      cov_q := ghVec_cov d
      mean_ξ := fun i => by unfold zeroNoiseLaw; simp
      cov_ξ := fun i₁ i₂ => by unfold zeroNoiseLaw; simp
      cov_X := hcovX
      fourth_X := fun i j b₁ b₂ => ?_ }
  rw [integral_finsetSum _ fun c _ => hint_m _ (by fun_prop)]
  simp_rw [h4X i j b₁ b₂]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte]
      have hsplit : (∑ c : Fin d, if c = b₁ then (3 : ℝ) else 1) =
          (∑ _c : Fin d, (1 : ℝ)) + ∑ c : Fin d, if c = b₁ then (2 : ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
      rw [hsplit]
      simp [Finset.sum_const, Fintype.card_fin]
      ring
    · simp [hb]
  · simp only [hij, ↓reduceIte]
    by_cases hb : b₁ = b₂
    · subst hb
      have hpt : ∀ c : Fin d, (if b₁ = c ∧ c = b₁ then (1 : ℝ) else 0) = if c = b₁ then 1 else 0 := by
        intro c; by_cases h : c = b₁
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hpt]; simp
    · have hpt : ∀ c : Fin d, (if b₁ = c ∧ c = b₂ then (1 : ℝ) else 0) = 0 := by
        intro c; by_cases h : b₁ = c ∧ c = b₂
        · exact absurd (h.1.trans h.2) hb
        · simp [h]
      simp_rw [hpt]; simp [hb]

/-- Concrete regime for the flagship non-vacuous witness: `d = 4, N = 16, κ₄ = 3, σ² = 0`. -/
abbrev witnessRegime4x16 : ICLRegime where
  d := 4
  N := 16
  κ₄ := 3
  σ₂ := 0
  hd := by omega
  hN := by omega
  hκ := by norm_num
  hσ := le_rfl

/-- **Concrete End-to-End Non-Vacuous Witness (`d = 4, N = 16, κ₄ = 3, σ² = 0, η = 1/4, T = 6, ε = 1/100`):**
On the genuine finite probability space `M := gaussHermite6ICLMeasure 4 16` (exact Gaussian 4th
moment `κ₄ = 3`):
1. Exact Bayes-optimal 1-step in-context GD predictor is `W* = (16 / 21) • I₄` with exact minimum
   population MSE `iclPopMSE M W* = 20 / 21` (vs. zero-initialization MSE `iclPopMSE M 0 = 4`).
2. After ONLY **`T = 6`** steps of task-blind GD from **`W₀ = 0`** at step size `η = 1 / 4`:
   - `frobNormSq (W(6) - W*) ≤ 1 / 100`, and
   - `iclPopMSE M (W(6)) ≤ 20 / 21 + 21 / 1600 < 1` (strictly beating the trivial zero predictor
     risk `4` by more than a factor of 4!). -/
theorem icl_concrete_witness_d4_N16 :
    witnessRegime4x16.WStar = ((16 / 21 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    iclPopMSE (gaussHermite6ICLMeasure 4 16 (by omega) (by omega)) 0 = 4 ∧
    iclPopMSE (gaussHermite6ICLMeasure 4 16 (by omega) (by omega)) witnessRegime4x16.WStar = 20 / 21 ∧
    frobNormSq (witnessRegime4x16.popGDTraj (1 / 4) 6 - witnessRegime4x16.WStar) ≤ 1 / 100 ∧
    iclPopMSE (gaussHermite6ICLMeasure 4 16 (by omega) (by omega))
      (witnessRegime4x16.popGDTraj (1 / 4) 6) ≤ 20 / 21 + 21 / 1600 ∧
    iclPopMSE (gaussHermite6ICLMeasure 4 16 (by omega) (by omega))
      (witnessRegime4x16.popGDTraj (1 / 4) 6) < 1 := by
  let M := gaussHermite6ICLMeasure 4 16 (by omega) (by omega)
  have hc : witnessRegime4x16.cEff = 21 / 16 := by
    unfold witnessRegime4x16 ICLRegime.cEff; norm_num
  have hα : witnessRegime4x16.alphaStar = 16 / 21 := by
    unfold witnessRegime4x16 ICLRegime.alphaStar; norm_num
  have hopt : witnessRegime4x16.optMSE = 20 / 21 := by
    unfold witnessRegime4x16 ICLRegime.optMSE; norm_num
  have hWstar_eq : witnessRegime4x16.WStar = ((16 / 21 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    unfold ICLRegime.WStar; rw [hα]
  have h0 : iclPopMSE M 0 = 4 := by
    rw [iclPopMSE_eq_quadLoss]
    unfold ICLRegime.quadLoss
    simp [frobNormSq, Matrix.trace]
  have hopt_mse : iclPopMSE M witnessRegime4x16.WStar = 20 / 21 := by
    have h := (iclPopMSE_completion_and_unique_minimizer M witnessRegime4x16.WStar).2.1
    change iclPopMSE M witnessRegime4x16.WStar = witnessRegime4x16.optMSE at h
    rw [h, hopt]
  have hη1 : 2 * (1 / 4 : ℝ) * witnessRegime4x16.cEff ≤ 1 := by rw [hc]; norm_num
  have hconv := popGDTraj_convergence (R := witnessRegime4x16) M (by norm_num) hη1 6
  have hWstar_norm : frobNormSq witnessRegime4x16.WStar = 1024 / 441 := by
    rw [hWstar_eq, frobNormSq_matrix_smul, frobNormSq_one]; norm_num
  have hfrob_le : frobNormSq (witnessRegime4x16.popGDTraj (1 / 4) 6 - witnessRegime4x16.WStar) ≤
      1 / 100 := by
    rw [hconv.1, hc, hWstar_norm]
    norm_num
  have hmse_le : iclPopMSE M (witnessRegime4x16.popGDTraj (1 / 4) 6) ≤ 20 / 21 + 21 / 1600 := by
    have hcomp := (iclPopMSE_completion_and_unique_minimizer M
      (witnessRegime4x16.popGDTraj (1 / 4) 6)).1
    change iclPopMSE M (witnessRegime4x16.popGDTraj (1 / 4) 6) =
      witnessRegime4x16.optMSE +
        witnessRegime4x16.cEff *
          frobNormSq (witnessRegime4x16.popGDTraj (1 / 4) 6 - witnessRegime4x16.WStar) at hcomp
    rw [hcomp, hopt, hc]
    linarith
  exact ⟨hWstar_eq, h0, hopt_mse, hfrob_le, hmse_le, by linarith⟩

end ConcreteWitnesses

/-! ## Section 6: Index-Dependent `Objects.FamilySetup`, First-Class `TheoremFamily` & `Dominates` -/

section TheoremFamiliesAndDominance

/-- Index-dependent **`Objects.FamilySetup ℕ`** (`S2-GAP-1`) packaging the emergent `N → ∞`
in-context linear regression family for fixed dimension `d ≥ 1` and kurtosis `κ₄ = 3` (using our
concrete 6-point Gauss-Hermite exact measure `gaussHermite6ICLMeasure d (max N 1)`). -/
def iclScalingFamily (d : ℕ) (hd : 1 ≤ d) : FamilySetup ℕ where
  indexFilter := Filter.atTop
  inSpace N := (Fin (max N 1) → Fin d → ℝ) × (Fin (max N 1) → ℝ) × (Fin d → ℝ)
  labelSpace _ := ℝ
  outSpace _ := ℝ
  paramSpace _ := Matrix (Fin d) (Fin d) ℝ
  stateSpace _ := Matrix (Fin d) (Fin d) ℝ
  timeDomain _ := ℕ
  dataSpace N := Fin 1 → ((Fin (max N 1) → Fin d → ℝ) × (Fin (max N 1) → ℝ) × (Fin d → ℝ)) × ℝ
  instMeasIn _ := inferInstance
  instMeasLabel _ := inferInstance
  instZeroTime _ := inferInstance
  instMeasState _ := inferInstance
  instMeasData _ := inferInstance
  setupAt N :=
    let M := gaussHermite6ICLMeasure d (max N 1) hd (le_max_right N 1)
    let promptMap : (Fin d → ℝ) × (Fin (max N 1) → Fin d → ℝ) × (Fin (max N 1) → ℝ) × (Fin d → ℝ) →
        ((Fin (max N 1) → Fin d → ℝ) × (Fin (max N 1) → ℝ) × (Fin d → ℝ)) :=
      fun p => (p.2.1, fun i => vecDot p.1 (p.2.1 i) + p.2.2.1 i, p.2.2.2)
    let popLaw := M.jointLaw.map promptMap
    { world :=
        { population := popLaw
          task := Kernel.deterministic (fun _ => (0 : ℝ)) measurable_const }
      sampling := StatLean.StatisticalLearning.sampleLaw
        (popLaw ⊗ₘ Kernel.deterministic (fun _ => (0 : ℝ)) measurable_const) 1
      model := fun W p => linAttnPred W p.1 p.2.1 p.2.2
      algorithm :=
        { init := Measure.dirac 0
          stateLaw := fun _ t =>
            let R_N : ICLRegime := ⟨d, max N 1, 3, 0, hd, le_max_right N 1, by norm_num, le_rfl⟩
            Measure.dirac (R_N.popGDTraj (1 / 4) t)
          stateLaw_zero := fun _ => by
            dsimp only [ICLRegime.popGDTraj]
          params := id }
      loss := fun o y => (((o - y) ^ 2 : ℝ) : EReal) }

/-- Shared carrier for general-kurtosis vs. Gaussian-kurtosis (`κ₄ = 3`) ICL population MSE
completion-of-squares and unique minimizer. -/
structure ICLPopMSECarrier where
  R : ICLRegime
  M : IsotropicICLMeasure R
  W : Matrix (Fin R.d) (Fin R.d) ℝ

/-- First-class `TheoremFamily` for exact completion-of-squares and unique Bayes-optimal 1-step GD
minimizer `W*` across ALL isotropic fourth-moment kurtoses `κ₄ ≥ 1`. -/
def iclPopMSEMinimizer_theoremFamily : TheoremFamily ICLPopMSECarrier where
  region := Set.univ
  conclusion := fun c =>
    iclPopMSE c.M c.W = c.R.optMSE + c.R.cEff * frobNormSq (c.W - c.R.WStar) ∧
    iclPopMSE c.M c.R.WStar = c.R.optMSE ∧
    c.R.optMSE ≤ iclPopMSE c.M c.W ∧
    (iclPopMSE c.M c.W = c.R.optMSE ↔ c.W = c.R.WStar)
  family := .optimization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := fun c _ => iclPopMSE_completion_and_unique_minimizer c.M c.W

/-- First-class `TheoremFamily` for the Gaussian-kurtosis (`κ₄ = 3`) specialization. -/
def iclGaussianKurtosisMinimizer_theoremFamily : TheoremFamily ICLPopMSECarrier where
  region := {c | c.R.κ₄ = 3}
  conclusion := fun c =>
    c.R.WStar = (((c.R.N : ℝ) / ((c.R.N : ℝ) + (c.R.d : ℝ) + 1 + c.R.σ₂)) •
      (1 : Matrix (Fin c.R.d) (Fin c.R.d) ℝ)) ∧
    iclPopMSE c.M c.R.WStar =
      (c.R.d : ℝ) * (((c.R.d : ℝ) + 1 + c.R.σ₂) / ((c.R.N : ℝ) + (c.R.d : ℝ) + 1 + c.R.σ₂)) ∧
    ∀ W' : Matrix (Fin c.R.d) (Fin c.R.d) ℝ, iclPopMSE c.M c.R.WStar ≤ iclPopMSE c.M W'
  family := .optimization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := fun c hc => by
    have hg := iclPopMSE_gaussian_kurtosis_minimizer hc c.M
    refine ⟨hg.1, ?_, fun W' => ?_⟩
    · rw [hg.2, mul_div_assoc]
    · have hopt := iclPopMSE_completion_and_unique_minimizer c.M W'
      rw [hopt.2.1]
      exact hopt.2.2.1

/-- **Kernel-Checked Dominance**: general-kurtosis ICL population MSE characterization dominates
the Gaussian-kurtosis (`κ₄ = 3`) specialization! -/
theorem iclPopMSE_dominates_gaussianKurtosis :
    Dominates
      iclPopMSEMinimizer_theoremFamily.toClaimSpec
      iclGaussianKurtosisMinimizer_theoremFamily.toClaimSpec := by
  refine ⟨Set.subset_univ _, ?_⟩
  intro c hc _
  exact iclGaussianKurtosisMinimizer_theoremFamily.proved c hc

/-- Concrete 1D Rademacher (`κ₄ = 1`) `IsotropicICLMeasure` witness (`d = 1, N = 1, κ₄ = 1, σ² = 0`)
proving strict dominance of general kurtosis over Gaussian kurtosis (`κ₄ = 3`). -/
def rademacher1x1ICLMeasure :
    IsotropicICLMeasure ⟨1, 1, 1, 0, le_rfl, le_rfl, le_rfl, le_rfl⟩ := by
  let fVec : Bool → Fin 1 → ℝ := fun b _ => if b then 1 else -1
  let fMat : Bool → Fin 1 → Fin 1 → ℝ := fun b _ _ => if b then 1 else -1
  have hmv : Measurable fVec := measurable_of_countable _
  have hmm : Measurable fMat := measurable_of_countable _
  let μv : Measure (Fin 1 → ℝ) := (uniformFintypeMeasure Bool).map fVec
  let μm : Measure (Fin 1 → Fin 1 → ℝ) := (uniformFintypeMeasure Bool).map fMat
  have hpb : IsProbabilityMeasure (uniformFintypeMeasure Bool) :=
    isProbabilityMeasure_uniformFintype Bool
  have hfv : ∀ g : (Fin 1 → ℝ) → ℝ, Continuous g → Integrable g μv := fun g hg =>
    (integrable_map_measure hg.aestronglyMeasurable hmv.aemeasurable).mpr Integrable.of_finite
  have hfm : ∀ g : (Fin 1 → Fin 1 → ℝ) → ℝ, Continuous g → Integrable g μm := fun g hg =>
    (integrable_map_measure hg.aestronglyMeasurable hmm.aemeasurable).mpr Integrable.of_finite
  have hint_v : ∀ g : (Fin 1 → ℝ) → ℝ, Continuous g →
      ∫ x, g x ∂μv = (g (fun _ => 1) + g (fun _ => -1)) / 2 := by
    intro g hg
    rw [integral_map hmv.aemeasurable hg.aestronglyMeasurable, integral_uniformFintype]
    simp [fVec, Fintype.card_bool]
    ring
  have hint_m : ∀ g : (Fin 1 → Fin 1 → ℝ) → ℝ, Continuous g →
      ∫ X, g X ∂μm = (g (fun _ _ => 1) + g (fun _ _ => -1)) / 2 := by
    intro g hg
    rw [integral_map hmm.aemeasurable hg.aestronglyMeasurable, integral_uniformFintype]
    simp [fMat, Fintype.card_bool]
    ring
  exact
    { μ_w := μv
      μ_X := μm
      μ_ξ := zeroNoiseLaw 1
      μ_q := μv
      prob_w := (Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).mpr hpb
      prob_X := (Measure.isProbabilityMeasure_map_iff hmm.aemeasurable).mpr hpb
      prob_ξ := by unfold zeroNoiseLaw; infer_instance
      prob_q := (Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).mpr hpb
      int_w1 := fun c => hfv _ (continuous_apply c)
      int_w2 := fun c₁ c₂ => hfv _ ((continuous_apply c₁).mul (continuous_apply c₂))
      int_q2 := fun a₁ a₂ => hfv _ ((continuous_apply a₁).mul (continuous_apply a₂))
      int_ξ1 := fun _ => integrable_dirac (by norm_num)
      int_ξ2 := fun _ _ => integrable_dirac (by norm_num)
      int_X1 := fun i b => hfm _ (by fun_prop)
      int_X2 := fun i b₁ b₂ => hfm _ (by fun_prop)
      int_X3 := fun i₁ i₂ b₁ b₂ c => hfm _ (by fun_prop)
      int_X4 := fun i₁ i₂ b₁ b₂ c₁ c₂ => hfm _ (by fun_prop)
      cov_w := fun a b => by
        have hab : a = b := Subsingleton.elim a b
        subst hab
        rw [hint_v _ (by fun_prop)]; norm_num
      cov_q := fun a b => by
        have hab : a = b := Subsingleton.elim a b
        subst hab
        rw [hint_v _ (by fun_prop)]; norm_num
      mean_ξ := fun _ => by unfold zeroNoiseLaw; simp
      cov_ξ := fun _ _ => by unfold zeroNoiseLaw; simp
      cov_X := fun i b₁ b₂ => by
        have hb : b₁ = b₂ := Subsingleton.elim b₁ b₂
        subst hb
        rw [hint_m _ (by fun_prop)]; norm_num
      fourth_X := fun i j b₁ b₂ => by
        have hij : i = j := Subsingleton.elim i j
        have hb : b₁ = b₂ := Subsingleton.elim b₁ b₂
        subst hij; subst hb
        rw [hint_m _ (by fun_prop)]
        simp }

/-- **Kernel-Checked Strict Dominance**: general-kurtosis ICL population MSE strictly dominates
Gaussian-kurtosis (`κ₄ = 3`), witnessed by the concrete 1D Rademacher (`κ₄ = 1`) exact measure! -/
theorem iclPopMSE_strictlyDominates_gaussianKurtosis :
    StrictlyDominates
      iclPopMSEMinimizer_theoremFamily.toClaimSpec
      iclGaussianKurtosisMinimizer_theoremFamily.toClaimSpec := by
  refine ⟨iclPopMSE_dominates_gaussianKurtosis, ?_⟩
  intro hrev
  let c : ICLPopMSECarrier :=
    ⟨⟨1, 1, 1, 0, le_rfl, le_rfl, le_rfl, le_rfl⟩, rademacher1x1ICLMeasure, 0⟩
  have h3 : c.R.κ₄ = 3 := by
    simpa [iclGaussianKurtosisMinimizer_theoremFamily] using hrev.1 (Set.mem_univ c)
  have h1 : c.R.κ₄ = 1 := rfl
  linarith

/-- Shared carrier for general measurable-space vs. `[Fintype]` finite-meta-task empirical ridge
GD excess ICL risk bounds (`StabilityTransfer` upgrade). -/
structure ICLEmpiricalExcessRiskCarrier (d N B : ℕ) (Z : Type*) [MeasurableSpace Z] where
  P : Measure Z
  bp : BoundedPromptSpace d N Z
  lam : ℝ
  η : ℝ
  T : ℕ
  W_ref : Matrix (Fin d) (Fin d) ℝ

/-- First-class `TheoremFamily` for the **general measurable-space** finite-`B`, finite-`T`
empirical ridge GD excess ICL risk bound (powered by `Theorems.Generalization.StabilityTransfer`). -/
def iclGeneralMeasurableExcessRisk_theoremFamily (d N B : ℕ) (hB : 1 ≤ B)
    (Z : Type*) [MeasurableSpace Z] :
    TheoremFamily (ICLEmpiricalExcessRiskCarrier d N B Z) where
  region := {c | IsProbabilityMeasure c.P ∧
      (∀ a b : Fin d, Measurable (fun z : Z => (c.bp.toPrompt z).feat a b)) ∧
      Measurable (fun z : Z => (c.bp.toPrompt z).yq) ∧
      0 < c.lam ∧ 0 < c.η ∧ c.η * (c.lam + 2 * c.bp.R_Φ ^ 2) ≤ 1}
  conclusion := fun c =>
    ∫ S, StatLean.StatisticalLearning.risk c.P
          (fun W z => iclPromptLoss W (c.bp.toPrompt z))
          (empRidgeGDTraj (fun m => c.bp.toPrompt (S m)) c.lam c.η c.T)
        ∂(StatLean.StatisticalLearning.sampleLaw c.P B) ≤
      StatLean.StatisticalLearning.risk c.P
          (fun W z => iclPromptLoss W (c.bp.toPrompt z)) c.W_ref +
        (c.lam / 2) * frobNormSq c.W_ref +
        2 * (c.bp.lossLip c.lam) ^ 2 / (c.lam * (B : ℝ)) +
        c.bp.lossLip c.lam * c.bp.radiusW c.lam * Real.sqrt ((1 - c.η * c.lam) ^ c.T)
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }
  proved := fun c hc => by
    rcases hc with ⟨hprob, hmf, hmy, hlam, hη0, hηL⟩
    have := hprob
    exact finiteMetaTask_empiricalGD_excess_risk_bound_general hB c.P c.bp hmf hmy
      hlam hη0 hηL c.T c.W_ref

/-- First-class `TheoremFamily` for the finite-space specialization (`Nonempty (Fintype Z)` +
`MeasurableSingletonClass Z`). -/
def iclFintypeExcessRisk_theoremFamily (d N B : ℕ) (hB : 1 ≤ B)
    (Z : Type*) [MeasurableSpace Z] :
    TheoremFamily (ICLEmpiricalExcessRiskCarrier d N B Z) where
  region := {c | Nonempty (Fintype Z) ∧ MeasurableSingletonClass Z ∧
      IsProbabilityMeasure c.P ∧
      0 < c.lam ∧ 0 < c.η ∧ c.η * (c.lam + 2 * c.bp.R_Φ ^ 2) ≤ 1}
  conclusion := fun c =>
    ∫ S, StatLean.StatisticalLearning.risk c.P
          (fun W z => iclPromptLoss W (c.bp.toPrompt z))
          (empRidgeGDTraj (fun m => c.bp.toPrompt (S m)) c.lam c.η c.T)
        ∂(StatLean.StatisticalLearning.sampleLaw c.P B) ≤
      StatLean.StatisticalLearning.risk c.P
          (fun W z => iclPromptLoss W (c.bp.toPrompt z)) c.W_ref +
        (c.lam / 2) * frobNormSq c.W_ref +
        2 * (c.bp.lossLip c.lam) ^ 2 / (c.lam * (B : ℝ)) +
        c.bp.lossLip c.lam * c.bp.radiusW c.lam * Real.sqrt ((1 - c.η * c.lam) ^ c.T)
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }
  proved := fun c hc => by
    rcases hc with ⟨⟨hfin⟩, hsing, hprob, hlam, hη0, hηL⟩
    have := hfin
    have := hsing
    have := hprob
    exact finiteMetaTask_empiricalGD_excess_risk_bound hB c.P c.bp hlam hη0 hηL c.T c.W_ref

/-- **Kernel-Checked Dominance**: the general measurable-space `StabilityTransfer` excess-risk
bound dominates the legacy `[Fintype Z]` specialization! -/
theorem iclGeneralMeasurable_dominates_fintype (d N B : ℕ) (hB : 1 ≤ B)
    (Z : Type*) [MeasurableSpace Z] :
    Dominates
      (iclGeneralMeasurableExcessRisk_theoremFamily d N B hB Z).toClaimSpec
      (iclFintypeExcessRisk_theoremFamily d N B hB Z).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  intro c hc
  rcases hc with ⟨⟨hfin⟩, hsing, hprob, hlam, hη0, hηL⟩
  have := hfin
  have := hsing
  exact ⟨hprob, fun _ _ => measurable_of_countable _, measurable_of_countable _, hlam, hη0, hηL⟩

/-- **Kernel-Checked Strict Dominance on Continuous Space `Z = ℝ`**: on continuous `ℝ` (with
standard Borel σ-algebra), the general measurable-space `StabilityTransfer` bound strictly
dominates the `[Fintype]` specialization (whose region is empty on `ℝ`, while the general region is
non-vacuously witnessed by `Measure.dirac 0` and the constant zero prompt)! -/
theorem iclGeneralMeasurable_strictlyDominates_fintype_real (d N B : ℕ) (hB : 1 ≤ B) :
    StrictlyDominates
      (iclGeneralMeasurableExcessRisk_theoremFamily d N B hB ℝ).toClaimSpec
      (iclFintypeExcessRisk_theoremFamily d N B hB ℝ).toClaimSpec := by
  refine ⟨iclGeneralMeasurable_dominates_fintype d N B hB ℝ, ?_⟩
  intro hrev
  let bp0 : BoundedPromptSpace d N ℝ :=
    { toPrompt := fun _ => ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩
      R_Φ := 0
      R_y := 0
      hRΦ := le_rfl
      hRy := le_rfl
      feat_le := fun _ => by simp [ICLPrompt.feat, promptFeatureMatrix, iclContextSummary, frobNormSq]
      target_le := fun _ => by simp }
  let c : ICLEmpiricalExcessRiskCarrier d N B ℝ :=
    { P := Measure.dirac 0
      bp := bp0
      lam := 1
      η := 1
      T := 1
      W_ref := 0 }
  have hc_mem : c ∈ (iclGeneralMeasurableExcessRisk_theoremFamily d N B hB ℝ).region := by
    refine ⟨inferInstance, fun _ _ => ?_, measurable_const,
      by norm_num, by norm_num, by simp [c, bp0]⟩
    simp [c, bp0, ICLPrompt.feat, promptFeatureMatrix, iclContextSummary]
  obtain ⟨⟨hfin⟩, _⟩ := hrev.1 hc_mem
  exact Infinite.not_finite (Finite.of_fintype ℝ)

/-- Carrier for zero-initialized population GD geometric convergence (`popGDTraj_convergence`). -/
structure ICLPopGDCarrier where
  R : ICLRegime
  M : IsotropicICLMeasure R
  η : ℝ
  t : ℕ

/-- First-class `TheoremFamily` for zero-initialized task-blind GD convergence to `W*`. -/
def iclPopGDConvergence_theoremFamily : TheoremFamily ICLPopGDCarrier where
  region := {c | 0 < c.η ∧ 2 * c.η * c.R.cEff ≤ 1}
  conclusion := fun c =>
    frobNormSq (c.R.popGDTraj c.η c.t - c.R.WStar) =
      (1 - 2 * c.η * c.R.cEff) ^ (2 * c.t) * frobNormSq c.R.WStar ∧
    frobNormSq (c.R.popGDTraj c.η c.t - c.R.WStar) ≤
      (1 - 2 * c.η * c.R.cEff) ^ c.t * frobNormSq c.R.WStar ∧
    iclPopMSE c.M (c.R.popGDTraj c.η c.t) - c.R.optMSE =
      c.R.cEff * (1 - 2 * c.η * c.R.cEff) ^ (2 * c.t) * frobNormSq c.R.WStar
  family := .optimization
  signature :=
    { observable := .optimization
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := fun c hc => by
    have h := popGDTraj_convergence c.M hc.1 hc.2 c.t
    refine ⟨h.1, ?_, h.2.2.1⟩
    rw [show 2 * c.η * c.R.cEff = c.η * (2 * c.R.cEff) by ring]
    exact h.2.1

end TheoremFamiliesAndDominance

end OpenTheory.Theorems.Optimization.ICLLinearAttentionGD
