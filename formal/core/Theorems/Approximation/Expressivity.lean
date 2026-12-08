import Assumptions.Learner.Architecture
import Assumptions.World.Task
import Objects.Architecture.Components
import Objects.Architecture.Feedforward
import Objects.Derived
import Objects.Objective.LossAtom
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Expressivity: Biasless Zero-Input Obstruction, Multi-Index Subspace Lifting & Exact Interpolation

Migrates and strengthens `Theory/Function/Expressivity.lean` directly onto the Stage 2 spine
(`Objects.Architecture.Zoo.deepMlp`, `Objects.Objective.LossAtom.mae`, `Objects.Derived.realEmpRisk`,
`Assumptions.World.Task.MultiIndex`, and `Problems.TheoremFamily`), pruning the unused
`NonPolynomial` definition:

1. **Biasless Zero-Input Obstruction (`biasless_zero_sample_obstruction`,
   `deepMlp_relu_biasless_zero_sample_obstruction`)**: if `σ 0 = 0` (in particular for biasless
   `Objects.Architecture.Zoo.deepMlp .relu d [m] 1`), then any zero-input sample has exact `mae`
   empirical risk `|target 0|`.
2. **General `MultiIndex` Subspace Lifting (`multiIndexLift_forward_eq`,
   `deepMlp_relu_biasless_multiIndex_lift`)**: for **any** `Assumptions.World.Task.MultiIndex k f`
   factoring through a continuous linear map `W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k)`
   (strictly generalizing coordinate-aligned `coordinateLift`), any `k`-dimensional biasless
   network lifts losslessly to an ambient `d`-dimensional network with identical outputs and
   identical `LossAtom.mae` empirical risk.
3. **Explicit 1-Neuron-per-Sample Interpolator & Constant-Anchor Realizability**:
   * `exists_exact_sample_interpolator_of_anchor` (and ReLU `Zoo.deepMlp .relu d [n] 1` instantiation
     with anchor `c = 1`),
   * `exists_multiIndex_approximation_of_signal_net`,
   * `exists_subspace_approximation_of_nonzero_origin`.
4. **Canonical `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` Edges**:
   `multiIndexApproximationTransferFamily ⪰ coordinateLiftApproximationTransferFamily`, plus
   `biaslessZeroInputObstructionFamily`.
-/

noncomputable section

open Spec TorchLean
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Objective
open OpenTheory.Objects.Derived OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World.Task OpenTheory.Assumptions.Learner.Architecture
open OpenTheory.Problems
open scoped BigOperators

namespace OpenTheory.Theorems.Approximation

/-! ## Section 1: Biasless Two-Layer Evaluation & `LossAtom.mae` Empirical Risk -/

/-- Biasless two-layer scalar network evaluation `x ↦ ∑ r, w₂ r * σ (∑ j, W₁ r j * x j)`. -/
def biaslessForward {d m : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ r : Fin m, w₂ r * σ (∑ j : Fin d, W₁ r j * x j)

/-- Exact correspondence between biasless `Objects.Architecture.Zoo.deepMlp .relu d [m] 1`
(zero hidden & readout biases) and `biaslessForward (fun z => max z 0)`. -/
def biaslessDeepMlpPack {d m : ℕ} (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) :
    TensorPack ℝ (Zoo.deepMlpParams d [m] 1) :=
  .cons (Torch.matrix W₁)
    (.cons (Torch.vector fun _ => 0)
      (.cons (Torch.matrix (Matrix.of fun (_ : Fin 1) (r : Fin m) => w₂ r))
        (.cons (Torch.vector fun _ => 0) .nil)))

theorem deepMlp_relu_oneHidden_biasless_eval {d m : ℕ}
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (x : Fin d → ℝ) :
    Tensor.getScalar
        ((Zoo.deepMlp .relu d [m] 1).apply (biaslessDeepMlpPack W₁ w₂) (Torch.vector x)) 0 =
      biaslessForward (fun z => max z 0) W₁ w₂ x := by
  change Tensor.getScalar
      (linearSpec ⟨Torch.matrix (Matrix.of fun (_ : Fin 1) (r : Fin m) => w₂ r),
          Torch.vector fun _ => 0⟩
        (Activation.reluSpec (linearSpec ⟨Torch.matrix W₁, Torch.vector fun _ => 0⟩
          (Torch.vector x)))) 0 = _
  rw [Torch.affine_coordinate]
  simp only [Torch.get2_matrix, Torch.getScalar_vector, Matrix.of_apply, add_zero]
  unfold biaslessForward
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  have hrelu : Tensor.getScalar
      (Activation.reluSpec (linearSpec ⟨Torch.matrix W₁, Torch.vector fun _ => 0⟩
        (Torch.vector x))) r =
      max (Tensor.getScalar (linearSpec ⟨Torch.matrix W₁, Torch.vector fun _ => 0⟩
        (Torch.vector x)) r) 0 := by
    simp [Activation.reluSpec, Tensor.getScalar_eq_apply, Tensor.map,
      Activation.Math.reluSpec_eq_max]
  rw [hrelu, Torch.affine_coordinate]
  simp [Torch.get2_matrix, Torch.getScalar_vector]

/-- Empirical mean absolute error grounded directly on `Objects.Objective.LossAtom.mae`. -/
def empMaeError {X : Type*} {n : ℕ} (xs : Fin n → X) (pred target : X → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, LossAtom.mae.evalReal (pred (xs i)) (target (xs i))

theorem lossAtom_mae_evalReal (o y : ℝ) : LossAtom.mae.evalReal o y = |o - y| := by
  simp [LossAtom.evalReal, LossAtom.evalEReal]

/-- `empMaeError` coincides identically with `Objects.Derived.realEmpRisk` on any setup whose loss
is `LossAtom.mae.evalEReal`. -/
theorem realEmpRisk_mae_eq_empMaeError {X Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace D] {n : ℕ}
    (s : Setup X ℝ ℝ Θ U T D) (hloss : s.loss = LossAtom.mae.evalEReal)
    (xs : Fin n → X) (target : X → ℝ) (θ : Θ) :
    realEmpRisk s (fun i => (xs i, target (xs i))) θ = empMaeError xs (s.model θ) target := by
  unfold realEmpRisk StatLean.StatisticalLearning.empRisk pointLossReal pointLoss empMaeError
  rw [hloss]
  rfl

theorem empMaeError_le_of_pointwise {X : Type*} {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) (pred target : X → ℝ) {ε : ℝ}
    (h : ∀ i, |pred (xs i) - target (xs i)| ≤ ε) :
    empMaeError xs pred target ≤ ε := by
  have npos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold empMaeError
  simp_rw [lossAtom_mae_evalReal]
  have hsum : ∑ i : Fin n, |pred (xs i) - target (xs i)| ≤ ∑ _i : Fin n, ε :=
    Finset.sum_le_sum fun i _ => h i
  have hconst : ∑ _i : Fin n, ε = (n : ℝ) * ε := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hmul := mul_le_mul_of_nonneg_left (hsum.trans_eq hconst) (inv_nonneg.mpr npos.le)
  have hcancel : ((n : ℝ)⁻¹) * ((n : ℝ) * ε) = ε := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt npos), one_mul]
  exact hmul.trans_eq hcancel

/-! ## Section 2: Biasless Zero-Input Obstruction -/

theorem biaslessForward_zero_eq {d m : ℕ} (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) :
    biaslessForward σ W₁ w₂ (fun _ => 0) = (∑ r : Fin m, w₂ r) * σ 0 := by
  unfold biaslessForward
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp

theorem biaslessForward_zero_of_act_zero {d m : ℕ} {σ : ℝ → ℝ} (hσ₀ : σ 0 = 0)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) :
    biaslessForward σ W₁ w₂ (fun _ => 0) = 0 := by
  rw [biaslessForward_zero_eq, hσ₀, mul_zero]

/-- **Biasless Zero-Sample Obstruction**: if `σ 0 = 0` and all sample inputs are `0`, every
biasless two-layer network suffers exact `LossAtom.mae` empirical error `|target 0|`. -/
theorem biasless_zero_sample_obstruction {d m n : ℕ} (hn : 0 < n)
    (σ : ℝ → ℝ) (hσ₀ : σ 0 = 0)
    (xs : Fin n → (Fin d → ℝ)) (hX₀ : ∀ i, xs i = fun _ => 0)
    (target : (Fin d → ℝ) → ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) :
    empMaeError xs (biaslessForward σ W₁ w₂) target = |target (fun _ => 0)| := by
  have npos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold empMaeError
  simp_rw [lossAtom_mae_evalReal]
  have hterm : ∀ i : Fin n, |biaslessForward σ W₁ w₂ (xs i) - target (xs i)| =
      |target (fun _ => 0)| := by
    intro i
    rw [hX₀ i, biaslessForward_zero_of_act_zero hσ₀, zero_sub, abs_neg]
  have hsum : (∑ i : Fin n, |biaslessForward σ W₁ w₂ (xs i) - target (xs i)|) =
      (n : ℝ) * |target (fun _ => 0)| := by
    calc (∑ i : Fin n, |biaslessForward σ W₁ w₂ (xs i) - target (xs i)|)
        = ∑ _i : Fin n, |target (fun _ => 0)| := Finset.sum_congr rfl fun i _ => hterm i
      _ = (n : ℝ) * |target (fun _ => 0)| := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt npos), one_mul]

/-- Specialization to biasless `Objects.Architecture.Zoo.deepMlp .relu d [m] 1`. -/
theorem deepMlp_relu_biasless_zero_sample_obstruction {d m n : ℕ} (hn : 0 < n)
    (xs : Fin n → (Fin d → ℝ)) (hX₀ : ∀ i, xs i = fun _ => 0)
    (target : (Fin d → ℝ) → ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) :
    empMaeError xs
      (fun x => Tensor.getScalar
        ((Zoo.deepMlp .relu d [m] 1).apply (biaslessDeepMlpPack W₁ w₂) (Torch.vector x)) 0)
      target = |target (fun _ => 0)| := by
  have hfun : (fun x => Tensor.getScalar
      ((Zoo.deepMlp .relu d [m] 1).apply (biaslessDeepMlpPack W₁ w₂) (Torch.vector x)) 0) =
      biaslessForward (fun z => max z 0) W₁ w₂ :=
    funext fun x => deepMlp_relu_oneHidden_biasless_eval W₁ w₂ x
  rw [hfun]
  exact biasless_zero_sample_obstruction hn (fun z => max z 0) (by norm_num) xs hX₀ target W₁ w₂

/-! ## Section 3: General `MultiIndex` Linear-Subspace Lifting -/

/-- Canonical matrix representation of a continuous linear map
`W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k)` in the standard Euclidean bases. -/
def clmMatrix {d k : ℕ} (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun i j => W (EuclideanSpace.single j 1) i

theorem clmMatrix_mulVec_eq {d k : ℕ}
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin k) :
    (∑ j : Fin d, clmMatrix W i j * x j) = W x i := by
  have hx : x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  have hsum_apply :
      (∑ j : Fin d, W (x j • EuclideanSpace.single j (1 : ℝ))).ofLp i =
        ∑ j : Fin d, (W (x j • EuclideanSpace.single j (1 : ℝ))).ofLp i := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  change ∑ j : Fin d, clmMatrix W i j * x.ofLp j =
    (∑ j : Fin d, W (x j • EuclideanSpace.single j (1 : ℝ))).ofLp i
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  simp only [clmMatrix, Matrix.of_apply]
  ring

/-- **General `MultiIndex` Weight Lift**: compose first-layer signal weights `W₁_sig : Fin m × Fin k`
with the matrix of ANY linear feature map `W : ℝ^d →L ℝ^k` via matrix multiplication `W₁_sig * clmMatrix W`. -/
def multiIndexLiftWeights {d k m : ℕ}
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (W₁_sig : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  W₁_sig * clmMatrix W

theorem multiIndexLiftWeights_dot_eq {d k m : ℕ}
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (W₁_sig : Matrix (Fin m) (Fin k) ℝ) (r : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin d, multiIndexLiftWeights W W₁_sig r j * x j) =
      ∑ i : Fin k, W₁_sig r i * (W x i) := by
  unfold multiIndexLiftWeights
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← clmMatrix_mulVec_eq W x i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Exact `MultiIndex` Forward Lifting**: lifting signal weights through `W₁_sig * clmMatrix W`
realizes `net_sig ∘ W` identically on all of `EuclideanSpace ℝ (Fin d)`. -/
theorem multiIndexLift_forward_eq {d k m : ℕ} (σ : ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (W₁_sig : Matrix (Fin m) (Fin k) ℝ) (w₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    biaslessForward σ (multiIndexLiftWeights W W₁_sig) w₂ (fun j => x j) =
      biaslessForward σ W₁_sig w₂ (fun i => W x i) := by
  unfold biaslessForward
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [multiIndexLiftWeights_dot_eq]

/-- Direct `Objects.Architecture.Zoo.deepMlp .relu` version of `multiIndexLift_forward_eq`. -/
theorem deepMlp_relu_biasless_multiIndex_lift {d k m : ℕ}
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (W₁_sig : Matrix (Fin m) (Fin k) ℝ) (w₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tensor.getScalar
        ((Zoo.deepMlp .relu d [m] 1).apply
          (biaslessDeepMlpPack (multiIndexLiftWeights W W₁_sig) w₂)
          (Torch.vector fun j => x j)) 0 =
      Tensor.getScalar
        ((Zoo.deepMlp .relu k [m] 1).apply
          (biaslessDeepMlpPack W₁_sig w₂)
          (Torch.vector fun i => W x i)) 0 := by
  rw [deepMlp_relu_oneHidden_biasless_eval, deepMlp_relu_oneHidden_biasless_eval]
  exact multiIndexLift_forward_eq (fun z => max z 0) W W₁_sig w₂ x

/-- Coordinate projection `Fin d → Fin k` (`k ≤ d`) as a continuous linear map
`EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k)`, certifying `Assumptions.World.Task.MultiIndex k`. -/
def coordinateLiftCLM {d k : ℕ} (hk : k ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i : Fin k => x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }

/-- Every target depending only on the first `k ≤ d` coordinates satisfies
`Assumptions.World.Task.MultiIndex k`. -/
theorem coordinateLift_isMultiIndex {d k : ℕ} (hk : k ≤ d)
    (g : EuclideanSpace ℝ (Fin k) → ℝ) :
    MultiIndex k (fun x : EuclideanSpace ℝ (Fin d) => g (coordinateLiftCLM hk x)) :=
  ⟨coordinateLiftCLM hk, g, rfl⟩

/-! ## Section 4: Explicit Sample Interpolation & `MultiIndex` Approximation Transfer -/

/-- **Explicit 1-Neuron-per-Sample `MultiIndex` Interpolator**: if `σ 0 = 0`, `σ c ≠ 0`, and
projected sample points `W (xs j)` admit dual separating vectors `v : Fin n → Fin k → ℝ` with
`∑ l, v i l * (W (xs j) l) = if i = j then c else 0`, then a width-`n` biasless two-layer network
interpolates `f (xs j)` with exact zero `LossAtom.mae` empirical risk. -/
theorem exists_exact_sample_interpolator_of_anchor {d k n : ℕ}
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (xs : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin k) → ℝ)
    (σ : ℝ → ℝ) (hσ₀ : σ 0 = 0) {c : ℝ} (hc : σ c ≠ 0)
    (v : Fin n → Fin k → ℝ)
    (hv : ∀ i j : Fin n, (∑ l : Fin k, v i l * (W (xs j) l)) = if i = j then c else 0) :
    ∃ (W₁ : Matrix (Fin n) (Fin d) ℝ) (outW : Fin n → ℝ),
      (∀ j : Fin n, biaslessForward σ W₁ outW (fun a => xs j a) = g (W (xs j))) ∧
      empMaeError xs (fun x => biaslessForward σ W₁ outW (fun a => x a)) (fun x => g (W x)) = 0 := by
  let W₁_sig : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i l => v i l
  let w₂ : Fin n → ℝ := fun i => g (W (xs i)) / σ c
  refine ⟨multiIndexLiftWeights W W₁_sig, w₂, ?_, ?_⟩
  · intro j
    rw [multiIndexLift_forward_eq]
    unfold biaslessForward
    have hsum :
        (∑ r : Fin n, w₂ r * σ (∑ l : Fin k, W₁_sig r l * (W (xs j) l))) =
          ∑ r : Fin n, if r = j then g (W (xs j)) else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      change w₂ r * σ (∑ l : Fin k, v r l * (W (xs j) l)) = _
      rw [hv r j]
      split_ifs with hrj
      · subst hrj
        exact div_mul_cancel₀ _ hc
      · rw [hσ₀, mul_zero]
    rw [hsum]
    simp
  · unfold empMaeError
    simp_rw [lossAtom_mae_evalReal]
    have hzero : (∑ j : Fin n,
        |biaslessForward σ (multiIndexLiftWeights W W₁_sig) w₂ (fun a => xs j a) -
          g (W (xs j))|) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [multiIndexLift_forward_eq]
      unfold biaslessForward
      have hsum :
          (∑ r : Fin n, w₂ r * σ (∑ l : Fin k, W₁_sig r l * (W (xs j) l))) = g (W (xs j)) := by
        calc (∑ r : Fin n, w₂ r * σ (∑ l : Fin k, W₁_sig r l * (W (xs j) l)))
            = ∑ r : Fin n, if r = j then g (W (xs j)) else 0 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              change w₂ r * σ (∑ l : Fin k, v r l * (W (xs j) l)) = _
              rw [hv r j]
              split_ifs with hrj
              · subst hrj; exact div_mul_cancel₀ _ hc
              · rw [hσ₀, mul_zero]
          _ = g (W (xs j)) := by simp
      rw [hsum, sub_self, abs_zero]
    rw [hzero, mul_zero]

/-- ReLU `Objects.Architecture.Zoo.deepMlp .relu d [n] 1` instantiation of exact sample
interpolation (using anchor `c = 1`, `max 1 0 = 1 ≠ 0`). -/
theorem deepMlp_relu_exists_exact_interpolator {d k n : ℕ}
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (xs : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin k) → ℝ)
    (v : Fin n → Fin k → ℝ)
    (hv : ∀ i j : Fin n, (∑ l : Fin k, v i l * (W (xs j) l)) = if i = j then 1 else 0) :
    ∃ p : TensorPack ℝ (Zoo.deepMlpParams d [n] 1),
      (∀ j : Fin n,
        Tensor.getScalar ((Zoo.deepMlp .relu d [n] 1).apply p (Torch.vector fun a => xs j a)) 0 =
          g (W (xs j))) ∧
      empMaeError xs
        (fun x => Tensor.getScalar
          ((Zoo.deepMlp .relu d [n] 1).apply p (Torch.vector fun a => x a)) 0)
        (fun x => g (W x)) = 0 := by
  obtain ⟨W₁, w₂, hpt, herr⟩ :=
    exists_exact_sample_interpolator_of_anchor W xs g (fun z => max z 0)
      (by norm_num) (c := 1) (by norm_num) v hv
  refine ⟨biaslessDeepMlpPack W₁ w₂, ?_, ?_⟩
  · intro j
    rw [deepMlp_relu_oneHidden_biasless_eval]
    exact hpt j
  · have hfun : (fun x : EuclideanSpace ℝ (Fin d) =>
        Tensor.getScalar ((Zoo.deepMlp .relu d [n] 1).apply (biaslessDeepMlpPack W₁ w₂)
          (Torch.vector fun a => x a)) 0) =
        fun x => biaslessForward (fun z => max z 0) W₁ w₂ (fun a => x a) :=
      funext fun x => deepMlp_relu_oneHidden_biasless_eval W₁ w₂ (fun a => x a)
    rw [hfun]
    exact herr

/-- **`MultiIndex` Approximation Transfer**: for ANY `MultiIndex k f` target `f = g ∘ W`, if a
width-`m` biasless signal-subspace network approximates `g` within `ε` on `W (xs i)`, lifting it
produces an ambient width-`m` network with `LossAtom.mae` empirical error `≤ ε`. -/
theorem exists_multiIndex_approximation_of_signal_net {d k n : ℕ} (hn : 0 < n)
    (xs : Fin n → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ → ℝ) (ε : ℝ)
    (hmi : ∃ (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (g : EuclideanSpace ℝ (Fin k) → ℝ),
      f = g ∘ W ∧
      ∃ (m : ℕ) (W₁_sig : Matrix (Fin m) (Fin k) ℝ) (outW : Fin m → ℝ),
        ∀ i : Fin n, |biaslessForward σ W₁_sig outW (fun l => W (xs i) l) - g (W (xs i))| ≤ ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin d) ℝ) (outW : Fin m → ℝ),
      empMaeError xs (fun x => biaslessForward σ W₁ outW (fun a => x a)) f ≤ ε := by
  obtain ⟨W, g, rfl, m, W₁_sig, w₂, hpt⟩ := hmi
  refine ⟨m, multiIndexLiftWeights W W₁_sig, w₂, ?_⟩
  apply empMaeError_le_of_pointwise hn
  intro i
  rw [multiIndexLift_forward_eq]
  exact hpt i

/-- **Constant-Readout Anchor Realizability**: if `σ 0 ≠ 0` and `f` stays within `ε` of a constant
`y₀` on `xs`, a 1-neuron biasless network achieves `LossAtom.mae` empirical error `≤ ε`. -/
theorem exists_subspace_approximation_of_nonzero_origin {d n : ℕ} (hn : 0 < n)
    (xs : Fin n → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ → ℝ) (hσ₀ : σ 0 ≠ 0) {y₀ ε : ℝ}
    (hy₀ : ∀ i : Fin n, |y₀ - f (xs i)| ≤ ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin d) ℝ) (outW : Fin m → ℝ),
      empMaeError xs (fun x => biaslessForward σ W₁ outW (fun a => x a)) f ≤ ε := by
  refine ⟨1, 0, fun _ => y₀ / σ 0, ?_⟩
  apply empMaeError_le_of_pointwise hn
  intro i
  have hfwd : biaslessForward σ (0 : Matrix (Fin 1) (Fin d) ℝ) (fun _ => y₀ / σ 0)
      (fun a => xs i a) = y₀ := by
    unfold biaslessForward
    simp [div_mul_cancel₀ y₀ hσ₀]
  rw [hfwd]
  exact hy₀ i

/-! ## Section 5: Canonical `Problems.TheoremFamily` Exports & Dominance Edges -/

section TheoremFamilies

variable {d k n : ℕ} {Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]

/-- Canonical `TheoremFamily`: biasless zero-input `LossAtom.mae` obstruction for `Zoo.deepMlp .relu`. -/
def biaslessZeroInputObstructionFamily (m : ℕ) (hn : 0 < n)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    TheoremFamily (Setup (EuclideanSpace ℝ (Fin d)) ℝ ℝ Θ U T D) where
  region := {s | s.loss = LossAtom.mae.evalEReal ∧
      Deterministic s.world.task f ∧
      (∀ i, xs i = 0) ∧
      ∃ decode : Θ → Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ),
        ∀ θ x, s.model θ x =
          Tensor.getScalar ((Zoo.deepMlp .relu d [m] 1).apply
            (biaslessDeepMlpPack (decode θ).1 (decode θ).2) (Torch.vector fun a => x a)) 0}
  conclusion := fun s => ∀ θ : Θ,
    realEmpRisk s (fun i => (xs i, f (xs i))) θ = |f 0|
  family := .approximation
  signature := {
    observable := .approximation
    operator := .valueBound
    quantifier := .deterministic
    modality := .exact
  }
  proved := fun s hs θ => by
    obtain ⟨hloss, _, hxs0, decode, hmod⟩ := hs
    rw [realEmpRisk_mae_eq_empMaeError s hloss xs f θ]
    have hfun : s.model θ = fun x =>
        Tensor.getScalar ((Zoo.deepMlp .relu d [m] 1).apply
          (biaslessDeepMlpPack (decode θ).1 (decode θ).2) (Torch.vector fun a => x a)) 0 :=
      funext (hmod θ)
    rw [hfun]
    have hobs := deepMlp_relu_biasless_zero_sample_obstruction hn
      (fun i a => xs i a) (fun i => by funext a; rw [hxs0 i]; rfl)
      (fun v => f (WithLp.toLp 2 v)) (decode θ).1 (decode θ).2
    have heq0 : (WithLp.toLp 2 (fun _ : Fin d => (0 : ℝ)) : EuclideanSpace ℝ (Fin d)) = 0 := by
      ext a; rfl
    rw [heq0] at hobs
    simpa [empMaeError] using hobs

/-- Canonical `TheoremFamily`: `MultiIndex k` approximation transfer onto `Objects.Setup` with
`LossAtom.mae` and `Zoo.deepMlp .relu d [m] 1`. -/
def multiIndexTransferFamily (m : ℕ) (hn : 0 < n)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) :
    TheoremFamily (Setup (EuclideanSpace ℝ (Fin d)) ℝ ℝ
      (TensorPack ℝ (Zoo.deepMlpParams d [m] 1)) U T D) where
  region := {s | s.loss = LossAtom.mae.evalEReal ∧
      Deterministic s.world.task f ∧
      (∀ p x, s.model p x =
        Tensor.getScalar ((Zoo.deepMlp .relu d [m] 1).apply p (Torch.vector fun a => x a)) 0) ∧
      ∃ (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k))
        (g : EuclideanSpace ℝ (Fin k) → ℝ),
        f = g ∘ W ∧
        ∃ (W₁_sig : Matrix (Fin m) (Fin k) ℝ) (w₂ : Fin m → ℝ),
          ∀ i : Fin n,
            |Tensor.getScalar ((Zoo.deepMlp .relu k [m] 1).apply (biaslessDeepMlpPack W₁_sig w₂)
              (Torch.vector fun l => W (xs i) l)) 0 - g (W (xs i))| ≤ ε}
  conclusion := fun s =>
    ∃ p : TensorPack ℝ (Zoo.deepMlpParams d [m] 1),
      realEmpRisk s (fun i => (xs i, f (xs i))) p ≤ ε
  family := .approximation
  signature := {
    observable := .approximation
    operator := .valueBound
    quantifier := .existential
    modality := .upper
  }
  proved := fun s hs => by
    obtain ⟨hloss, _, hmod, W, g, rfl, W₁_sig, w₂, hpt⟩ := hs
    refine ⟨biaslessDeepMlpPack (multiIndexLiftWeights W W₁_sig) w₂, ?_⟩
    rw [realEmpRisk_mae_eq_empMaeError s hloss xs (g ∘ W)]
    apply empMaeError_le_of_pointwise hn
    intro i
    rw [hmod, deepMlp_relu_biasless_multiIndex_lift]
    exact hpt i

/-- Specialized coordinate-aligned `TheoremFamily` (first `k ≤ d` coordinates). -/
def coordinateLiftTransferFamily (hk : k ≤ d) (m : ℕ) (hn : 0 < n)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin k) → ℝ) (ε : ℝ) :
    TheoremFamily (Setup (EuclideanSpace ℝ (Fin d)) ℝ ℝ
      (TensorPack ℝ (Zoo.deepMlpParams d [m] 1)) U T D) where
  region := {s | s.loss = LossAtom.mae.evalEReal ∧
      Deterministic s.world.task (g ∘ coordinateLiftCLM hk) ∧
      (∀ p x, s.model p x =
        Tensor.getScalar ((Zoo.deepMlp .relu d [m] 1).apply p (Torch.vector fun a => x a)) 0) ∧
      ∃ (W₁_sig : Matrix (Fin m) (Fin k) ℝ) (w₂ : Fin m → ℝ),
        ∀ i : Fin n,
          |Tensor.getScalar ((Zoo.deepMlp .relu k [m] 1).apply (biaslessDeepMlpPack W₁_sig w₂)
            (Torch.vector fun l => coordinateLiftCLM hk (xs i) l)) 0 -
            g (coordinateLiftCLM hk (xs i))| ≤ ε}
  conclusion := fun s =>
    ∃ p : TensorPack ℝ (Zoo.deepMlpParams d [m] 1),
      realEmpRisk s (fun i => (xs i, g (coordinateLiftCLM hk (xs i)))) p ≤ ε
  family := .approximation
  signature := {
    observable := .approximation
    operator := .valueBound
    quantifier := .existential
    modality := .upper
  }
  proved := fun s hs =>
    (multiIndexTransferFamily (U := U) (T := T) (D := D) m hn xs (g ∘ coordinateLiftCLM hk) ε).proved
      s ⟨hs.1, hs.2.1, hs.2.2.1, coordinateLiftCLM hk, g, rfl, hs.2.2.2⟩

/-- **Kernel-checked dominance edge**: general `MultiIndex` approximation transfer dominates
coordinate-aligned subspace lifting. -/
theorem multiIndexTransfer_dominates_coordinateLift (hk : k ≤ d) (m : ℕ) (hn : 0 < n)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin k) → ℝ) (ε : ℝ) :
    Dominates
      (multiIndexTransferFamily (d := d) (k := k) (n := n) (U := U) (T := T) (D := D) m hn xs
        (g ∘ coordinateLiftCLM hk) ε).toClaimSpec
      (coordinateLiftTransferFamily (d := d) (k := k) (n := n) (U := U) (T := T) (D := D)
        hk m hn xs g ε).toClaimSpec :=
  ⟨fun _ hs => ⟨hs.1, hs.2.1, hs.2.2.1, coordinateLiftCLM hk, g, rfl, hs.2.2.2⟩,
   fun _ _ h => h⟩

end TheoremFamilies

end OpenTheory.Theorems.Approximation
