import Foundations.Geometry.BallCover
import Foundations.Optimization.FiniteRidge
import Theorems.Generalization.Covering
import Theorems.Generalization.RidgeRisk
import Objects.Setup
import Objects.Derived
import Objects.Objective.Combinators
import Objects.Optimizer.Spec
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic

/-! # Out-of-Sample Excess-Risk Bounds for Gradient-Descent-Trained Ridge Regression

Layer 5 (`Theorems.Generalization.TrainedRidge`) grounds finite-step zero-initialized ridge
gradient descent directly onto the Stage 2/3 spine:
- **`Objects.Objective.ObjectiveExpr.addReg` & `DecoupledObjective`**: separates the L2-regularized
  empirical training objective (`LossAtom.mse` + `RegAtom.l2`) from the bounded normalized squared
  evaluation loss on `Objects.BatchSetup`;
- **`Objects.Optimizer.OptimizerSpec.fullBatchGD`**: proves exact step-by-step agreement between
  `OptimizerSpec.fullBatchGD` on `TensorPack ℝ [[d]]` and `TrainedRidge.iterate`;
- **`Foundations.Geometry.BallCover` & `Theorems.Generalization.Covering`**: applies the explicit
  Euclidean ball grid cover and IID uniform deviation tail directly on `Objects.BatchSetup`;
- **`Problems.TheoremFamily` & `Problems.Dominates`**: exports first-class excess-risk families
  and kernel-checked dominance from uniform comparator bounds to fixed-comparator excess risk.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Spec TorchLean StatLean.StatisticalLearning Classical
open OpenTheory.Foundations.Geometry
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Objective
open OpenTheory.Objects.Optimizer OpenTheory.Objects.Derived
open OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.Covering
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace OpenTheory.Theorems.Generalization.TrainedRidge

/-! ## 1. Parameter Ball, Bounded Observation Support, and Normalized Squared Loss -/

/-- Closed Euclidean parameter ball of radius `rad` in `Parameters d`. -/
def paramBall (d : ℕ) (rad : ℝ) : Set (Parameters d) := {θ | ‖θ‖ ≤ rad}

/-- Bounded observation set `{(x, y) | ‖x‖ ≤ B ∧ |y| ≤ T}`. -/
def boundedSet (d : ℕ) (B T : ℝ) : Set (Parameters d × ℝ) :=
  {z | ‖z.1‖ ≤ B ∧ |z.2| ≤ T}

/-- Uniform squared-error normalization scale `(2 R B + T)^2` on the training ball of radius `2 R`. -/
def scale (R B T : ℝ) : ℝ := (2 * R * B + T) ^ 2

/-- Normalized squared loss in `[0, 1]`, vanishing outside `boundedSet d B T`. -/
def normalizedLoss {d : ℕ} (R B T : ℝ) (θ : Parameters d) (z : Parameters d × ℝ) : ℝ :=
  if z ∈ boundedSet d B T ∧ 0 < scale R B T then
    (⟪θ, z.1⟫ - z.2) ^ 2 / scale R B T
  else
    0

/-- Parameter-space Lipschitz constant of `normalizedLoss R B T` on `paramBall d (2 * R)`. -/
def lossLipschitz (R B T : ℝ) : ℝ :=
  if 0 < B ∧ 0 < 2 * R * B + T then 2 * B / (2 * R * B + T) else 0

/-- Parameter net radius ensuring `normalizedLoss` varies by at most `ρ`. -/
def netRadius (R B T ρ : ℝ) : ℝ :=
  if 0 < lossLipschitz R B T then ρ / lossLipschitz R B T else 1

/-- Explicit covering-axis grid resolution matching `Foundations.Geometry.BallCover`. -/
def coverAxis (rad δ : ℝ) (d : ℕ) : ℕ :=
  max 1 ⌈2 * rad * Real.sqrt (d : ℝ) / δ⌉₊

/-- Total excess-risk budget combining covering deviation, optimization error, and ridge bias. -/
def excessBudget (B lam R ε ρ : ℝ) (k : ℕ) (Rscale : ℝ) : ℝ :=
  2 * (ε + 2 * ρ) +
    if 0 < Rscale then
      ((B ^ 2 + lam) * Dataset.uniformFactor B lam ^ k * R ^ 2 + lam * R ^ 2) / Rscale
    else
      0

/-- `k`-step zero-initialized gradient descent iterate on the empirical ridge objective. -/
def iterate {d n : ℕ} (B lam : ℝ) (D : Dataset (Parameters d) ℝ n) (k : ℕ) : Parameters d :=
  (Optim.GD.step (Dataset.uniformStep B lam) (gradient (D.ridgeLoss lam)))^[k] 0

/-! ## 2. Grounding onto `Objects.Objective` (`ObjectiveExpr.addReg` / `DecoupledObjective`)
and `Objects.Optimizer.OptimizerSpec.fullBatchGD` -/

/-- Pack `Parameters d` into a single-tensor `TensorPack ℝ [[d]]`. -/
def paramsToPack {d : ℕ} (θ : Parameters d) : TensorPack ℝ [[d]] :=
  TensorPack.cons (TorchLean.Tensor.Internal.Rep.ofFn (fun c : Fin d × PUnit => θ c.1)) TensorPack.nil

/-- Unpack a single-tensor `TensorPack ℝ [[d]]` into `Parameters d`. -/
def packToParams {d : ℕ} (p : TensorPack ℝ [[d]]) : Parameters d :=
  match p with
  | .cons t .nil => WithLp.toLp 2 (fun i : Fin d => t (i, ()))

@[simp]
theorem packToParams_paramsToPack {d : ℕ} (θ : Parameters d) :
    packToParams (paramsToPack θ) = θ := by
  ext i
  simp [packToParams, paramsToPack, TorchLean.Tensor.Internal.Rep.get_ofFn]

@[simp]
theorem paramsToPack_packToParams {d : ℕ} (p : TensorPack ℝ [[d]]) :
    paramsToPack (packToParams p) = p := by
  cases p with
  | cons t rest =>
    cases rest
    change TensorPack.cons
        (TorchLean.Tensor.Internal.Rep.ofFn fun c : Fin d × PUnit => t (c.1, ())) TensorPack.nil =
      TensorPack.cons t TensorPack.nil
    congr 1
    apply TorchLean.Tensor.Internal.Rep.ext
    intro c
    rcases c with ⟨i, ⟨⟩⟩
    simp [TorchLean.Tensor.Internal.Rep.get_ofFn]

private theorem packToParams_sub {d : ℕ} (p q : TensorPack ℝ [[d]]) :
    packToParams (p - q) = packToParams p - packToParams q := by
  cases p with
  | cons tp rp =>
    cases rp
    cases q with
    | cons tq rq =>
      cases rq
      ext i
      exact TorchLean.Tensor.Internal.Rep.hSub_apply tp tq (i, PUnit.unit)

private theorem packToParams_smul {d : ℕ} (c : ℝ) (p : TensorPack ℝ [[d]]) :
    packToParams (c • p) = c • packToParams p := by
  cases p with
  | cons tp rp =>
    cases rp
    ext i
    exact TorchLean.Tensor.Internal.Rep.smul_apply c tp (i, PUnit.unit)

private theorem packToParams_zero {d : ℕ} :
    packToParams (0 : TensorPack ℝ [[d]]) = 0 := by
  ext i
  change ((0 : Tensor ℝ [d]) (i, ())) = 0
  rw [← TorchLean.Tensor.toEuclidean_apply, map_zero]
  rfl

/-- Constant-LR `UpdateConfig .gd [[d]]` realizing the input-uniform ridge step size. -/
def ridgeGDCfg (d : ℕ) (B lam : ℝ) : UpdateConfig .gd [[d]] where
  lr := Dataset.uniformStep B lam
  lrPack := none
  trainableMask := PackMask.allTrue [[d]]

/-- Gradient oracle on `TensorPack ℝ [[d]]` matching `gradient (D.ridgeLoss lam)`. -/
def ridgeGradPack {d n : ℕ} (lam : ℝ) (D : Dataset (Parameters d) ℝ n)
    (p : TensorPack ℝ [[d]]) : TensorPack ℝ [[d]] :=
  paramsToPack (gradient (D.ridgeLoss lam) (packToParams p))

/-- Deterministic `k`-step parameter iterate produced by `OptimizerSpec.fullBatchGD`. -/
def fullBatchGDRidgeIter {d n : ℕ} (steps : ℕ) (B lam : ℝ)
    (D : Dataset (Parameters d) ℝ n) (k : ℕ) : TensorPack ℝ [[d]] :=
  (DiscreteAlgorithm.detIterate
    (fun t d' u => applyOneStep (OptimizerSpec.fullBatchGD steps .deterministic)
      (ridgeGDCfg d B lam) t u (ridgeGradPack lam d' u.2))
    D
    ((OptimizerSpec.fullBatchGD steps .deterministic).initState (ridgeGDCfg d B lam) 0) k).2

/-- **Exact optimizer grounding (`packToParams_fullBatchGDRidgeIter_eq_iterate`)**:
`OptimizerSpec.fullBatchGD` initialized at `0 : TensorPack ℝ [[d]]` with `ridgeGDCfg d B lam`
and `ridgeGradPack lam` matches `TrainedRidge.iterate B lam D k` identically at every step `k`. -/
theorem packToParams_fullBatchGDRidgeIter_eq_iterate {d n : ℕ} (steps : ℕ) (B lam : ℝ)
    (D : Dataset (Parameters d) ℝ n) (k : ℕ) :
    packToParams (fullBatchGDRidgeIter steps B lam D k) = iterate B lam D k := by
  unfold fullBatchGDRidgeIter
  induction k with
  | zero =>
    change packToParams (0 : TensorPack ℝ [[d]]) = 0
    exact packToParams_zero
  | succ m ih =>
    simp only [DiscreteAlgorithm.detIterate, iterate, Function.iterate_succ_apply']
    set u_m := DiscreteAlgorithm.detIterate
      (fun t d' u => applyOneStep (OptimizerSpec.fullBatchGD steps .deterministic)
        (ridgeGDCfg d B lam) t u (ridgeGradPack lam d' u.2))
      D
      ((OptimizerSpec.fullBatchGD steps .deterministic).initState (ridgeGDCfg d B lam) 0) m
    have hstep := evalDiscrete_gd_eq_hilbert_step .deterministic .fullBatch (.fixedSteps steps)
      (ridgeGDCfg d B lam) rfl rfl m u_m (ridgeGradPack lam D u_m.2)
    have hstep' :
        packToParams
          (applyOneStep (OptimizerSpec.fullBatchGD steps .deterministic)
            (ridgeGDCfg d B lam) m u_m (ridgeGradPack lam D u_m.2)).2 =
        packToParams (Optim.GD.step (ridgeGDCfg d B lam).lr (fun _ => ridgeGradPack lam D u_m.2) u_m.2) :=
      congrArg packToParams hstep
    rw [hstep']
    dsimp only [Optim.GD.step, ridgeGDCfg, ridgeGradPack]
    rw [packToParams_sub, packToParams_smul, packToParams_paramsToPack, ih]
    rfl

/-- Compositional `ObjectiveExpr` realizing `2 * D.ridgeLoss lam` via `LossAtom.mse` and
`RegAtom.l2` (`lam : ℝ≥0`). -/
def ridgeTrainObjectiveExpr {d n : ℕ} (D : Dataset (Parameters d) ℝ n) (lam : ℝ≥0) :
    ObjectiveExpr (Parameters d) :=
  ObjectiveExpr.addReg
    (ObjectiveExpr.empirical D (fun θ x => ⟪θ, x⟫) LossAtom.mse)
    (RegAtom.l2 (E := Parameters d))
    (2 * lam)

/-- Exact semantic grounding of `Dataset.ridgeLoss` onto `ObjectiveExpr.addReg`
(`(ridgeTrainObjectiveExpr D lam).eval θ = 2 * D.ridgeLoss lam θ` for `n ≥ 1`). -/
theorem ridgeTrainObjectiveExpr_eval_eq {d n : ℕ} (hn : 0 < n)
    (D : Dataset (Parameters d) ℝ n) (lam : ℝ≥0) (θ : Parameters d) :
    (ridgeTrainObjectiveExpr D lam).eval θ =
      ((ENNReal.ofReal (2 * D.ridgeLoss (lam : ℝ) θ) : ℝ≥0∞) : EReal) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmse_nn : LossAtom.mse.isNonneg = true := rfl
  have hbase :
      (ObjectiveExpr.empirical D (fun θ x => ⟪θ, x⟫) LossAtom.mse).eval θ =
        ((ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : Fin n, (⟪θ, (D i).1⟫ - (D i).2) ^ 2) : ℝ≥0∞) : EReal) := by
    simp only [ObjectiveExpr.eval, hn0, ↓reduceIte, hmse_nn]
    congr 1
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), ENNReal.ofReal_inv_of_pos hn_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    congr 1
  have hreg :
      (((2 * lam : ℝ≥0) : ℝ≥0∞) * (RegAtom.l2 (E := Parameters d)).eval θ) =
        ENNReal.ofReal ((lam : ℝ) * ‖θ‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    calc (((2 * lam : ℝ≥0) : ℝ≥0∞) * (RegAtom.l2 (E := Parameters d)).eval θ)
        = (2 : ℝ≥0∞) * ENNReal.ofReal (lam : ℝ) * ENNReal.ofReal ((1 / 2 : ℝ) * ‖θ‖ ^ 2) := by
          simp [RegAtom.eval, ENNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (lam : ℝ) * ENNReal.ofReal ((1 / 2 : ℝ) * ‖θ‖ ^ 2) := by
          congr 2
      _ = ENNReal.ofReal (2 * (lam : ℝ) * ((1 / 2 : ℝ) * ‖θ‖ ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((lam : ℝ) * ‖θ‖ ^ 2) := by congr 1; ring
  unfold ridgeTrainObjectiveExpr
  rw [ObjectiveExpr.eval, hbase, hreg, ← EReal.coe_ennreal_add,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  rw [Dataset.ridgeLoss_eq D (lam : ℝ) θ]
  field_simp [hn_pos.ne']

/-- `DecoupledObjective` pairing the L2-regularized empirical ridge training objective
`ridgeTrainObjectiveExpr D lam` with the unregularized squared-error evaluation atom
`LossAtom.mse`. -/
def ridgeDecoupledObjective {d n : ℕ} (D : Dataset (Parameters d) ℝ n) (lam : ℝ≥0) :
    ObjectiveExpr.DecoupledObjective ℝ ℝ (Parameters d) where
  trainObjective := ridgeTrainObjectiveExpr D lam
  evalLoss := LossAtom.mse
  evalLoss_nonneg := rfl

/-! ## 3. Measurability, `[0, 1]` Boundedness, and Parameter Lipschitzness -/

theorem measurableSet_boundedSet {d : ℕ} (B T : ℝ) :
    MeasurableSet (boundedSet d B T) := by
  have h1 : MeasurableSet {z : Parameters d × ℝ | ‖z.1‖ ≤ B} :=
    measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const
  have h2 : MeasurableSet {z : Parameters d × ℝ | |z.2| ≤ T} :=
    measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const
  simpa [boundedSet, Set.ofPred_and] using h1.inter h2

theorem measurable_normalizedLoss {d : ℕ} (R B T : ℝ) (θ : Parameters d) :
    Measurable (normalizedLoss R B T θ) := by
  by_cases hscale : 0 < scale R B T
  · have hcont : Continuous fun z : Parameters d × ℝ =>
        (⟪θ, z.1⟫ - z.2) ^ 2 / scale R B T := by
      have hinner : Continuous fun z : Parameters d × ℝ => ⟪θ, z.1⟫ :=
        Continuous.inner continuous_const continuous_fst
      exact ((hinner.sub continuous_snd).pow 2).div_const (scale R B T)
    have hfun : normalizedLoss R B T θ = fun z =>
        if z ∈ boundedSet d B T then (⟪θ, z.1⟫ - z.2) ^ 2 / scale R B T else 0 := by
      funext z
      by_cases hz : z ∈ boundedSet d B T
      · simp [normalizedLoss, hz, hscale]
      · simp [normalizedLoss, hz]
    rw [hfun]
    exact Measurable.ite (measurableSet_boundedSet B T) hcont.measurable measurable_const
  · have hzero : normalizedLoss R B T θ = fun _ => 0 := by
      funext z
      simp only [normalizedLoss]
      split_ifs with hz
      · exact absurd hz.2 hscale
      · rfl
    rw [hzero]
    exact measurable_const

theorem normalizedLoss_nonneg {d : ℕ} (R B T : ℝ) (θ : Parameters d) (z : Parameters d × ℝ) :
    0 ≤ normalizedLoss R B T θ z := by
  unfold normalizedLoss
  split_ifs with hz
  · exact div_nonneg (sq_nonneg _) hz.2.le
  · exact le_rfl

/-- On `boundedSet d B T`, a parameter in `paramBall d (2 * R)` has prediction error at most
`2 R B + T`. -/
theorem prediction_abs_le {d : ℕ} {R B T : ℝ} {θ : Parameters d} {z : Parameters d × ℝ}
    (hR : 0 ≤ R) (hθ : ‖θ‖ ≤ 2 * R) (hx : ‖z.1‖ ≤ B) (hy : |z.2| ≤ T) :
    |⟪θ, z.1⟫ - z.2| ≤ 2 * R * B + T := by
  have hinner : |⟪θ, z.1⟫| ≤ 2 * R * B := by
    calc
      |⟪θ, z.1⟫| ≤ ‖θ‖ * ‖z.1‖ := abs_real_inner_le_norm θ z.1
      _ ≤ 2 * R * B := mul_le_mul hθ hx (norm_nonneg _) (mul_nonneg (by norm_num) hR)
  rcases abs_le.mp hinner with ⟨hlo, hhi⟩
  rcases abs_le.mp hy with ⟨ylo, yhi⟩
  rw [abs_le]
  constructor <;> linarith

theorem normalizedLoss_le_one {d : ℕ} (R B T : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 0 ≤ T)
    {θ : Parameters d} (hθ : ‖θ‖ ≤ 2 * R) (z : Parameters d × ℝ) :
    normalizedLoss R B T θ z ≤ 1 := by
  unfold normalizedLoss
  split_ifs with hz
  · rcases hz with ⟨⟨hx, hy⟩, hscale⟩
    have herr := prediction_abs_le hR hθ hx hy
    have hnn : 0 ≤ 2 * R * B + T :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR) hB) hT
    have hsq : (⟪θ, z.1⟫ - z.2) ^ 2 ≤ scale R B T := by
      have hcmp : |⟪θ, z.1⟫ - z.2| ≤ |2 * R * B + T| := by rwa [abs_of_nonneg hnn]
      simpa [scale] using (sq_le_sq).mpr hcmp
    exact (div_le_one hscale).mpr hsq
  · exact zero_le_one

theorem normalizedLoss_mem_Icc {d : ℕ} (R B T : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 0 ≤ T)
    {θ : Parameters d} (hθ : ‖θ‖ ≤ 2 * R) (z : Parameters d × ℝ) :
    normalizedLoss R B T θ z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨normalizedLoss_nonneg R B T θ z, normalizedLoss_le_one R B T hR hB hT hθ z⟩

theorem normalizedLoss_lipschitz {d : ℕ} (R B T ρ : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ) {θ φ : Parameters d}
    (hθ : ‖θ‖ ≤ 2 * R) (hφ : ‖φ‖ ≤ 2 * R) (hdist : ‖θ - φ‖ ≤ netRadius R B T ρ)
    (z : Parameters d × ℝ) :
    |normalizedLoss R B T θ z - normalizedLoss R B T φ z| ≤ ρ := by
  by_cases hscale : 0 < scale R B T
  · by_cases hz : z ∈ boundedSet d B T
    · have hloss : normalizedLoss R B T θ z =
          (⟪θ, z.1⟫ - z.2) ^ 2 / scale R B T := by simp [normalizedLoss, hz, hscale]
      have hloss' : normalizedLoss R B T φ z =
          (⟪φ, z.1⟫ - z.2) ^ 2 / scale R B T := by simp [normalizedLoss, hz, hscale]
      rw [hloss, hloss']
      rcases hz with ⟨hx, hy⟩
      by_cases hBpos : 0 < B
      · have hSnn : 0 ≤ 2 * R * B + T :=
          add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR) hB) hT
        have hSpos : 0 < 2 * R * B + T := by
          have hne : 2 * R * B + T ≠ 0 := by
            intro hzero
            have : scale R B T = 0 := by simp [scale, hzero]
            linarith
          exact lt_of_le_of_ne hSnn (Ne.symm hne)
        have habs (ψ : Parameters d) (hψ : ‖ψ‖ ≤ 2 * R) :
            |⟪ψ, z.1⟫ - z.2| ≤ 2 * R * B + T :=
          prediction_abs_le hR hψ hx hy
        set a := ⟪θ, z.1⟫ - z.2
        set b := ⟪φ, z.1⟫ - z.2
        have hdiff : |a - b| ≤ ‖θ - φ‖ * B := by
          have heq : a - b = ⟪θ - φ, z.1⟫ := by
            simp only [a, b]
            rw [show ⟪θ, z.1⟫ - z.2 - (⟪φ, z.1⟫ - z.2) = ⟪θ, z.1⟫ - ⟪φ, z.1⟫ by ring]
            rw [inner_sub_left]
          rw [heq]
          exact (abs_real_inner_le_norm (θ - φ) z.1).trans
            (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
        have hadd : |a + b| ≤ |a| + |b| := abs_add_le a b
        have hsq : |a ^ 2 - b ^ 2| ≤ ‖θ - φ‖ * B * (2 * (2 * R * B + T)) := by
          have hid : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
          rw [hid, abs_mul]
          have hsum : |a| + |b| ≤ 2 * (2 * R * B + T) := by
            linarith [habs θ hθ, habs φ hφ]
          exact mul_le_mul hdiff (hadd.trans hsum) (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) hB)
        have hdiv : |a ^ 2 / scale R B T - b ^ 2 / scale R B T| =
            |a ^ 2 - b ^ 2| / scale R B T := by
          rw [← sub_div, abs_div, abs_of_pos hscale]
        have hLform : lossLipschitz R B T = 2 * B / (2 * R * B + T) := by
          unfold lossLipschitz
          rw [ite_eq_left ⟨hBpos, hSpos⟩]
        have hLpos : 0 < lossLipschitz R B T := by
          rw [hLform]
          exact div_pos (mul_pos (by norm_num) hBpos) hSpos
        have hrad : netRadius R B T ρ = ρ / lossLipschitz R B T := by
          unfold netRadius
          rw [ite_eq_left hLpos]
        rw [hdiv]
        calc
          |a ^ 2 - b ^ 2| / scale R B T
              ≤ (‖θ - φ‖ * B * (2 * (2 * R * B + T))) / scale R B T :=
            div_le_div_of_nonneg_right hsq hscale.le
          _ = lossLipschitz R B T * ‖θ - φ‖ := by
            rw [hLform, scale]
            field_simp [hSpos.ne']
          _ ≤ lossLipschitz R B T * netRadius R B T ρ :=
            mul_le_mul_of_nonneg_left hdist hLpos.le
          _ = ρ := by rw [hrad]; field_simp [hLpos.ne']
      · have hB0 : B = 0 := le_antisymm (le_of_not_gt hBpos) hB
        have hz0 : z.1 = 0 := by
          apply norm_eq_zero.mp
          exact le_antisymm (by simpa [hB0] using hx) (norm_nonneg _)
        have hsame : ⟪θ, z.1⟫ = ⟪φ, z.1⟫ := by simp [hz0]
        rw [hsame, sub_self, abs_zero]
        exact hρ
    · have h0 : normalizedLoss R B T θ z = 0 := by simp [normalizedLoss, hz]
      have h0' : normalizedLoss R B T φ z = 0 := by simp [normalizedLoss, hz]
      simp [h0, h0', hρ]
  · have h0 : normalizedLoss R B T θ z = 0 := by
      simp only [normalizedLoss]
      split_ifs with hz
      · exact absurd hz.2 hscale
      · rfl
    have h0' : normalizedLoss R B T φ z = 0 := by
      simp only [normalizedLoss]
      split_ifs with hz
      · exact absurd hz.2 hscale
      · rfl
    simp [h0, h0', hρ]

theorem sample_unbounded_measure_zero {d n : ℕ} (μ : Measure (Parameters d × ℝ))
    [IsProbabilityMeasure μ] (B T : ℝ) (hsupp : μ (boundedSet d B T)ᶜ = 0) :
    sampleLaw μ n {s | ∃ i, s i ∉ boundedSet d B T} = 0 := by
  have hslice : ∀ i, sampleLaw μ n
      ((fun s : Fin n → Parameters d × ℝ => s i) ⁻¹' (boundedSet d B T)ᶜ) = 0 := by
    intro i
    exact (MeasurePreserving.measure_preimage
      (measurePreserving_eval_sampleLaw (D := μ) (n := n) i)
      ((measurableSet_boundedSet B T).compl.nullMeasurableSet)).trans hsupp
  have hsub : {s | ∃ i, s i ∉ boundedSet d B T} ⊆
      ⋃ i, (fun s : Fin n → Parameters d × ℝ => s i) ⁻¹' (boundedSet d B T)ᶜ := by
    rintro s ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simpa [Set.mem_preimage, Set.mem_compl_iff] using hi
  refine le_antisymm (le_trans (measure_mono hsub) ?_) bot_le
  refine le_trans (measure_iUnion_le _) ?_
  simp only [hslice, tsum_zero, le_rfl]

theorem empirical_normalized_eq {d n : ℕ} (R B T : ℝ) (hscale : 0 < scale R B T)
    (D : Dataset (Parameters d) ℝ n) (hD : ∀ i, D i ∈ boundedSet d B T) (θ : Parameters d) :
    empRisk (normalizedLoss R B T) D θ =
      (∑ i, (⟪θ, (D i).1⟫ - (D i).2) ^ 2) / (n * scale R B T) := by
  have hpt : ∀ i, normalizedLoss R B T θ (D i) =
      (⟪θ, (D i).1⟫ - (D i).2) ^ 2 / scale R B T := by
    intro i
    simp [normalizedLoss, hD i, hscale]
  simp only [empRisk, hpt, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← mul_assoc, mul_comm ((n : ℝ)⁻¹), mul_assoc, ← mul_inv,
    ← div_eq_mul_inv]

/-! ## 4. Main Out-of-Sample Excess-Risk Tail Bound Grounded on `Objects.BatchSetup` -/

/-- Canonical `BatchSetup` adapter attaching the normalized `[0, 1]`-clipped squared evaluation loss
`min 1 (normalizedLoss ...)` to any `BatchSetup` on `Parameters d × ℝ` so `Objective.Bounded01`
and `Covering.uniform_deviation_tail` apply seamlessly. -/
private def normalizedEvalBatchSetup {d n : ℕ} {O U : Type*} [MeasurableSpace U]
    (s : BatchSetup (Parameters d) ℝ O (Parameters d) U n) (R B T : ℝ) :
    BatchSetup (Parameters d) ℝ (Parameters d × ℝ) (Parameters d) U n where
  world := s.world
  sampling := s.sampling
  model := fun θ x => (x, ⟪θ, x⟫)
  algorithm := s.algorithm
  loss := fun ox y =>
    ((if (ox.1, y) ∈ boundedSet d B T ∧ 0 < scale R B T then
        min (1 : ℝ) ((ox.2 - y) ^ 2 / scale R B T)
      else 0 : ℝ) : EReal)

private theorem normalizedEvalBatchSetup_bounded01 {d n : ℕ} {O U : Type*} [MeasurableSpace U]
    (s : BatchSetup (Parameters d) ℝ O (Parameters d) U n) (R B T : ℝ) :
    Objective.Bounded01 (normalizedEvalBatchSetup s R B T).loss := by
  intro ox y
  dsimp only [normalizedEvalBatchSetup]
  split_ifs with h
  · constructor
    · exact_mod_cast le_min zero_le_one (div_nonneg (sq_nonneg _) h.2.le)
    · exact_mod_cast min_le_left (1 : ℝ) _
  · constructor <;> norm_num

private theorem normalizedEvalBatchSetup_pointLossReal_eq {d n : ℕ} {O U : Type*}
    [MeasurableSpace U] (s : BatchSetup (Parameters d) ℝ O (Parameters d) U n)
    {R B T : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 0 ≤ T)
    {θ : Parameters d} (hθ : ‖θ‖ ≤ 2 * R) (z : Parameters d × ℝ) :
    pointLossReal (normalizedEvalBatchSetup s R B T) θ z = normalizedLoss R B T θ z := by
  have hle : normalizedLoss R B T θ z ≤ 1 := normalizedLoss_le_one R B T hR hB hT hθ z
  simp only [pointLossReal, pointLoss, normalizedEvalBatchSetup, EReal.toReal_coe]
  unfold normalizedLoss at hle ⊢
  split_ifs with h
  · simp only [h] at hle
    exact min_eq_right hle
  · rfl

/-- **Main Theorem (`trained_ridge_tail`) grounded on `Objects.BatchSetup`**:
For any `BatchSetup` on `(Parameters d, ℝ)` with probability data law supported on `boundedSet d B T`
and IID batch sampling (`Sampling.IID (dataLaw s) s.sampling`), zero-initialized exact gradient
descent run for `k` steps with step size `Dataset.uniformStep B lam` (identically matching
`OptimizerSpec.fullBatchGD` via `packToParams_fullBatchGDRidgeIter_eq_iterate`) has normalized
excess population risk at most `excessBudget B lam R ε ρ k (scale R B T)` against every comparator
`φ` with `‖φ‖ ≤ R`, outside an explicit Hoeffding covering tail. -/
theorem trained_ridge_tail {d n : ℕ} {O U : Type*} [MeasurableSpace U]
    (s : BatchSetup (Parameters d) ℝ O (Parameters d) U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (B T lam R ε ρ : ℝ) (k : ℕ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hlam : 0 < lam) (hR : 0 ≤ R)
    (hTR : T ^ 2 ≤ lam * R ^ 2) (hn : 1 ≤ n) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsupp : (dataLaw s) (boundedSet d B T)ᶜ = 0) :
    s.sampling {dat | ∃ φ : Parameters d, ‖φ‖ ≤ R ∧
        StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T) φ +
          excessBudget B lam R ε ρ k (scale R B T) <
          StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T)
            (iterate B lam dat k)} ≤
      ENNReal.ofReal (2 * ((coverAxis (2 * R) (netRadius R B T ρ) d + 1) ^ d) *
        Real.exp (-2 * n * ε ^ 2)) := by
  have hn0 : 0 < n := by omega
  by_cases hscale : 0 < scale R B T
  · have hδ : 0 < netRadius R B T ρ := by
      unfold netRadius
      split_ifs with hL
      · exact div_pos hρ hL
      · norm_num
    obtain ⟨models, hmodels, hcard, hnet⟩ :=
      euclideanBall_net (d := d) (rad := 2 * R) (δ := netRadius R B T ρ)
        (mul_nonneg (by norm_num) hR) hδ
    let sEval := normalizedEvalBatchSetup s R B T
    have : IsProbabilityMeasure (dataLaw sEval) := ‹IsProbabilityMeasure (dataLaw s)›
    have hpt_eq : ∀ θ ∈ paramBall d (2 * R),
        pointLossReal sEval θ = normalizedLoss R B T θ := by
      intro θ hθ
      funext z
      exact normalizedEvalBatchSetup_pointLossReal_eq s hR hB hT hθ z
    have hcover : ∀ θ ∈ paramBall d (2 * R), ∃ g ∈ models,
        ∀ z, |pointLossReal sEval θ z - pointLossReal sEval g z| ≤ ρ := by
      intro θ hθ
      obtain ⟨g, hg, hdist⟩ := hnet θ hθ
      refine ⟨g, hg, fun z => ?_⟩
      rw [hpt_eq θ hθ, hpt_eq g (hmodels g hg)]
      exact normalizedLoss_lipschitz R B T ρ hR hB hT hρ.le hθ (hmodels g hg) hdist z
    have htail := uniform_deviation_tail sEval hIID (normalizedEvalBatchSetup_bounded01 s R B T)
      (paramBall d (2 * R)) models hmodels
      (fun θ hθ => by rw [hpt_eq θ hθ]; exact measurable_normalizedLoss R B T θ)
      ρ ε hcover hn hε
    have hunb : s.sampling {dat | ∃ i, dat i ∉ boundedSet d B T} = 0 := by
      rw [hIID]
      exact sample_unbounded_measure_zero (dataLaw s) B T hsupp
    let deviation := {dat : Fin n → Parameters d × ℝ | ∃ θ ∈ paramBall d (2 * R),
      ε + 2 * ρ < |realEmpRisk sEval dat θ - realRisk sEval θ|}
    let unbounded := {dat : Fin n → Parameters d × ℝ | ∃ i, dat i ∉ boundedSet d B T}
    let excess := {dat : Fin n → Parameters d × ℝ | ∃ φ : Parameters d, ‖φ‖ ≤ R ∧
      StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T) φ +
        excessBudget B lam R ε ρ k (scale R B T) <
        StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T)
          (iterate B lam dat k)}
    have hsub : excess ⊆ unbounded ∪ deviation := by
      intro dat hs
      by_contra hnone
      have hbounded : ∀ i, dat i ∈ boundedSet d B T := by
        have : dat ∉ unbounded := fun hu => hnone (Or.inl hu)
        simpa [unbounded, not_exists, not_not] using this
      have hdev : ∀ θ ∈ paramBall d (2 * R),
          |empRisk (normalizedLoss R B T) dat θ -
            StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T) θ| ≤
            ε + 2 * ρ := by
        intro θ hθ
        have hnotdev : dat ∉ deviation := fun hd => hnone (Or.inr hd)
        have hle : |realEmpRisk sEval dat θ - realRisk sEval θ| ≤ ε + 2 * ρ := by
          exact le_of_not_gt fun hlt => hnotdev ⟨θ, hθ, hlt⟩
        have hemp_eq : realEmpRisk sEval dat θ = empRisk (normalizedLoss R B T) dat θ := by
          unfold realEmpRisk empRisk
          simp_rw [congrFun (hpt_eq θ hθ)]
        have hrisk_eq : realRisk sEval θ =
            StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T) θ := by
          unfold realRisk StatLean.StatisticalLearning.risk
          simp_rw [congrFun (hpt_eq θ hθ)]
          rfl
        rwa [hemp_eq, hrisk_eq] at hle
      rcases hs with ⟨φ, hφ, hbad⟩
      have hφball : φ ∈ paramBall d (2 * R) := by
        change ‖φ‖ ≤ 2 * R
        linarith
      have hBx : ∀ i, ‖(dat i).1‖ ≤ B := fun i => (hbounded i).1
      have hBy : ∀ i, |(dat i).2| ≤ T := fun i => (hbounded i).2
      have hη := Dataset.uniformStep_pos hB hlam
      have hstep := Dataset.uniformStep_admissible dat hn0 B lam hB hlam hBx
      rcases Dataset.ridge_training_radius dat hn0 T hT hBy lam R hlam hR hTR
          (Dataset.uniformStep B lam) hη hstep with ⟨θStar, hmin, hstar, hiter⟩
      have hgrad := Ridge.minimizer_grad_eq_zero (Dataset.observation dat) (Dataset.labels dat)
        (1 / n) lam (by positivity) hlam hmin
      have hg : gradient (Dataset.ridgeLoss dat lam) =
          Ridge.grad (Dataset.observation dat) (Dataset.labels dat) (1 / n) lam :=
        funext (Ridge.gradient_eq (Dataset.observation dat) (Dataset.labels dat) (1 / n) lam)
      have hμL : lam ≤ (Ridge.smoothness (Dataset.observation dat) (1 / n) lam : ℝ) := by
        simp only [Ridge.smoothness, NNReal.coe_add, coe_nnnorm, Real.norm_eq_abs]
        linarith [norm_nonneg (Ridge.hessian (Dataset.observation dat) (1 / n) lam), le_abs_self lam]
      have hdist := Optim.GD.dist_sq_iterate_le_of_step_size (Dataset.uniformStep B lam) lam
        (Ridge.grad (Dataset.observation dat) (Dataset.labels dat) (1 / n) lam)
        (Ridge.stronglyMonotone (Dataset.observation dat) (Dataset.labels dat) (1 / n) lam (by positivity))
        ((Ridge.grad_lipschitz (Dataset.observation dat) (Dataset.labels dat) (1 / n) lam).weaken
          (by simp [Ridge.smoothness]))
        (xStar := θStar) (x := 0) hgrad hlam.le hμL hη hstep k
      have hqnn := Optim.GD.q_nonneg_of_le (Dataset.uniformStep B lam) lam
        (Ridge.smoothness (Dataset.observation dat) (1 / n) lam) hlam.le hμL
      have hq := Dataset.data_q_le_uniformFactor dat hn0 B lam hB hlam hBx
      have hgap : Dataset.ridgeLoss dat lam (iterate B lam dat k) - Dataset.ridgeLoss dat lam θStar ≤
          ((B ^ 2 + lam) / 2) * Dataset.uniformFactor B lam ^ k * R ^ 2 := by
        have hdistR : ‖iterate B lam dat k - θStar‖ ^ 2 ≤
            Dataset.uniformFactor B lam ^ k * R ^ 2 := by
          have hstarSq : ‖θStar‖ ^ 2 ≤ R ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) hR).mpr (by simpa [abs_of_nonneg hR] using hstar)
          have hpow : (Optim.GD.q (Dataset.uniformStep B lam) lam
              (Ridge.smoothness (Dataset.observation dat) (1 / n) lam)) ^ k ≤
              Dataset.uniformFactor B lam ^ k := pow_le_pow_left₀ hqnn hq k
          calc
            _ ≤ (Optim.GD.q (Dataset.uniformStep B lam) lam
                (Ridge.smoothness (Dataset.observation dat) (1 / n) lam)) ^ k * ‖θStar‖ ^ 2 := by
              simpa [iterate, hg, zero_sub, norm_neg] using hdist.1
            _ ≤ (Optim.GD.q (Dataset.uniformStep B lam) lam
                (Ridge.smoothness (Dataset.observation dat) (1 / n) lam)) ^ k * R ^ 2 :=
              mul_le_mul_of_nonneg_left hstarSq (pow_nonneg hqnn _)
            _ ≤ _ := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        have hcoeff : (1 / n) / 2 * ‖(Dataset.observation dat)‖ ^ 2 + lam / 2 ≤ (B ^ 2 + lam) / 2 := by
          have hA := Dataset.observation_opNorm_le dat B hB hBx
          have hAsq : ‖(Dataset.observation dat)‖ ^ 2 ≤ (n : ℝ) * B ^ 2 := by
            have hnn : 0 ≤ Real.sqrt (n : ℝ) * B := mul_nonneg (Real.sqrt_nonneg _) hB
            have := (sq_le_sq₀ (norm_nonneg _) hnn).mpr hA
            simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using this
          have hleft : (1 / n) / 2 * ‖(Dataset.observation dat)‖ ^ 2 ≤ B ^ 2 / 2 := by
            calc
              _ ≤ (1 / n) / 2 * ((n : ℝ) * B ^ 2) :=
                mul_le_mul_of_nonneg_left hAsq (by positivity)
              _ = B ^ 2 / 2 := by field_simp
          linarith
        calc
          _ ≤ ((1 / n) / 2 * ‖(Dataset.observation dat)‖ ^ 2 + lam / 2) *
              ‖iterate B lam dat k - θStar‖ ^ 2 :=
            Ridge.objective_gap_le (Dataset.observation dat) (Dataset.labels dat)
              (1 / n) lam (by positivity) hgrad _
          _ ≤ ((B ^ 2 + lam) / 2) * ‖iterate B lam dat k - θStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
          _ ≤ ((B ^ 2 + lam) / 2) * (Dataset.uniformFactor B lam ^ k * R ^ 2) :=
            mul_le_mul_of_nonneg_left hdistR
              (div_nonneg (by nlinarith [sq_nonneg B, hlam.le]) (by norm_num))
          _ = _ := by ring
      have hemp : empRisk (normalizedLoss R B T) dat (iterate B lam dat k) -
          empRisk (normalizedLoss R B T) dat φ ≤
          ((B ^ 2 + lam) * Dataset.uniformFactor B lam ^ k * R ^ 2 + lam * R ^ 2) /
            scale R B T := by
        set θk := iterate B lam dat k
        rw [empirical_normalized_eq R B T hscale dat hbounded θk,
          empirical_normalized_eq R B T hscale dat hbounded φ]
        have hφnorm : ‖φ‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).mpr hφ
        have hJdiff : Dataset.ridgeLoss dat lam θk - Dataset.ridgeLoss dat lam φ ≤
            ((B ^ 2 + lam) / 2) * Dataset.uniformFactor B lam ^ k * R ^ 2 := by
          linarith [hmin φ, hgap]
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
        have hsq : (∑ i, (⟪θk, (dat i).1⟫ - (dat i).2) ^ 2) / (n : ℝ) -
            (∑ i, (⟪φ, (dat i).1⟫ - (dat i).2) ^ 2) / (n : ℝ) ≤
            (B ^ 2 + lam) * Dataset.uniformFactor B lam ^ k * R ^ 2 + lam * R ^ 2 := by
          have hk := Dataset.ridgeLoss_eq dat lam θk
          have hp := Dataset.ridgeLoss_eq dat lam φ
          have halg : (∑ i, (⟪θk, (dat i).1⟫ - (dat i).2) ^ 2) / (n : ℝ) -
              (∑ i, (⟪φ, (dat i).1⟫ - (dat i).2) ^ 2) / (n : ℝ) =
              2 * (Dataset.ridgeLoss dat lam θk - Dataset.ridgeLoss dat lam φ) -
                lam * ‖θk‖ ^ 2 + lam * ‖φ‖ ^ 2 := by
            rw [hk, hp]
            field_simp [hn']
            ring
          nlinarith [sq_nonneg ‖θk‖, hφnorm]
        have hdiv : (∑ i, (⟪θk, (dat i).1⟫ - (dat i).2) ^ 2) / ((n : ℝ) * scale R B T) -
            (∑ i, (⟪φ, (dat i).1⟫ - (dat i).2) ^ 2) / ((n : ℝ) * scale R B T) =
            ((∑ i, (⟪θk, (dat i).1⟫ - (dat i).2) ^ 2) / (n : ℝ) -
              (∑ i, (⟪φ, (dat i).1⟫ - (dat i).2) ^ 2) / (n : ℝ)) / scale R B T := by
          rw [← div_div, ← div_div, ← sub_div]
        rw [hdiv]
        exact div_le_div_of_nonneg_right hsq hscale.le
      have hpop : StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T)
            (iterate B lam dat k) ≤
          StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T) φ +
            excessBudget B lam R ε ρ k (scale R B T) := by
        have hiterBall : iterate B lam dat k ∈ paramBall d (2 * R) := by
          simpa [paramBall, iterate] using hiter k
        rcases abs_le.mp (hdev _ hiterBall) with ⟨hklo, hkhi⟩
        rcases abs_le.mp (hdev _ hφball) with ⟨hφlo, hφhi⟩
        have hbudget : excessBudget B lam R ε ρ k (scale R B T) =
            2 * (ε + 2 * ρ) +
              ((B ^ 2 + lam) * Dataset.uniformFactor B lam ^ k * R ^ 2 + lam * R ^ 2) /
                scale R B T := by
          simp [excessBudget, ite_eq_left hscale]
        rw [hbudget]
        linarith
      linarith
    calc
      s.sampling excess
          ≤ s.sampling (unbounded ∪ deviation) := measure_mono hsub
      _ ≤ s.sampling unbounded + s.sampling deviation := measure_union_le _ _
      _ = s.sampling deviation := by rw [hunb, zero_add]
      _ ≤ ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2)) := by
        simpa [deviation, sEval, normalizedEvalBatchSetup] using htail
      _ ≤ ENNReal.ofReal (2 * ((coverAxis (2 * R) (netRadius R B T ρ) d + 1) ^ d) *
          Real.exp (-2 * n * ε ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have hcard' : (models.card : ℝ) ≤ ((coverAxis (2 * R) (netRadius R B T ρ) d + 1) ^ d : ℕ) := by
          exact_mod_cast hcard
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard' (by norm_num : (0 : ℝ) ≤ 2))
          (Real.exp_nonneg _)
  · have hzero : ∀ (θ : Parameters d) (z : Parameters d × ℝ),
        normalizedLoss R B T θ z = 0 := by
      intro θ z
      simp only [normalizedLoss]
      split_ifs with hz
      · exact absurd hz.2 hscale
      · rfl
    have hempty : {dat : Fin n → Parameters d × ℝ | ∃ φ : Parameters d, ‖φ‖ ≤ R ∧
        StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T) φ +
          excessBudget B lam R ε ρ k (scale R B T) <
          StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T)
            (iterate B lam dat k)} = ∅ := by
      ext dat
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hbad
      rcases hbad with ⟨φ, _, hlt⟩
      have hpop : ∀ θ : Parameters d,
          StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T) θ = 0 := by
        intro θ
        simp only [StatLean.StatisticalLearning.risk]
        rw [show (fun z => normalizedLoss R B T θ z) = fun _ => 0 by
          funext z; exact hzero θ z, integral_zero]
      have hbudget : 0 ≤ excessBudget B lam R ε ρ k (scale R B T) := by
        unfold excessBudget
        rw [ite_eq_right hscale]
        nlinarith
      rw [hpop φ, hpop (iterate B lam dat k)] at hlt
      linarith
    simp [hempty, measure_empty]

/-- **`OptimizerSpec.fullBatchGD` corollary (`fullBatchGD_trained_ridge_tail`)**:
the excess-risk tail bound holds directly for the `TensorPack ℝ [[d]]` iterates produced by
`OptimizerSpec.fullBatchGD`. -/
theorem fullBatchGD_trained_ridge_tail {d n : ℕ} {O U : Type*} [MeasurableSpace U]
    (s : BatchSetup (Parameters d) ℝ O (Parameters d) U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (steps k : ℕ) (B T lam R ε ρ : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hlam : 0 < lam) (hR : 0 ≤ R)
    (hTR : T ^ 2 ≤ lam * R ^ 2) (hn : 1 ≤ n) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsupp : (dataLaw s) (boundedSet d B T)ᶜ = 0) :
    s.sampling {dat | ∃ φ : Parameters d, ‖φ‖ ≤ R ∧
        StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T) φ +
          excessBudget B lam R ε ρ k (scale R B T) <
          StatLean.StatisticalLearning.risk (dataLaw s) (normalizedLoss R B T)
            (packToParams (fullBatchGDRidgeIter steps B lam dat k))} ≤
      ENNReal.ofReal (2 * ((coverAxis (2 * R) (netRadius R B T ρ) d + 1) ^ d) *
        Real.exp (-2 * n * ε ^ 2)) := by
  simpa only [packToParams_fullBatchGDRidgeIter_eq_iterate] using
    trained_ridge_tail s hIID B T lam R ε ρ k hB hT hlam hR hTR hn hε hρ hsupp

/-! ## 5. First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` -/

section TheoremFamilies

/-- Configuration bundle for GD-trained ridge out-of-sample excess-risk bounds on `BatchSetup`. -/
structure TrainedRidgeConfig (d n : ℕ) (O U : Type*) [MeasurableSpace U] where
  setup : BatchSetup (Parameters d) ℝ O (Parameters d) U n
  B : ℝ
  T : ℝ
  lam : ℝ
  R : ℝ
  ε : ℝ
  ρ : ℝ
  k : ℕ
  φ₀ : Parameters d

/-- Canonical `TheoremFamily`: uniform excess-risk tail over all comparators `‖φ‖ ≤ R` for
`k`-step zero-initialized GD ridge iterates on `BatchSetup`. -/
def trainedRidgeUniformExcessFamily (d n : ℕ) (O U : Type*) [MeasurableSpace U] :
    TheoremFamily (TrainedRidgeConfig d n O U) where
  region := {c |
    IsProbabilityMeasure (dataLaw c.setup) ∧
    Sampling.IID (dataLaw c.setup) c.setup.sampling ∧
    0 ≤ c.B ∧ 0 ≤ c.T ∧ 0 < c.lam ∧ 0 ≤ c.R ∧
    c.T ^ 2 ≤ c.lam * c.R ^ 2 ∧ 1 ≤ n ∧ 0 < c.ε ∧ 0 < c.ρ ∧
    (dataLaw c.setup) (boundedSet d c.B c.T)ᶜ = 0}
  conclusion := fun c =>
    c.setup.sampling {dat | ∃ φ : Parameters d, ‖φ‖ ≤ c.R ∧
        StatLean.StatisticalLearning.risk (dataLaw c.setup) (normalizedLoss c.R c.B c.T) φ +
          excessBudget c.B c.lam c.R c.ε c.ρ c.k (scale c.R c.B c.T) <
          StatLean.StatisticalLearning.risk (dataLaw c.setup) (normalizedLoss c.R c.B c.T)
            (iterate c.B c.lam dat c.k)} ≤
      ENNReal.ofReal (2 * ((coverAxis (2 * c.R) (netRadius c.R c.B c.T c.ρ) d + 1) ^ d) *
        Real.exp (-2 * n * c.ε ^ 2))
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hprob, hIID, hB, hT, hlam, hR, hTR, hn, hε, hρ, hsupp⟩
    exact @trained_ridge_tail d n O U _ c.setup hprob hIID c.B c.T c.lam c.R c.ε c.ρ c.k
      hB hT hlam hR hTR hn hε hρ hsupp

/-- Specialization `TheoremFamily`: excess-risk tail against a designated comparator `c.φ₀`
with `‖c.φ₀‖ ≤ c.R`. -/
def trainedRidgeFixedComparatorFamily (d n : ℕ) (O U : Type*) [MeasurableSpace U] :
    TheoremFamily (TrainedRidgeConfig d n O U) where
  region := {c |
    c ∈ (trainedRidgeUniformExcessFamily d n O U).region ∧ ‖c.φ₀‖ ≤ c.R}
  conclusion := fun c =>
    c.setup.sampling {dat |
        StatLean.StatisticalLearning.risk (dataLaw c.setup) (normalizedLoss c.R c.B c.T) c.φ₀ +
          excessBudget c.B c.lam c.R c.ε c.ρ c.k (scale c.R c.B c.T) <
          StatLean.StatisticalLearning.risk (dataLaw c.setup) (normalizedLoss c.R c.B c.T)
            (iterate c.B c.lam dat c.k)} ≤
      ENNReal.ofReal (2 * ((coverAxis (2 * c.R) (netRadius c.R c.B c.T c.ρ) d + 1) ^ d) *
        Real.exp (-2 * n * c.ε ^ 2))
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := by
    intro c hc
    have hunif := (trainedRidgeUniformExcessFamily d n O U).proved c hc.1
    refine le_trans (measure_mono ?_) hunif
    intro dat hdat
    exact ⟨c.φ₀, hc.2, hdat⟩

/-- **Kernel-checked dominance**: the uniform comparator excess-risk family dominates the
fixed-comparator excess-risk family on `TrainedRidgeConfig`. -/
theorem trainedRidgeUniformExcess_dominates_fixedComparator (d n : ℕ) (O U : Type*)
    [MeasurableSpace U] :
    Dominates
      (trainedRidgeUniformExcessFamily d n O U).toClaimSpec
      (trainedRidgeFixedComparatorFamily d n O U).toClaimSpec := by
  refine ⟨fun c hc => hc.1, fun c hc hunif => ?_⟩
  refine le_trans (measure_mono ?_) hunif
  intro dat hdat
  exact ⟨c.φ₀, hc.2, hdat⟩

end TheoremFamilies

end OpenTheory.Theorems.Generalization.TrainedRidge
