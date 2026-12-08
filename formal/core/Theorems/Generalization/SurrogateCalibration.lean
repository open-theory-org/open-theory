import Objects.Setup
import Objects.Derived
import Objects.Objective.LossAtom
import Objects.Objective.Combinators
import Assumptions.Lattice
import Assumptions.Joint
import Assumptions.Learner.Objective
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

/-! # Softmax Cross-Entropy → 0–1 Surrogate Calibration & Replace-One Bridge

Layer 5 (`Theorems.Generalization.SurrogateCalibration`) provides:

1. **Shared replace-one perturbation bridge (`ReplaceOneDataset`)**: connects coordinate-update
   datasets `Function.update S i z'` directly to `Assumptions.Joint.ReplaceOneNeighbor` and
   `Assumptions.Joint.UniformReplaceOneStable` (reused by `StabilityTransfer`). Dominated
   `[Fintype]` stability/DP results from legacy `CoupledStabilityAndRobustness` are pruned in
   favor of the general-measurable-space theory in `Theorems.Generalization.StabilityTransfer`.
2. **Exact `1 / log 2` Softmax Cross-Entropy → 0–1 Surrogate Calibration (`Δ_eval`)**:
   * Pointwise margin control (`softmaxCE_controls_zeroOne_margin`), exact calibration bound
     (`zeroOne_le_softmaxCE_div_log2`), and binary sharpness witness (`zeroOne_le_softmaxCE_div_log2_tight`);
   * Unconditional `ℝ≥0∞`-safe `Assumptions.Joint.SurrogatePair` lifting on `Objects.Setup`
     (`softmaxSurrogatePair`, zero integrability or `[Fintype X]` side conditions), plus Bochner
     `StatLean.StatisticalLearning.risk` specializations (`popZeroOneRisk_le_popSoftmaxCE_div_log2`,
     `popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype`, `setup_realRisk_zeroOne_le_softmaxCE_div_log2`);
   * Direct `Objects.Objective.LossAtom.{crossEntropyLogits, argmaxZeroOne}` and
     `ObjectiveExpr.DecoupledObjective` calibration on `Tensor ℝ [k]` (`softmaxDecoupledObjective`,
     `decoupled_argmaxZeroOne_le_crossEntropyLogits_div_log2`, `setup_tensorLogits_surrogatePair`);
   * First-class `TheoremFamily` records (`softmaxSurrogateCalibrationFamily`,
     `softmaxTensorCalibrationFamily`, `softmaxBochnerCalibrationFamily`) and kernel-checked
     dominance edges (`softmaxSurrogateCalibration_dominates_tensorLogits` via `DominatesVia`,
     `softmaxSurrogateCalibration_dominates_bochner`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset TorchLean
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Objective
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.Joint OpenTheory.Problems
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Generalization.SurrogateCalibration

/-! ## 1. Shared Replace-One Perturbation Bridge to `Assumptions.Joint` -/

section ReplaceOneBridge

/-- Replace the `i`-th entry of an `n`-element dataset `S` with a fresh example `z'`. -/
def ReplaceOneDataset {n : ℕ} {Z : Type*} (S : Fin n → Z) (i : Fin n) (z' : Z) : Fin n → Z :=
  Function.update S i z'

/-- Every `ReplaceOneDataset` perturbation satisfies `Assumptions.Joint.ReplaceOneNeighbor`. -/
theorem replaceOneDataset_neighbor {n : ℕ} {Z : Type*} (S : Fin n → Z) (i : Fin n) (z' : Z) :
    ReplaceOneNeighbor S (ReplaceOneDataset S i z') :=
  ⟨i, z', rfl⟩

/-- Exact characterization of `Assumptions.Joint.ReplaceOneNeighbor` via `ReplaceOneDataset`. -/
theorem replaceOneNeighbor_iff_exists_replaceOneDataset {n : ℕ} {Z : Type*}
    {d₁ d₂ : Fin n → Z} :
    ReplaceOneNeighbor d₁ d₂ ↔ ∃ (i : Fin n) (z' : Z), d₂ = ReplaceOneDataset d₁ i z' :=
  Iff.rfl

/-- Replacing coordinate `i` with `z'` and then restoring `S i` recovers `S`. -/
theorem replaceOneDataset_symm {n : ℕ} {Z : Type*} (S : Fin n → Z) (i : Fin n) (z' : Z) :
    ReplaceOneDataset (ReplaceOneDataset S i z') i (S i) = S := by
  unfold ReplaceOneDataset
  rw [Function.update_idem, Function.update_eq_self]

/-- Exact equivalence between `Assumptions.Joint.UniformReplaceOneStable` and
`ReplaceOneDataset` stability. -/
theorem uniformReplaceOneStable_iff_replaceOneDataset {n : ℕ} {Z Θ : Type*}
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) (β : ℝ) :
    UniformReplaceOneStable A loss β ↔
      ∀ (S : Fin n → Z) (i : Fin n) (z' z : Z),
        |loss (A S) z - loss (A (ReplaceOneDataset S i z')) z| ≤ β :=
  Iff.rfl

end ReplaceOneBridge

/-! ## 2. Exact `1 / log 2` Softmax Cross-Entropy → 0–1 Calibration (`Δ_eval`) -/

section SoftmaxSurrogateCalibration

/-- Softmax probability assigned to class `c` by logit vector `z : Y → ℝ`. -/
def softmaxProb {Y : Type*} [Fintype Y] (z : Y → ℝ) (c : Y) : ℝ :=
  Real.exp (z c) / ∑ k : Y, Real.exp (z k)

/-- Softmax cross-entropy loss `log (∑_k exp (z k)) - z y` on any finite label type `Y`. -/
def softmaxCELoss {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y) : ℝ :=
  Real.log (∑ k : Y, Real.exp (z k)) - z y

/-- Strict-argmax 0–1 classification loss: `0` iff `y` strictly dominates every other logit, and
`1` otherwise (ties are counted as classification errors). -/
def strictZeroOneLoss {Y : Type*} (z : Y → ℝ) (y : Y) : ℝ :=
  if ∀ c : Y, c ≠ y → z c < z y then 0 else 1

/-- Strict-argmax 0–1 classification loss takes values in `[0, 1]`. -/
theorem strictZeroOneLoss_mem_Icc {Y : Type*} (z : Y → ℝ) (y : Y) :
    0 ≤ strictZeroOneLoss z y ∧ strictZeroOneLoss z y ≤ 1 := by
  unfold strictZeroOneLoss
  split_ifs <;> norm_num

/-- Softmax cross-entropy equals `-log (softmaxProb z y)`. -/
theorem softmaxCELoss_eq_neg_log_softmaxProb {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y) :
    softmaxCELoss z y = -Real.log (softmaxProb z y) := by
  have hsum_pos : 0 < ∑ k : Y, Real.exp (z k) :=
    lt_of_lt_of_le (Real.exp_pos (z y))
      (Finset.single_le_sum (fun k _ => (Real.exp_pos (z k)).le) (Finset.mem_univ y))
  unfold softmaxCELoss softmaxProb
  rw [Real.log_div (ne_of_gt (Real.exp_pos (z y))) (ne_of_gt hsum_pos), Real.log_exp]
  ring

/-- Softmax cross-entropy is unconditionally nonnegative on every logit vector and label. -/
theorem softmaxCELoss_nonneg {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y) :
    0 ≤ softmaxCELoss z y := by
  have hle : Real.exp (z y) ≤ ∑ k : Y, Real.exp (z k) :=
    Finset.single_le_sum (fun k _ => (Real.exp_pos (z k)).le) (Finset.mem_univ y)
  have hlog : z y ≤ Real.log (∑ k : Y, Real.exp (z k)) := by
    rw [← Real.log_exp (z y)]
    exact Real.log_le_log (Real.exp_pos (z y)) hle
  unfold softmaxCELoss
  linarith

/-- **Softmax Cross-Entropy Controls 0–1 Classification Margin:**
whenever `softmaxCELoss z y < Real.log 2`, the true class receives softmax probability strictly
exceeding `1 / 2`, strictly dominates every competing logit `c ≠ y`, and achieves exact zero 0–1
classification error (`strictZeroOneLoss z y = 0`). -/
theorem softmaxCE_controls_zeroOne_margin {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y)
    (hce : softmaxCELoss z y < Real.log 2) :
    (1 / 2 : ℝ) < softmaxProb z y ∧
    (∀ c : Y, c ≠ y → z c < z y) ∧
    strictZeroOneLoss z y = 0 := by
  have hexp_pos : 0 < Real.exp (z y) := Real.exp_pos (z y)
  have hsum_pos : 0 < ∑ k : Y, Real.exp (z k) :=
    lt_of_lt_of_le hexp_pos
      (Finset.single_le_sum (fun k _ => (Real.exp_pos (z k)).le) (Finset.mem_univ y))
  have hlog_lt : Real.log (∑ k : Y, Real.exp (z k)) < Real.log (2 * Real.exp (z y)) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hexp_pos), Real.log_exp]
    unfold softmaxCELoss at hce
    linarith
  have hsum_lt : ∑ k : Y, Real.exp (z k) < 2 * Real.exp (z y) :=
    (Real.log_lt_log_iff hsum_pos (by positivity)).mp hlog_lt
  have hprob : (1 / 2 : ℝ) < softmaxProb z y := by
    unfold softmaxProb
    rw [div_lt_div_iff₀ (by norm_num) hsum_pos]
    linarith
  have hstrict : ∀ c : Y, c ≠ y → z c < z y := by
    intro c hc
    have hsub : ({y, c} : Finset Y) ⊆ Finset.univ := Finset.subset_univ _
    have htwo : Real.exp (z y) + Real.exp (z c) ≤ ∑ k : Y, Real.exp (z k) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => (Real.exp_pos (z k)).le)
      rwa [Finset.sum_pair (Ne.symm hc)] at hle
    have hexp_lt : Real.exp (z c) < Real.exp (z y) := by linarith
    exact Real.exp_lt_exp.mp hexp_lt
  refine ⟨hprob, hstrict, ?_⟩
  unfold strictZeroOneLoss
  exact ite_eq_left hstrict

/-- **Exact Surrogate Calibration Inequality:**
for every logit vector `z : Y → ℝ` and label `y : Y`, strict 0–1 classification loss is upper
bounded by `softmaxCELoss z y / Real.log 2`. -/
theorem zeroOne_le_softmaxCE_div_log2 {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y) :
    strictZeroOneLoss z y ≤ softmaxCELoss z y / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold strictZeroOneLoss
  by_cases h : ∀ c : Y, c ≠ y → z c < z y
  · rw [ite_eq_left h]
    exact div_nonneg (softmaxCELoss_nonneg z y) hlog2.le
  · rw [ite_eq_right h]
    have hge : Real.log 2 ≤ softmaxCELoss z y := by
      by_contra hlt
      exact h (softmaxCE_controls_zeroOne_margin z y (lt_of_not_ge hlt)).2.1
    exact (one_le_div hlog2).mpr hge

/-- **Sharpness of the Calibration Constant `1 / log 2`:**
on binary classification (`ZMod 2`), uniform zero logits attain exact equality
`strictZeroOneLoss 0 0 = softmaxCELoss 0 0 / Real.log 2 = 1`, proving the constant `1 / log 2`
in `zeroOne_le_softmaxCE_div_log2` is unimprovable. -/
theorem zeroOne_le_softmaxCE_div_log2_tight :
    strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) =
      softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) / Real.log 2 ∧
    strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h01 : strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = 1 := by
    unfold strictZeroOneLoss
    have hnot : ¬ (∀ c : ZMod 2, c ≠ 0 → (0 : ℝ) < 0) := by
      intro hall
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      exact lt_irrefl (0 : ℝ) (hall 1 h10)
    exact ite_eq_right hnot
  have hce : softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = Real.log 2 := by
    unfold softmaxCELoss
    simp [ZMod.card]
  rw [h01, hce, div_self hlog2]
  exact ⟨rfl, rfl⟩

private lemma ereal_coe_toENNReal (x : ℝ) : ((x : EReal)).toENNReal = ENNReal.ofReal x := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top x), EReal.toReal_coe]

/-- `ℝ≥0∞`-valued pointwise surrogate domination with exact factor `ENNReal.ofReal (Real.log 2)⁻¹`. -/
theorem strictZeroOneLoss_enn_le_softmaxCE_mul {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y) :
    ENNReal.ofReal (strictZeroOneLoss z y) ≤
      ENNReal.ofReal (Real.log 2)⁻¹ * ((softmaxCELoss z y : EReal)).toENNReal := by
  have hlog2_inv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  rw [ereal_coe_toENNReal, ← ENNReal.ofReal_mul hlog2_inv_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [div_eq_inv_mul] using zeroOne_le_softmaxCE_div_log2 z y

/-! ## 3. Grounding onto `Objects.Setup`, `Assumptions.Joint.SurrogatePair` & `DecoupledObjective` -/

/-- **Unconditional `ℝ≥0∞` `SurrogatePair` Calibration on `Objects.Setup`**:
for ANY measurable input space `X`, finite label space `Y`, and ANY `Setup X Y (Y → ℝ) Θ U T D`
using softmax cross-entropy loss, strict 0–1 evaluation risk is dominated by `(log 2)⁻¹` times
training population risk — with **zero** integrability, measurability, or `[Fintype X]` side
conditions. -/
theorem softmaxSurrogatePair {X Y Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y (Y → ℝ) Θ U T D)
    (hloss : s.loss = fun z y => (softmaxCELoss z y : EReal)) :
    SurrogatePair s (fun z y => ENNReal.ofReal (strictZeroOneLoss z y))
      (ENNReal.ofReal (Real.log 2)⁻¹) := by
  refine SurrogatePair.of_pointwise ENNReal.ofReal_ne_top fun z y => ?_
  rw [hloss]
  exact strictZeroOneLoss_enn_le_softmaxCE_mul z y

/-- **Population Surrogate Calibration for General Distributions (Bochner risk)**:
integrating `zeroOne_le_softmaxCE_div_log2` over any measure `P` on `X × Y` bounds the population
0–1 classification risk by the population softmax cross-entropy risk divided by `log 2`. -/
theorem popZeroOneRisk_le_popSoftmaxCE_div_log2
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    (P : Measure (X × Y)) (f : X → Y → ℝ)
    (hint01 : Integrable (fun xy : X × Y => strictZeroOneLoss (f xy.1) xy.2) P)
    (hintCE : Integrable (fun xy : X × Y => softmaxCELoss (f xy.1) xy.2) P) :
    StatLean.StatisticalLearning.risk P (fun g xy => strictZeroOneLoss (g xy.1) xy.2) f ≤
      StatLean.StatisticalLearning.risk P (fun g xy => softmaxCELoss (g xy.1) xy.2) f /
        Real.log 2 := by
  unfold StatLean.StatisticalLearning.risk
  rw [← integral_div]
  exact integral_mono hint01 (hintCE.div_const (Real.log 2))
    fun xy => zeroOne_le_softmaxCE_div_log2 (f xy.1) xy.2

/-- **Finite-Space Population Surrogate Calibration (Bochner risk, zero integrability side
conditions)**: for any finite spaces `X, Y` and any finite measure `P` on `X × Y`. -/
theorem popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure (X × Y)) [IsFiniteMeasure P] (f : X → Y → ℝ) :
    StatLean.StatisticalLearning.risk P (fun g xy => strictZeroOneLoss (g xy.1) xy.2) f ≤
      StatLean.StatisticalLearning.risk P (fun g xy => softmaxCELoss (g xy.1) xy.2) f /
        Real.log 2 :=
  popZeroOneRisk_le_popSoftmaxCE_div_log2 P f
    (Integrable.of_finite) (Integrable.of_finite)

/-- **`Objects.Setup` Bochner Risk Calibration** derived directly from `SurrogatePair`
(`ℝ≥0∞` → `ℝ` transfer for integrable losses). -/
theorem setup_realRisk_zeroOne_le_softmaxCE_div_log2
    {X Y Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y (Y → ℝ) Θ U T D)
    (hloss : s.loss = fun z y => (softmaxCELoss z y : EReal))
    (θ : Θ)
    (hint01 : Integrable (fun z : X × Y => strictZeroOneLoss (s.model θ z.1) z.2) (dataLaw s))
    (hintCE : Integrable (pointLossReal s θ) (dataLaw s)) :
    (∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s)) ≤
      realRisk s θ / Real.log 2 := by
  have hpoint : pointLossReal s θ = fun z : X × Y => softmaxCELoss (s.model θ z.1) z.2 := by
    funext z
    simp [pointLossReal, pointLoss, hloss]
  have hsur := softmaxSurrogatePair s hloss θ
  have hnn01 : 0 ≤ᵐ[dataLaw s] fun z : X × Y => strictZeroOneLoss (s.model θ z.1) z.2 :=
    ae_of_all _ fun z => (strictZeroOneLoss_mem_Icc _ _).1
  have hnnCE : 0 ≤ᵐ[dataLaw s] pointLossReal s θ :=
    ae_of_all _ fun z => by rw [hpoint]; exact softmaxCELoss_nonneg _ _
  have hlhs : evalEnnRisk s (fun z y => ENNReal.ofReal (strictZeroOneLoss z y)) θ =
      ENNReal.ofReal (∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s)) :=
    (ofReal_integral_eq_lintegral_ofReal hint01 hnn01).symm
  have hrhs : ennRisk s θ = ENNReal.ofReal (realRisk s θ) :=
    ennRisk_eq_ofReal_realRisk s θ
      (fun z => by
        show 0 ≤ s.loss (s.model θ z.1) z.2
        rw [hloss]
        exact EReal.coe_nonneg.mpr (softmaxCELoss_nonneg _ _))
      (fun z => by
        show s.loss (s.model θ z.1) z.2 ≠ ⊤
        rw [hloss]
        exact EReal.coe_ne_top _)
      hintCE
  rw [hlhs, hrhs] at hsur
  have hlog2_inv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  rw [← ENNReal.ofReal_mul hlog2_inv_nn] at hsur
  have hint_nn : 0 ≤ ∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s) :=
    integral_nonneg fun z => (strictZeroOneLoss_mem_Icc _ _).1
  have hrisk_nn : 0 ≤ realRisk s θ :=
    integral_nonneg fun z => by rw [hpoint]; exact softmaxCELoss_nonneg _ _
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsur
  rw [ENNReal.toReal_ofReal hint_nn, ENNReal.toReal_ofReal (mul_nonneg hlog2_inv_nn hrisk_nn)] at hto
  simpa [div_eq_inv_mul] using hto

/-! ### Direct Bridge to `Objects.Objective.LossAtom` & `ObjectiveExpr.DecoupledObjective` -/

section TensorLogitsBridge

/-- Exact pointwise equality between `LossAtom.crossEntropyLogits` and `softmaxCELoss` on
`Tensor.getScalar`. -/
theorem crossEntropyLogits_evalEReal_eq_softmaxCELoss {k : ℕ} (hk : 0 < k)
    (o : Tensor ℝ [k]) (y : Fin k) :
    (LossAtom.crossEntropyLogits k hk).evalEReal o y =
      (softmaxCELoss (Tensor.getScalar o) y : EReal) :=
  rfl

/-- Exact pointwise equality between `LossAtom.argmaxZeroOne` and `strictZeroOneLoss` on
`Tensor.getScalar`. -/
theorem argmaxZeroOne_evalEReal_eq_strictZeroOneLoss {k : ℕ} (hk : 0 < k)
    (o : Tensor ℝ [k]) (y : Fin k) :
    (LossAtom.argmaxZeroOne k hk).evalEReal o y =
      (strictZeroOneLoss (Tensor.getScalar o) y : EReal) := by
  by_cases h : ∀ c : Fin k, c ≠ y → Tensor.getScalar o c < Tensor.getScalar o y <;>
    simp [LossAtom.evalEReal, strictZeroOneLoss, h]

/-- Pointwise `ℝ≥0∞` domination of `LossAtom.argmaxZeroOne` by `(log 2)⁻¹ * crossEntropyLogits`. -/
theorem argmaxZeroOne_evalENN_le_crossEntropyLogits {k : ℕ} (hk : 0 < k)
    (o : Tensor ℝ [k]) (y : Fin k) :
    (LossAtom.argmaxZeroOne k hk).evalENN o y ≤
      ENNReal.ofReal (Real.log 2)⁻¹ * (LossAtom.crossEntropyLogits k hk).evalENN o y := by
  unfold LossAtom.evalENN
  rw [argmaxZeroOne_evalEReal_eq_strictZeroOneLoss hk o y,
    crossEntropyLogits_evalEReal_eq_softmaxCELoss hk o y,
    ereal_coe_toENNReal]
  exact strictZeroOneLoss_enn_le_softmaxCE_mul (Tensor.getScalar o) y

/-- Canonical `ObjectiveExpr.DecoupledObjective` pairing expected `LossAtom.crossEntropyLogits`
training loss with `LossAtom.argmaxZeroOne` deployment evaluation on `Tensor ℝ [k]`. -/
def softmaxDecoupledObjective {X Θ : Type} [MeasurableSpace X] {k : ℕ} (hk : 0 < k)
    (ρ : Measure (X × Fin k)) (model : Θ → X → Tensor ℝ [k]) :
    ObjectiveExpr.DecoupledObjective (Tensor ℝ [k]) (Fin k) Θ where
  trainObjective := ObjectiveExpr.expected ρ model (LossAtom.crossEntropyLogits k hk)
  evalLoss := LossAtom.argmaxZeroOne k hk
  evalLoss_nonneg := rfl

/-- **`DecoupledObjective` Softmax Calibration Theorem**:
directly instantiates `ObjectiveExpr.DecoupledObjective.evalRisk_le_surrogate_mul` for
`LossAtom.crossEntropyLogits` → `LossAtom.argmaxZeroOne` with exact factor `(Real.log 2)⁻¹`. -/
theorem decoupled_argmaxZeroOne_le_crossEntropyLogits_div_log2
    {X Θ : Type} [MeasurableSpace X] {k : ℕ} (hk : 0 < k)
    (ρ : Measure (X × Fin k)) (model : Θ → X → Tensor ℝ [k]) (θ : Θ) :
    (((softmaxDecoupledObjective hk ρ model).evalRisk ρ model θ : ℝ≥0∞) : EReal) ≤
      ((ENNReal.ofReal (Real.log 2)⁻¹ : ℝ≥0∞) : EReal) *
        (softmaxDecoupledObjective hk ρ model).trainObjective.eval θ :=
  ObjectiveExpr.DecoupledObjective.evalRisk_le_surrogate_mul
    (softmaxDecoupledObjective hk ρ model) ρ model
    (LossAtom.crossEntropyLogits k hk) rfl
    (ENNReal.ofReal (Real.log 2)⁻¹) ENNReal.ofReal_ne_top θ
    fun z => argmaxZeroOne_evalENN_le_crossEntropyLogits hk (model θ z.1) z.2

/-- **`Objects.Setup` `SurrogatePair` Calibration for `LossAtom.crossEntropyLogits` →
`LossAtom.argmaxZeroOne`** on `Tensor ℝ [k]`. -/
theorem setup_tensorLogits_surrogatePair {X Θ U T D : Type} [Zero T]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace D]
    {k : ℕ} (hk : 0 < k)
    (s : Setup X (Fin k) (Tensor ℝ [k]) Θ U T D)
    (hloss : s.loss = (LossAtom.crossEntropyLogits k hk).evalEReal) :
    SurrogatePair s (LossAtom.argmaxZeroOne k hk).evalENN (ENNReal.ofReal (Real.log 2)⁻¹) := by
  refine SurrogatePair.of_pointwise ENNReal.ofReal_ne_top fun o y => ?_
  rw [hloss]
  exact argmaxZeroOne_evalENN_le_crossEntropyLogits hk o y

end TensorLogitsBridge

end SoftmaxSurrogateCalibration

/-! ## 4. Layer 4 `TheoremFamily` & Kernel-Checked Dominance Structure -/

section Families

/-- Assumption region of setups trained with softmax cross-entropy on finite label space `Y`. -/
def SoftmaxCrossEntropyRegion (X Y Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    Region X Y (Y → ℝ) Θ U T D :=
  {s | s.loss = fun z y => (softmaxCELoss z y : EReal)}

/-- Assumption region of `Tensor ℝ [k]` logit setups trained with `LossAtom.crossEntropyLogits`. -/
def TensorCrossEntropyRegion (X Θ U T D : Type) [Zero T]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace D] {k : ℕ} (hk : 0 < k) :
    Region X (Fin k) (Tensor ℝ [k]) Θ U T D :=
  {s | s.loss = (LossAtom.crossEntropyLogits k hk).evalEReal}

/-- Subregion of softmax cross-entropy setups with integrable 0–1 and CE losses for Bochner risk. -/
def IntegrableSoftmaxRegion (X Y Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    Region X Y (Y → ℝ) Θ U T D :=
  {s | s.loss = (fun z y => (softmaxCELoss z y : EReal)) ∧
       (∀ θ : Θ,
         Integrable (fun z : X × Y => strictZeroOneLoss (s.model θ z.1) z.2) (dataLaw s) ∧
         Integrable (pointLossReal s θ) (dataLaw s))}

/-- **General `ℝ≥0∞` Softmax Surrogate Calibration `TheoremFamily`** (zero integrability or
finiteness assumption on `X`). -/
def softmaxSurrogateCalibrationFamily (X Y Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    TheoremFamily (Setup X Y (Y → ℝ) Θ U T D) where
  region := SoftmaxCrossEntropyRegion X Y Θ U T D
  conclusion := fun s =>
    SurrogatePair s (fun z y => ENNReal.ofReal (strictZeroOneLoss z y))
      (ENNReal.ofReal (Real.log 2)⁻¹)
  family := .generalization
  signature :=
    { observable := .calibration
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun s hs => softmaxSurrogatePair s hs

/-- **`Tensor ℝ [k]` `LossAtom.crossEntropyLogits` → `argmaxZeroOne` `TheoremFamily`**. -/
def softmaxTensorCalibrationFamily (X Θ U T D : Type) [Zero T]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace D] {k : ℕ} (hk : 0 < k) :
    TheoremFamily (Setup X (Fin k) (Tensor ℝ [k]) Θ U T D) where
  region := TensorCrossEntropyRegion X Θ U T D hk
  conclusion := fun s =>
    SurrogatePair s (LossAtom.argmaxZeroOne k hk).evalENN (ENNReal.ofReal (Real.log 2)⁻¹)
  family := .generalization
  signature :=
    { observable := .calibration
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun s hs => setup_tensorLogits_surrogatePair hk s hs

/-- **Bochner-integrable real-risk Softmax Surrogate Calibration `TheoremFamily`**. -/
def softmaxBochnerCalibrationFamily (X Y Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    TheoremFamily (Setup X Y (Y → ℝ) Θ U T D) where
  region := IntegrableSoftmaxRegion X Y Θ U T D
  conclusion := fun s =>
    ∀ θ : Θ,
      (∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s)) ≤ realRisk s θ / Real.log 2
  family := .generalization
  signature :=
    { observable := .calibration
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun s ⟨hloss, hint⟩ θ =>
    setup_realRisk_zeroOne_le_softmaxCE_div_log2 s hloss θ (hint θ).1 (hint θ).2

/-- Pullback embedding from `Tensor ℝ [k]` logit setups into `Fin k → ℝ` logit setups via
`Tensor.getScalar`. -/
def tensorToLogitSetup {X Θ U T D : Type} [Zero T]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace D] {k : ℕ}
    (s : Setup X (Fin k) (Tensor ℝ [k]) Θ U T D) :
    Setup X (Fin k) (Fin k → ℝ) Θ U T D where
  world := s.world
  sampling := s.sampling
  model := fun θ x => Tensor.getScalar (s.model θ x)
  algorithm := s.algorithm
  loss := fun z y => (softmaxCELoss z y : EReal)

/-- **Kernel-checked cross-type dominance (`DominatesVia`)**: the general finite-label
`softmaxSurrogateCalibrationFamily` dominates the `Tensor ℝ [k]` `LossAtom.crossEntropyLogits` /
`LossAtom.argmaxZeroOne` family via `tensorToLogitSetup`. -/
theorem softmaxSurrogateCalibration_dominates_tensorLogits
    (X Θ U T D : Type) [Zero T]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace D] {k : ℕ} (hk : 0 < k) :
    DominatesVia (tensorToLogitSetup (X := X) (Θ := Θ) (U := U) (T := T) (D := D) (k := k))
      (softmaxSurrogateCalibrationFamily X (Fin k) Θ U T D).toClaimSpec
      (softmaxTensorCalibrationFamily X Θ U T D hk).toClaimSpec := by
  refine ⟨fun _ _ => rfl, fun s hs hsur θ => ?_⟩
  have hθ := hsur θ
  have heval : evalEnnRisk s (LossAtom.argmaxZeroOne k hk).evalENN θ =
      evalEnnRisk (tensorToLogitSetup s) (fun z y => ENNReal.ofReal (strictZeroOneLoss z y)) θ := by
    unfold evalEnnRisk dataLaw tensorToLogitSetup
    refine lintegral_congr fun z => ?_
    unfold LossAtom.evalENN
    rw [argmaxZeroOne_evalEReal_eq_strictZeroOneLoss hk, ereal_coe_toENNReal]
  have henn : ennRisk s θ = ennRisk (tensorToLogitSetup s) θ := by
    unfold ennRisk pointLossENN pointLoss dataLaw tensorToLogitSetup
    refine lintegral_congr fun z => ?_
    rw [hs]
    rfl
  rw [heval, henn]
  exact hθ

/-- **Kernel-checked dominance**: the unconditional `ℝ≥0∞` `SurrogatePair` calibration family
dominates the Bochner-integrable real-risk calibration family (strictly weaker assumptions: zero
integrability side conditions). -/
theorem softmaxSurrogateCalibration_dominates_bochner
    (X Y Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    Dominates
      (softmaxSurrogateCalibrationFamily X Y Θ U T D).toClaimSpec
      (softmaxBochnerCalibrationFamily X Y Θ U T D).toClaimSpec := by
  refine ⟨fun _ hs => hs.1, fun s ⟨hloss, hint⟩ hsur θ => ?_⟩
  have hθ := hsur θ
  have hpoint : pointLossReal s θ = fun z : X × Y => softmaxCELoss (s.model θ z.1) z.2 := by
    funext z
    simp [pointLossReal, pointLoss, hloss]
  have hnn01 : 0 ≤ᵐ[dataLaw s] fun z : X × Y => strictZeroOneLoss (s.model θ z.1) z.2 :=
    ae_of_all _ fun z => (strictZeroOneLoss_mem_Icc _ _).1
  have hlhs : evalEnnRisk s (fun z y => ENNReal.ofReal (strictZeroOneLoss z y)) θ =
      ENNReal.ofReal (∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s)) :=
    (ofReal_integral_eq_lintegral_ofReal (hint θ).1 hnn01).symm
  have hrhs : ennRisk s θ = ENNReal.ofReal (realRisk s θ) :=
    ennRisk_eq_ofReal_realRisk s θ
      (fun z => by
        show 0 ≤ s.loss (s.model θ z.1) z.2
        rw [hloss]
        exact EReal.coe_nonneg.mpr (softmaxCELoss_nonneg _ _))
      (fun z => by
        show s.loss (s.model θ z.1) z.2 ≠ ⊤
        rw [hloss]
        exact EReal.coe_ne_top _)
      (hint θ).2
  rw [hlhs, hrhs] at hθ
  have hlog2_inv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  rw [← ENNReal.ofReal_mul hlog2_inv_nn] at hθ
  have hint_nn : 0 ≤ ∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s) :=
    integral_nonneg fun z => (strictZeroOneLoss_mem_Icc _ _).1
  have hrisk_nn : 0 ≤ realRisk s θ :=
    integral_nonneg fun z => by rw [hpoint]; exact softmaxCELoss_nonneg _ _
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hθ
  rw [ENNReal.toReal_ofReal hint_nn, ENNReal.toReal_ofReal (mul_nonneg hlog2_inv_nn hrisk_nn)] at hto
  simpa [div_eq_inv_mul] using hto

end Families

end OpenTheory.Theorems.Generalization.SurrogateCalibration
