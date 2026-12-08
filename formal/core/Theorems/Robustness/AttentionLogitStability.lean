import Objects.Architecture.Attention
import Objects.Metrics
import Theorems.Representation.AttentionAblation
import Assumptions.Lattice
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Attention Score/Logit Stability, Total-Variation Coupling & Focused Concentration

Layer 5 (`Theorems.Robustness.AttentionLogitStability`) grounds full Q/K/V perturbation stability,
discrete total-variation equivalence, focused attention concentration, and exponential logit-margin
certificates directly onto Layer 1–5 primitives (`Objects.Architecture.Attention`, `Objects.Metrics`,
`Theorems.Representation.AttentionAblation`, `Assumptions.Lattice`, and `Problems.{Taxonomy,
Guarantees,Dominance}`):

1. **Attention Weight `L¹` Distance = `2 * Objects.Metrics.tvDist`**:
   `rowWeightMeasure`, `isProbabilityMeasure_rowWeightMeasure`, and the exact identity
   `weightL1Diff_eq_two_mul_tvDist` bridging `weightL1Diff` directly onto `[0, 1]`-normalized
   `Objects.Metrics.tvDist`.
2. **Weight-`L¹` / TV & Joint Q/K/V Stability**:
   `rowOutput_score_perturbation_l1`, `rowOutput_score_perturbation_tv`,
   `rowOutput_score_perturbation_centered`, `rowOutput_score_perturbation_centered_tv`,
   `rowOutput_joint_qkv_perturbation`, `rowOutput_joint_qkv_perturbation_tv`,
   `rowOutput_joint_score_value_perturbation`, `multiHead_joint_qkv_perturbation`, and
   `multiHead_joint_qkv_perturbation_tv`.
3. **Focused Attention & Exponential Logit-Margin Concentration**:
   `tailMass`, `tailMass_eq_one_sub_dominant`, `focused_rowOutput_approx_dominant`,
   `focused_weight_l1_bound`, `focused_score_perturbation_stability`,
   `focused_score_perturbation_centered`, `HasLogitMargin`,
   `weight_le_exp_neg_margin_mul_dominant`, `tailMass_le_card_mul_exp_neg_margin`,
   `logit_margin_implies_focused`, and `logit_margin_output_stability`.
4. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` / `StrictlyDominates`**:
   - `multiHeadJointQKV_theoremFamily` **strictly dominates**
     `AttentionAblation.multiHeadValuePerturbation_theoremFamily` (`multiHeadJointQKV_dominates_valuePerturbation`
     & `multiHeadJointQKV_strictlyDominates_valuePerturbation`);
   - `centeredScorePerturbation_theoremFamily` dominates `rawScorePerturbation_theoremFamily`
     (`centeredScorePerturbation_dominates_rawScorePerturbation`);
   - `focusedScoreStability_theoremFamily` and `logitMarginStability_theoremFamily`.
-/

noncomputable section

open TorchLean MeasureTheory
open OpenTheory.Objects OpenTheory.Objects.Metrics
open OpenTheory.Objects.Architecture.Attention
open OpenTheory.Theorems.Representation.AttentionAblation
open OpenTheory.Assumptions.Lattice
open OpenTheory.Problems
open scoped BigOperators Classical ENNReal NNReal

namespace OpenTheory.Theorems.Robustness.AttentionLogitStability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## 1. Attention Weight `L¹` Distance, Discrete Measure & `Objects.Metrics.tvDist` Bridge -/

/-- `L¹` distance between two hard-masked attention weight distributions sharing mask `mask`:
`weightL1Diff s₁ s₂ mask = ∑ i, |(rowWeights s₁ mask).getScalar i - (rowWeights s₂ mask).getScalar i|`. -/
def weightL1Diff {n : ℕ} (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n]) : ℝ :=
  ∑ i : Fin n, |(rowWeights s₁ mask).getScalar i - (rowWeights s₂ mask).getScalar i|

theorem weightL1Diff_nonneg {n : ℕ} (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n]) :
    0 ≤ weightL1Diff s₁ s₂ mask :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp]
theorem weightL1Diff_self {n : ℕ} (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) :
    weightL1Diff s s mask = 0 := by
  simp [weightL1Diff]

theorem weightL1Diff_comm {n : ℕ} (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n]) :
    weightL1Diff s₁ s₂ mask = weightL1Diff s₂ s₁ mask := by
  unfold weightL1Diff
  refine Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

theorem weightL1Diff_le_two {n : ℕ} (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (hmask : ∃ i, mask.getScalar i = true) :
    weightL1Diff s₁ s₂ mask ≤ 2 := by
  unfold weightL1Diff
  calc
    ∑ i : Fin n, |(rowWeights s₁ mask).getScalar i - (rowWeights s₂ mask).getScalar i|
        ≤ ∑ i : Fin n,
            (|(rowWeights s₁ mask).getScalar i| + |(rowWeights s₂ mask).getScalar i|) :=
          Finset.sum_le_sum fun i _ => abs_sub _ _
    _ = ∑ i : Fin n,
            ((rowWeights s₁ mask).getScalar i + (rowWeights s₂ mask).getScalar i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_of_nonneg (weight_nonneg s₁ mask i), abs_of_nonneg (weight_nonneg s₂ mask i)]
    _ = (∑ i : Fin n, (rowWeights s₁ mask).getScalar i) +
          (∑ i : Fin n, (rowWeights s₂ mask).getScalar i) :=
          Finset.sum_add_distrib
    _ = 1 + 1 := by rw [weights_sum_one s₁ mask hmask, weights_sum_one s₂ mask hmask]
    _ = 2 := by norm_num

/-- Discrete probability measure on `Fin n` induced by hard-masked attention weights
`(rowWeights s mask).getScalar i`. -/
def rowWeightMeasure {n : ℕ} (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) : Measure (Fin n) :=
  Measure.sum fun i : Fin n =>
    ENNReal.ofReal ((rowWeights s mask).getScalar i) • Measure.dirac i

theorem rowWeightMeasure_apply {n : ℕ} (s : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (A : Set (Fin n)) :
    rowWeightMeasure s mask A =
      ∑ i : Fin n, if i ∈ A then ENNReal.ofReal ((rowWeights s mask).getScalar i) else 0 := by
  unfold rowWeightMeasure
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  by_cases hi : i ∈ A
  · simp [hi]
  · simp [hi]

theorem rowWeightMeasure_toReal_apply {n : ℕ} (s : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (A : Set (Fin n)) :
    (rowWeightMeasure s mask A).toReal =
      ∑ i : Fin n, if i ∈ A then (rowWeights s mask).getScalar i else 0 := by
  rw [rowWeightMeasure_apply]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if i ∈ A then ENNReal.ofReal ((rowWeights s mask).getScalar i) else 0) ≠ ⊤ := by
    intro i _
    split_ifs <;> simp
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact ENNReal.toReal_ofReal (weight_nonneg s mask i)
  · simp

/-- Whenever at least one key is unmasked, `rowWeightMeasure s mask` is a probability measure on `Fin n`. -/
theorem isProbabilityMeasure_rowWeightMeasure {n : ℕ} (s : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (hmask : ∃ i, mask.getScalar i = true) :
    IsProbabilityMeasure (rowWeightMeasure s mask) := by
  constructor
  rw [rowWeightMeasure_apply]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => weight_nonneg s mask i),
    weights_sum_one s mask hmask, ENNReal.ofReal_one]

/-- **Exact Bridge to `Objects.Metrics.tvDist`**:
for any two attention score vectors sharing a non-empty mask, the `L¹` attention weight distance
equals twice the `[0, 1]`-normalized total variation distance `Objects.Metrics.tvDist`:
`weightL1Diff s₁ s₂ mask = 2 * (tvDist (rowWeightMeasure s₁ mask) (rowWeightMeasure s₂ mask)).toReal`. -/
theorem weightL1Diff_eq_two_mul_tvDist {n : ℕ} (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (hmask : ∃ i, mask.getScalar i = true) :
    weightL1Diff s₁ s₂ mask =
      2 * (Metrics.tvDist (rowWeightMeasure s₁ mask) (rowWeightMeasure s₂ mask)).toReal := by
  classical
  let w₁ : Fin n → ℝ := fun i => (rowWeights s₁ mask).getScalar i
  let w₂ : Fin n → ℝ := fun i => (rowWeights s₂ mask).getScalar i
  have : IsProbabilityMeasure (rowWeightMeasure s₁ mask) :=
    isProbabilityMeasure_rowWeightMeasure s₁ mask hmask
  have : IsProbabilityMeasure (rowWeightMeasure s₂ mask) :=
    isProbabilityMeasure_rowWeightMeasure s₂ mask hmask
  let Pset : Finset (Fin n) := Finset.univ.filter fun i => w₂ i ≤ w₁ i
  have hsum_zero : ∑ i : Fin n, (w₁ i - w₂ i) = 0 := by
    rw [Finset.sum_sub_distrib, weights_sum_one s₁ mask hmask, weights_sum_one s₂ mask hmask,
      sub_self]
  have hpos_neg :
      ∑ i ∈ Pset, (w₁ i - w₂ i) = ∑ i ∈ Psetᶜ, (w₂ i - w₁ i) := by
    have hsplit := Finset.sum_add_sum_compl Pset (fun i : Fin n => w₁ i - w₂ i)
    rw [hsum_zero] at hsplit
    have hneg : ∑ i ∈ Psetᶜ, (w₂ i - w₁ i) = -(∑ i ∈ Psetᶜ, (w₁ i - w₂ i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hl1_eq : weightL1Diff s₁ s₂ mask = 2 * ∑ i ∈ Pset, (w₁ i - w₂ i) := by
    unfold weightL1Diff
    have hsplit := (Finset.sum_add_sum_compl Pset (fun i : Fin n => |w₁ i - w₂ i|)).symm
    change ∑ i : Fin n, |w₁ i - w₂ i| = _
    rw [hsplit]
    have h1 : ∑ i ∈ Pset, |w₁ i - w₂ i| = ∑ i ∈ Pset, (w₁ i - w₂ i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : w₂ i ≤ w₁ i := (Finset.mem_filter.mp hi).2
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    have h2 : ∑ i ∈ Psetᶜ, |w₁ i - w₂ i| = ∑ i ∈ Psetᶜ, (w₂ i - w₁ i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : w₁ i < w₂ i := by
        have hnot : ¬ (w₂ i ≤ w₁ i) := by
          intro hle
          exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
        exact lt_of_not_ge hnot
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hlt.le)
    rw [h1, h2, ← hpos_neg, two_mul]
  have hdiff_set : ∀ A : Set (Fin n),
      (rowWeightMeasure s₁ mask A).toReal - (rowWeightMeasure s₂ mask A).toReal =
        ∑ i : Fin n, if i ∈ A then w₁ i - w₂ i else 0 := by
    intro A
    rw [rowWeightMeasure_toReal_apply, rowWeightMeasure_toReal_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [w₁, w₂]
  have hle_right :
      weightL1Diff s₁ s₂ mask ≤
        2 * (Metrics.tvDist (rowWeightMeasure s₁ mask) (rowWeightMeasure s₂ mask)).toReal := by
    have hP_eval :
        (rowWeightMeasure s₁ mask (Pset : Set (Fin n))).toReal -
          (rowWeightMeasure s₂ mask (Pset : Set (Fin n))).toReal =
          ∑ i ∈ Pset, (w₁ i - w₂ i) := by
      rw [hdiff_set]
      simp [Finset.sum_ite_mem]
    have htv_ge := OpenTheory.Probability.abs_measure_real_sub_le_tvDist_toReal
      (rowWeightMeasure s₁ mask) (rowWeightMeasure s₂ mask)
      (s := (Pset : Set (Fin n))) (MeasurableSet.of_discrete)
    have hpos_nn : 0 ≤ ∑ i ∈ Pset, (w₁ i - w₂ i) :=
      Finset.sum_nonneg fun i hi => sub_nonneg.mpr (Finset.mem_filter.mp hi).2
    rw [hP_eval, abs_of_nonneg hpos_nn] at htv_ge
    rw [hl1_eq]
    linarith
  have hle_left :
      2 * (Metrics.tvDist (rowWeightMeasure s₁ mask) (rowWeightMeasure s₂ mask)).toReal ≤
        weightL1Diff s₁ s₂ mask := by
    have htv_le :
        Metrics.tvDist (rowWeightMeasure s₁ mask) (rowWeightMeasure s₂ mask) ≤
          ENNReal.ofReal (weightL1Diff s₁ s₂ mask / 2) := by
      refine iSup₂_le fun A _ => ENNReal.ofReal_le_ofReal ?_
      rw [hdiff_set, hl1_eq]
      have hhalf : 2 * (∑ i ∈ Pset, (w₁ i - w₂ i)) / 2 = ∑ i ∈ Pset, (w₁ i - w₂ i) := by ring
      rw [hhalf, abs_le]
      constructor
      · have hlow : -(∑ i ∈ Psetᶜ, (w₂ i - w₁ i)) ≤
            ∑ i : Fin n, if i ∈ A then w₁ i - w₂ i else 0 := by
          have hneg : -(∑ i ∈ Psetᶜ, (w₂ i - w₁ i)) = ∑ i ∈ Psetᶜ, (w₁ i - w₂ i) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hneg]
          have hrew : ∑ i ∈ Psetᶜ, (w₁ i - w₂ i) =
              ∑ i : Fin n, if i ∈ Psetᶜ then w₁ i - w₂ i else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i; simp
          rw [hrew]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hA : i ∈ A <;> by_cases hP : i ∈ Psetᶜ
          · simp [hA, hP]
          · simp only [hA, hP, ↓reduceIte]
            have hmem : i ∈ Pset := by simpa using hP
            exact sub_nonneg.mpr (Finset.mem_filter.mp hmem).2
          · simp only [hA, hP, ↓reduceIte]
            have hnot : ¬ (w₂ i ≤ w₁ i) := fun hle =>
              (Finset.mem_compl.mp hP) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
            linarith
          · simp [hA, hP]
        linarith
      · have hup : (∑ i : Fin n, if i ∈ A then w₁ i - w₂ i else 0) ≤
            ∑ i ∈ Pset, (w₁ i - w₂ i) := by
          have hrew : ∑ i ∈ Pset, (w₁ i - w₂ i) =
              ∑ i : Fin n, if i ∈ Pset then w₁ i - w₂ i else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i; simp
          rw [hrew]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hA : i ∈ A <;> by_cases hP : i ∈ Pset
          · simp [hA, hP]
          · simp only [hA, hP, ↓reduceIte]
            have hnot : ¬ (w₂ i ≤ w₁ i) := fun hle => hP (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
            linarith
          · simp only [hA, hP, ↓reduceIte]
            exact sub_nonneg.mpr (Finset.mem_filter.mp hP).2
          · simp [hA, hP]
        exact hup
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_le
    rw [ENNReal.toReal_ofReal (div_nonneg (weightL1Diff_nonneg s₁ s₂ mask) (by norm_num))] at hto
    linarith
  exact le_antisymm hle_right hle_left

/-! ## 2. Attention Output Stability Under Score & Joint Q/K/V Perturbations -/

/-- **Score-Perturbation Output Stability (`L¹` weight form)**:
if `‖values i‖ ≤ B_V` for all `i`, then
`‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤ B_V * weightL1Diff s₁ s₂ mask`. -/
theorem rowOutput_score_perturbation_l1 {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (values : Fin n → E) (B_V : ℝ)
    (hval : ∀ i, ‖values i‖ ≤ B_V) :
    ‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤
      B_V * weightL1Diff s₁ s₂ mask := by
  unfold rowOutput weightL1Diff
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    ‖∑ i : Fin n, ((rowWeights s₁ mask).getScalar i • values i -
        (rowWeights s₂ mask).getScalar i • values i)‖
        ≤ ∑ i : Fin n, ‖(rowWeights s₁ mask).getScalar i • values i -
            (rowWeights s₂ mask).getScalar i • values i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |(rowWeights s₁ mask).getScalar i - (rowWeights s₂ mask).getScalar i| *
          ‖values i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, |(rowWeights s₁ mask).getScalar i - (rowWeights s₂ mask).getScalar i| * B_V :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hval i) (abs_nonneg _)
    _ = ∑ i : Fin n, B_V * |(rowWeights s₁ mask).getScalar i - (rowWeights s₂ mask).getScalar i| :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Score-Perturbation Output Stability (`Objects.Metrics.tvDist` form)**:
`‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤ 2 * B_V * (tvDist μ₁ μ₂).toReal`. -/
theorem rowOutput_score_perturbation_tv {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (values : Fin n → E) (hmask : ∃ i, mask.getScalar i = true)
    (B_V : ℝ) (hval : ∀ i, ‖values i‖ ≤ B_V) :
    ‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤
      2 * B_V * (Metrics.tvDist (rowWeightMeasure s₁ mask) (rowWeightMeasure s₂ mask)).toReal := by
  have h1 := rowOutput_score_perturbation_l1 s₁ s₂ mask values B_V hval
  rw [weightL1Diff_eq_two_mul_tvDist s₁ s₂ mask hmask] at h1
  linarith

/-- **Centered Score-Perturbation Output Stability** (tighter by translation invariance):
for ANY reference value `v_bar : E`, if `‖values i - v_bar‖ ≤ R_V` for all `i`, then
`‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤ R_V * weightL1Diff s₁ s₂ mask`. -/
theorem rowOutput_score_perturbation_centered {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (values : Fin n → E) (v_bar : E)
    (hmask : ∃ i, mask.getScalar i = true)
    (R_V : ℝ) (hval : ∀ i, ‖values i - v_bar‖ ≤ R_V) :
    ‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤
      R_V * weightL1Diff s₁ s₂ mask := by
  have hshift : rowOutput s₁ mask values - rowOutput s₂ mask values =
      rowOutput s₁ mask (fun i => values i - v_bar) -
        rowOutput s₂ mask (fun i => values i - v_bar) := by
    unfold rowOutput
    have hs1 : ∑ i : Fin n, (rowWeights s₁ mask).getScalar i • (values i - v_bar) =
        (∑ i : Fin n, (rowWeights s₁ mask).getScalar i • values i) - v_bar := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        weights_sum_one s₁ mask hmask, one_smul]
    have hs2 : ∑ i : Fin n, (rowWeights s₂ mask).getScalar i • (values i - v_bar) =
        (∑ i : Fin n, (rowWeights s₂ mask).getScalar i • values i) - v_bar := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        weights_sum_one s₂ mask hmask, one_smul]
    rw [hs1, hs2]
    abel
  rw [hshift]
  exact rowOutput_score_perturbation_l1 s₁ s₂ mask (fun i => values i - v_bar) R_V hval

/-- **Centered Score-Perturbation Stability (`Objects.Metrics.tvDist` form)**. -/
theorem rowOutput_score_perturbation_centered_tv {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (values : Fin n → E) (v_bar : E)
    (hmask : ∃ i, mask.getScalar i = true)
    (R_V : ℝ) (hval : ∀ i, ‖values i - v_bar‖ ≤ R_V) :
    ‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤
      2 * R_V * (Metrics.tvDist (rowWeightMeasure s₁ mask) (rowWeightMeasure s₂ mask)).toReal := by
  have h1 := rowOutput_score_perturbation_centered s₁ s₂ mask values v_bar hmask R_V hval
  rw [weightL1Diff_eq_two_mul_tvDist s₁ s₂ mask hmask] at h1
  linarith

/-- **Full Single-Head Joint Q/K/V Perturbation Bound**:
perturbing scores from `s₁` to `s₂` AND values from `v₁` to `v₂` simultaneously yields
`‖rowOutput s₁ mask v₁ - rowOutput s₂ mask v₂‖ ≤ B_V * weightL1Diff s₁ s₂ mask + δ_V`. -/
theorem rowOutput_joint_qkv_perturbation {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (v₁ v₂ : Fin n → E)
    (hmask : ∃ i, mask.getScalar i = true)
    (B_V δ_V : ℝ)
    (hv₁ : ∀ i, ‖v₁ i‖ ≤ B_V)
    (hδ : ∀ i, ‖v₁ i - v₂ i‖ ≤ δ_V) :
    ‖rowOutput s₁ mask v₁ - rowOutput s₂ mask v₂‖ ≤
      B_V * weightL1Diff s₁ s₂ mask + δ_V := by
  have hdecomp : rowOutput s₁ mask v₁ - rowOutput s₂ mask v₂ =
      (rowOutput s₁ mask v₁ - rowOutput s₂ mask v₁) +
        (rowOutput s₂ mask v₁ - rowOutput s₂ mask v₂) := by abel
  rw [hdecomp]
  calc
    ‖(rowOutput s₁ mask v₁ - rowOutput s₂ mask v₁) +
        (rowOutput s₂ mask v₁ - rowOutput s₂ mask v₂)‖
        ≤ ‖rowOutput s₁ mask v₁ - rowOutput s₂ mask v₁‖ +
            ‖rowOutput s₂ mask v₁ - rowOutput s₂ mask v₂‖ := norm_add_le _ _
    _ ≤ B_V * weightL1Diff s₁ s₂ mask + δ_V :=
          add_le_add
            (rowOutput_score_perturbation_l1 s₁ s₂ mask v₁ B_V hv₁)
            (rowOutput_perturbation s₂ mask v₁ v₂ hmask δ_V hδ)

/-- **Full Single-Head Joint Q/K/V Perturbation Bound (`Objects.Metrics.tvDist` form)**. -/
theorem rowOutput_joint_qkv_perturbation_tv {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (v₁ v₂ : Fin n → E)
    (hmask : ∃ i, mask.getScalar i = true)
    (B_V δ_V : ℝ)
    (hv₁ : ∀ i, ‖v₁ i‖ ≤ B_V)
    (hδ : ∀ i, ‖v₁ i - v₂ i‖ ≤ δ_V) :
    ‖rowOutput s₁ mask v₁ - rowOutput s₂ mask v₂‖ ≤
      2 * B_V * (Metrics.tvDist (rowWeightMeasure s₁ mask) (rowWeightMeasure s₂ mask)).toReal +
        δ_V := by
  have h1 := rowOutput_joint_qkv_perturbation s₁ s₂ mask v₁ v₂ hmask B_V δ_V hv₁ hδ
  rw [weightL1Diff_eq_two_mul_tvDist s₁ s₂ mask hmask] at h1
  linarith

/-- **Explicit Joint Score-and-Value Perturbation Bound** using the centered form:
`‖rowOutput s₁ mask v₁ - rowOutput s₂ mask v₂‖ ≤ R_V * weightL1Diff s₁ s₂ mask + δ_V`. -/
theorem rowOutput_joint_score_value_perturbation {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (v₁ v₂ : Fin n → E) (v_bar : E)
    (hmask : ∃ i, mask.getScalar i = true)
    (R_V δ_V : ℝ)
    (hv₁ : ∀ i, ‖v₁ i - v_bar‖ ≤ R_V)
    (hδ : ∀ i, ‖v₁ i - v₂ i‖ ≤ δ_V) :
    ‖rowOutput s₁ mask v₁ - rowOutput s₂ mask v₂‖ ≤
      R_V * weightL1Diff s₁ s₂ mask + δ_V := by
  have hdecomp : rowOutput s₁ mask v₁ - rowOutput s₂ mask v₂ =
      (rowOutput s₁ mask v₁ - rowOutput s₂ mask v₁) +
        (rowOutput s₂ mask v₁ - rowOutput s₂ mask v₂) := by abel
  rw [hdecomp]
  calc
    ‖(rowOutput s₁ mask v₁ - rowOutput s₂ mask v₁) +
        (rowOutput s₂ mask v₁ - rowOutput s₂ mask v₂)‖
        ≤ ‖rowOutput s₁ mask v₁ - rowOutput s₂ mask v₁‖ +
            ‖rowOutput s₂ mask v₁ - rowOutput s₂ mask v₂‖ := norm_add_le _ _
    _ ≤ R_V * weightL1Diff s₁ s₂ mask + δ_V :=
          add_le_add
            (rowOutput_score_perturbation_centered s₁ s₂ mask v₁ v_bar hmask R_V hv₁)
            (rowOutput_perturbation s₂ mask v₁ v₂ hmask δ_V hδ)

/-- **Multi-Head Joint Q/K/V Perturbation Bound** (strictly generalizing
`AttentionAblation.multiHead_value_perturbation` from `s₁ = s₂` to arbitrary perturbed scores):
`‖multiHeadOutput s₁ mask v₁ proj - multiHeadOutput s₂ mask v₂ proj‖ ≤ ∑ h, ‖proj h‖ * (B_V h * weightL1Diff (s₁ h) (s₂ h) (mask h) + δ_V h)`. -/
theorem multiHead_joint_qkv_perturbation {H n : ℕ}
    (s₁ s₂ : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (v₁ v₂ : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (B_V δ_V : Fin H → ℝ)
    (hmask : ∀ h : Fin H, ∃ i, (mask h).getScalar i = true)
    (hv₁ : ∀ h : Fin H, ∀ i, ‖v₁ h i‖ ≤ B_V h)
    (hδ : ∀ h : Fin H, ∀ i, ‖v₁ h i - v₂ h i‖ ≤ δ_V h) :
    ‖multiHeadOutput s₁ mask v₁ proj - multiHeadOutput s₂ mask v₂ proj‖ ≤
      ∑ h : Fin H, ‖proj h‖ * (B_V h * weightL1Diff (s₁ h) (s₂ h) (mask h) + δ_V h) := by
  unfold multiHeadOutput headContribution
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ h : Fin H, (proj h (rowOutput (s₁ h) (mask h) (v₁ h)) -
        proj h (rowOutput (s₂ h) (mask h) (v₂ h)))‖
        ≤ ∑ h : Fin H, ‖proj h (rowOutput (s₁ h) (mask h) (v₁ h)) -
            proj h (rowOutput (s₂ h) (mask h) (v₂ h))‖ := norm_sum_le _ _
    _ = ∑ h : Fin H, ‖proj h (rowOutput (s₁ h) (mask h) (v₁ h) -
            rowOutput (s₂ h) (mask h) (v₂ h))‖ := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← map_sub]
    _ ≤ ∑ h : Fin H, ‖proj h‖ * ‖rowOutput (s₁ h) (mask h) (v₁ h) -
            rowOutput (s₂ h) (mask h) (v₂ h)‖ :=
          Finset.sum_le_sum fun h _ => ContinuousLinearMap.le_opNorm (proj h) _
    _ ≤ ∑ h : Fin H, ‖proj h‖ * (B_V h * weightL1Diff (s₁ h) (s₂ h) (mask h) + δ_V h) :=
          Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left
              (rowOutput_joint_qkv_perturbation (s₁ h) (s₂ h) (mask h) (v₁ h) (v₂ h)
                (hmask h) (B_V h) (δ_V h) (hv₁ h) (hδ h))
              (norm_nonneg (proj h))

/-- **Multi-Head Joint Q/K/V Perturbation Bound (`Objects.Metrics.tvDist` form)**. -/
theorem multiHead_joint_qkv_perturbation_tv {H n : ℕ}
    (s₁ s₂ : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (v₁ v₂ : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (B_V δ_V : Fin H → ℝ)
    (hmask : ∀ h : Fin H, ∃ i, (mask h).getScalar i = true)
    (hv₁ : ∀ h : Fin H, ∀ i, ‖v₁ h i‖ ≤ B_V h)
    (hδ : ∀ h : Fin H, ∀ i, ‖v₁ h i - v₂ h i‖ ≤ δ_V h) :
    ‖multiHeadOutput s₁ mask v₁ proj - multiHeadOutput s₂ mask v₂ proj‖ ≤
      ∑ h : Fin H, ‖proj h‖ *
        (2 * B_V h *
          (Metrics.tvDist (rowWeightMeasure (s₁ h) (mask h))
            (rowWeightMeasure (s₂ h) (mask h))).toReal + δ_V h) := by
  have h1 := multiHead_joint_qkv_perturbation s₁ s₂ mask v₁ v₂ proj B_V δ_V hmask hv₁ hδ
  refine h1.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [weightL1Diff_eq_two_mul_tvDist (s₁ h) (s₂ h) (mask h) (hmask h)]
  ring

/-! ## 3. Sharp / Focused Attention Concentration Bounds -/

/-- Total attention mass placed outside a designated token `i_star : Fin n`. -/
def tailMass {n : ℕ} (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) (i_star : Fin n) : ℝ :=
  ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)), (rowWeights s mask).getScalar j

theorem tailMass_nonneg {n : ℕ} (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) (i_star : Fin n) :
    0 ≤ tailMass s mask i_star :=
  Finset.sum_nonneg fun j _ => weight_nonneg s mask j

/-- Exact complement identity: when at least one key is unmasked,
`tailMass s mask i_star = 1 - (rowWeights s mask).getScalar i_star`. -/
theorem tailMass_eq_one_sub_dominant {n : ℕ}
    (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) (i_star : Fin n)
    (hmask : ∃ i, mask.getScalar i = true) :
    tailMass s mask i_star = 1 - (rowWeights s mask).getScalar i_star := by
  unfold tailMass
  have hsplit := Finset.sum_add_sum_compl ({i_star} : Finset (Fin n))
    (fun j : Fin n => (rowWeights s mask).getScalar j)
  rw [Finset.sum_singleton, weights_sum_one s mask hmask] at hsplit
  linarith

theorem tailMass_le_of_focused {n : ℕ}
    (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) (i_star : Fin n)
    (hmask : ∃ i, mask.getScalar i = true)
    (ε : ℝ) (hfocus : 1 - ε ≤ (rowWeights s mask).getScalar i_star) :
    tailMass s mask i_star ≤ ε := by
  rw [tailMass_eq_one_sub_dominant s mask i_star hmask]
  linarith

/-- **Focused Attention Approximation Bound**:
if the attention row places weight at least `1 - ε` on token `i_star` and all unmasked values lie
within radius `D_V` of `values i_star`, then `‖rowOutput s mask values - values i_star‖ ≤ ε * D_V`. -/
theorem focused_rowOutput_approx_dominant {n : ℕ}
    (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) (values : Fin n → E)
    (i_star : Fin n) (hmask : ∃ i, mask.getScalar i = true)
    (ε D_V : ℝ) (hD : 0 ≤ D_V)
    (hfocus : 1 - ε ≤ (rowWeights s mask).getScalar i_star)
    (hdisp : ∀ j, mask.getScalar j = true → ‖values j - values i_star‖ ≤ D_V) :
    ‖rowOutput s mask values - values i_star‖ ≤ ε * D_V := by
  have hrew : rowOutput s mask values - values i_star =
      ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)),
        (rowWeights s mask).getScalar j • (values j - values i_star) := by
    unfold rowOutput
    have hall : (∑ j : Fin n, (rowWeights s mask).getScalar j • values j) - values i_star =
        ∑ j : Fin n, (rowWeights s mask).getScalar j • (values j - values i_star) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        weights_sum_one s mask hmask, one_smul]
    rw [hall]
    have hsplit := (Finset.sum_add_sum_compl ({i_star} : Finset (Fin n))
      (fun j : Fin n => (rowWeights s mask).getScalar j • (values j - values i_star))).symm
    rw [hsplit, Finset.sum_singleton, sub_self, smul_zero, zero_add]
  rw [hrew]
  calc
    ‖∑ j ∈ ({i_star}ᶜ : Finset (Fin n)),
        (rowWeights s mask).getScalar j • (values j - values i_star)‖
        ≤ ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)),
            ‖(rowWeights s mask).getScalar j • (values j - values i_star)‖ := norm_sum_le _ _
    _ = ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)),
            (rowWeights s mask).getScalar j * ‖values j - values i_star‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg s mask j)]
    _ ≤ ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)), (rowWeights s mask).getScalar j * D_V := by
          refine Finset.sum_le_sum fun j _ => ?_
          cases hmj : mask.getScalar j with
          | false =>
              rw [weight_blocked s mask j hmj, zero_mul, zero_mul]
          | true =>
              exact mul_le_mul_of_nonneg_left (hdisp j hmj) (weight_nonneg s mask j)
    _ = tailMass s mask i_star * D_V := by rw [← Finset.sum_mul]; rfl
    _ ≤ ε * D_V := mul_le_mul_of_nonneg_right
          (tailMass_le_of_focused s mask i_star hmask ε hfocus) hD

/-- **Focused Weight `L¹` Stability**:
if two score vectors `s₁, s₂` both concentrate weight at least `1 - ε₁` and `1 - ε₂` on the same
token `i_star`, then `weightL1Diff s₁ s₂ mask ≤ 2 * (ε₁ + ε₂)`. -/
theorem focused_weight_l1_bound {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n]) (i_star : Fin n)
    (hmask : ∃ i, mask.getScalar i = true)
    (ε₁ ε₂ : ℝ)
    (hf₁ : 1 - ε₁ ≤ (rowWeights s₁ mask).getScalar i_star)
    (hf₂ : 1 - ε₂ ≤ (rowWeights s₂ mask).getScalar i_star) :
    weightL1Diff s₁ s₂ mask ≤ 2 * (ε₁ + ε₂) := by
  unfold weightL1Diff
  have hsplit := (Finset.sum_add_sum_compl ({i_star} : Finset (Fin n))
    (fun j : Fin n => |(rowWeights s₁ mask).getScalar j - (rowWeights s₂ mask).getScalar j|)).symm
  rw [hsplit, Finset.sum_singleton]
  have hw1_le : (rowWeights s₁ mask).getScalar i_star ≤ 1 := by
    have ht := tailMass_nonneg s₁ mask i_star
    rw [tailMass_eq_one_sub_dominant s₁ mask i_star hmask] at ht
    linarith
  have hw2_le : (rowWeights s₂ mask).getScalar i_star ≤ 1 := by
    have ht := tailMass_nonneg s₂ mask i_star
    rw [tailMass_eq_one_sub_dominant s₂ mask i_star hmask] at ht
    linarith
  have hdom : |(rowWeights s₁ mask).getScalar i_star - (rowWeights s₂ mask).getScalar i_star| ≤
      ε₁ + ε₂ := by
    rw [abs_le]
    constructor <;> linarith
  have htail :
      ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)),
        |(rowWeights s₁ mask).getScalar j - (rowWeights s₂ mask).getScalar j| ≤
        ε₁ + ε₂ := by
    calc
      ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)),
        |(rowWeights s₁ mask).getScalar j - (rowWeights s₂ mask).getScalar j|
          ≤ ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)),
              (|(rowWeights s₁ mask).getScalar j| + |(rowWeights s₂ mask).getScalar j|) :=
            Finset.sum_le_sum fun j _ => abs_sub _ _
      _ = ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)),
              ((rowWeights s₁ mask).getScalar j + (rowWeights s₂ mask).getScalar j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_of_nonneg (weight_nonneg s₁ mask j), abs_of_nonneg (weight_nonneg s₂ mask j)]
      _ = tailMass s₁ mask i_star + tailMass s₂ mask i_star := Finset.sum_add_distrib
      _ ≤ ε₁ + ε₂ :=
            add_le_add
              (tailMass_le_of_focused s₁ mask i_star hmask ε₁ hf₁)
              (tailMass_le_of_focused s₂ mask i_star hmask ε₂ hf₂)
  linarith

/-- **Focused Score-Perturbation Output Stability**:
if `s₁` and `s₂` place weight at least `1 - ε₁` and `1 - ε₂` on `i_star`, and all unmasked values
satisfy `‖values j - values i_star‖ ≤ D_V`, then
`‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤ (ε₁ + ε₂) * D_V`. -/
theorem focused_score_perturbation_stability {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n]) (values : Fin n → E)
    (i_star : Fin n) (hmask : ∃ i, mask.getScalar i = true)
    (ε₁ ε₂ D_V : ℝ) (hD : 0 ≤ D_V)
    (hf₁ : 1 - ε₁ ≤ (rowWeights s₁ mask).getScalar i_star)
    (hf₂ : 1 - ε₂ ≤ (rowWeights s₂ mask).getScalar i_star)
    (hdisp : ∀ j, mask.getScalar j = true → ‖values j - values i_star‖ ≤ D_V) :
    ‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤ (ε₁ + ε₂) * D_V := by
  have hdecomp : rowOutput s₁ mask values - rowOutput s₂ mask values =
      (rowOutput s₁ mask values - values i_star) -
        (rowOutput s₂ mask values - values i_star) := by abel
  rw [hdecomp]
  calc
    ‖(rowOutput s₁ mask values - values i_star) -
        (rowOutput s₂ mask values - values i_star)‖
        ≤ ‖rowOutput s₁ mask values - values i_star‖ +
            ‖rowOutput s₂ mask values - values i_star‖ := norm_sub_le _ _
    _ ≤ ε₁ * D_V + ε₂ * D_V :=
          add_le_add
            (focused_rowOutput_approx_dominant s₁ mask values i_star hmask ε₁ D_V hD hf₁ hdisp)
            (focused_rowOutput_approx_dominant s₂ mask values i_star hmask ε₂ D_V hD hf₂ hdisp)
    _ = (ε₁ + ε₂) * D_V := by ring

/-- Centered score-perturbation corollary for focused attention via `focused_weight_l1_bound`. -/
theorem focused_score_perturbation_centered {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n]) (values : Fin n → E)
    (v_bar : E) (i_star : Fin n) (hmask : ∃ i, mask.getScalar i = true)
    (ε₁ ε₂ R_V : ℝ) (hR : 0 ≤ R_V)
    (hf₁ : 1 - ε₁ ≤ (rowWeights s₁ mask).getScalar i_star)
    (hf₂ : 1 - ε₂ ≤ (rowWeights s₂ mask).getScalar i_star)
    (hval : ∀ j, ‖values j - v_bar‖ ≤ R_V) :
    ‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤ 2 * (ε₁ + ε₂) * R_V := by
  calc
    ‖rowOutput s₁ mask values - rowOutput s₂ mask values‖
        ≤ R_V * weightL1Diff s₁ s₂ mask :=
          rowOutput_score_perturbation_centered s₁ s₂ mask values v_bar hmask R_V hval
    _ ≤ R_V * (2 * (ε₁ + ε₂)) :=
          mul_le_mul_of_nonneg_left
            (focused_weight_l1_bound s₁ s₂ mask i_star hmask ε₁ ε₂ hf₁ hf₂) hR
    _ = 2 * (ε₁ + ε₂) * R_V := by ring

/-! ## 4. Logit-Margin to Exponential Attention Concentration Certificate -/

/-- A score vector `s` has logit margin `γ` at token `i_star` under mask `mask` if:
(1) `i_star` is unmasked (`mask.getScalar i_star = true`), and
(2) every other unmasked token `j ≠ i_star` has score at least `γ` smaller than `s.getScalar i_star`. -/
def HasLogitMargin {n : ℕ} (s : Tensor ℝ [n]) (mask : Tensor Bool [n])
    (i_star : Fin n) (γ : ℝ) : Prop :=
  mask.getScalar i_star = true ∧
    ∀ j : Fin n, j ≠ i_star → mask.getScalar j = true →
      s.getScalar j + γ ≤ s.getScalar i_star

/-- **Pointwise Exponential Weight Suppression from Logit Margin**:
under `HasLogitMargin s mask i_star γ`, every other key `j ≠ i_star` satisfies
`(rowWeights s mask).getScalar j ≤ exp (-γ) * (rowWeights s mask).getScalar i_star`. -/
theorem weight_le_exp_neg_margin_mul_dominant {n : ℕ}
    (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) (i_star j : Fin n) (γ : ℝ)
    (hmargin : HasLogitMargin s mask i_star γ) (hne : j ≠ i_star) :
    (rowWeights s mask).getScalar j ≤
      Real.exp (-γ) * (rowWeights s mask).getScalar i_star := by
  cases hmj : mask.getScalar j with
  | false =>
      rw [weight_blocked s mask j hmj]
      exact mul_nonneg (Real.exp_pos _).le (weight_nonneg s mask i_star)
  | true =>
      rw [weight_formula s mask j, weight_formula s mask i_star]
      have hden_pos :
          0 < Proofs.Autograd.HardMaskedSoftmax.denominator mask
                (Proofs.Autograd.getScalarE s) :=
        Proofs.Autograd.HardMaskedSoftmax.denominator_pos mask _ ⟨i_star, hmargin.1⟩
      have hnum_j :
          Proofs.Autograd.HardMaskedSoftmax.numerator mask
            (Proofs.Autograd.getScalarE s) j = Real.exp (s.getScalar j) := by
        unfold Proofs.Autograd.HardMaskedSoftmax.numerator
        simp [hmj, Proofs.Autograd.getScalarE]
      have hnum_star :
          Proofs.Autograd.HardMaskedSoftmax.numerator mask
            (Proofs.Autograd.getScalarE s) i_star = Real.exp (s.getScalar i_star) := by
        unfold Proofs.Autograd.HardMaskedSoftmax.numerator
        simp [hmargin.1, Proofs.Autograd.getScalarE]
      rw [hnum_j, hnum_star, mul_div_assoc', ← Real.exp_add]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      apply Real.exp_le_exp.mpr
      have hgap := hmargin.2 j hne hmj
      linarith

/-- **Tail-Mass Exponential Bound from Logit Margin**:
`tailMass s mask i_star ≤ (n - 1) * exp (-γ)`. -/
theorem tailMass_le_card_mul_exp_neg_margin {n : ℕ}
    (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) (i_star : Fin n) (γ : ℝ)
    (hmargin : HasLogitMargin s mask i_star γ) :
    tailMass s mask i_star ≤ ((n - 1 : ℕ) : ℝ) * Real.exp (-γ) := by
  have hw_le_one : (rowWeights s mask).getScalar i_star ≤ 1 := by
    have ht := tailMass_nonneg s mask i_star
    rw [tailMass_eq_one_sub_dominant s mask i_star ⟨i_star, hmargin.1⟩] at ht
    linarith
  have hcard : ({i_star}ᶜ : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  unfold tailMass
  calc
    ∑ j ∈ ({i_star}ᶜ : Finset (Fin n)), (rowWeights s mask).getScalar j
        ≤ ∑ _j ∈ ({i_star}ᶜ : Finset (Fin n)),
            (Real.exp (-γ) * (rowWeights s mask).getScalar i_star) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hne : j ≠ i_star := by
            intro heq
            exact (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr heq)
          exact weight_le_exp_neg_margin_mul_dominant s mask i_star j γ hmargin hne
    _ = ((({i_star}ᶜ : Finset (Fin n)).card : ℕ) : ℝ) *
          (Real.exp (-γ) * (rowWeights s mask).getScalar i_star) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n - 1 : ℕ) : ℝ) * (Real.exp (-γ) * 1) := by
          rw [hcard]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hw_le_one (Real.exp_pos _).le)
            (Nat.cast_nonneg _)
    _ = ((n - 1 : ℕ) : ℝ) * Real.exp (-γ) := by ring

/-- **Logit Margin Implies Sharp Attention Focus**:
under `HasLogitMargin s mask i_star γ`,
`1 - (n - 1) * exp (-γ) ≤ (rowWeights s mask).getScalar i_star`. -/
theorem logit_margin_implies_focused {n : ℕ}
    (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) (i_star : Fin n) (γ : ℝ)
    (hmargin : HasLogitMargin s mask i_star γ) :
    1 - ((n - 1 : ℕ) : ℝ) * Real.exp (-γ) ≤ (rowWeights s mask).getScalar i_star := by
  have htail := tailMass_le_card_mul_exp_neg_margin s mask i_star γ hmargin
  rw [tailMass_eq_one_sub_dominant s mask i_star ⟨i_star, hmargin.1⟩] at htail
  linarith

/-- **Single-Score Logit-Margin Retrieval Error Bound**:
under `HasLogitMargin s mask i_star γ` and unmasked value dispersion `D_V ≥ 0`,
`‖rowOutput s mask values - values i_star‖ ≤ (n - 1) * exp (-γ) * D_V`. -/
theorem logit_margin_retrieval_error {n : ℕ}
    (s : Tensor ℝ [n]) (mask : Tensor Bool [n]) (values : Fin n → E)
    (i_star : Fin n) (γ D_V : ℝ) (hD : 0 ≤ D_V)
    (hm : HasLogitMargin s mask i_star γ)
    (hdisp : ∀ j, mask.getScalar j = true → ‖values j - values i_star‖ ≤ D_V) :
    ‖rowOutput s mask values - values i_star‖ ≤
      ((n - 1 : ℕ) : ℝ) * Real.exp (-γ) * D_V :=
  focused_rowOutput_approx_dominant s mask values i_star ⟨i_star, hm.1⟩
    (((n - 1 : ℕ) : ℝ) * Real.exp (-γ)) D_V hD
    (logit_margin_implies_focused s mask i_star γ hm) hdisp

/-- **End-to-End Logit-Margin Output Stability Certificate**:
if `s₁` and `s₂` have logit margins `γ₁` and `γ₂` at `i_star`, and all unmasked values satisfy
`‖values j - values i_star‖ ≤ D_V`, then
`‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤ (n - 1) * (exp (-γ₁) + exp (-γ₂)) * D_V`. -/
theorem logit_margin_output_stability {n : ℕ}
    (s₁ s₂ : Tensor ℝ [n]) (mask : Tensor Bool [n]) (values : Fin n → E)
    (i_star : Fin n) (γ₁ γ₂ D_V : ℝ) (hD : 0 ≤ D_V)
    (hm₁ : HasLogitMargin s₁ mask i_star γ₁)
    (hm₂ : HasLogitMargin s₂ mask i_star γ₂)
    (hdisp : ∀ j, mask.getScalar j = true → ‖values j - values i_star‖ ≤ D_V) :
    ‖rowOutput s₁ mask values - rowOutput s₂ mask values‖ ≤
      ((n - 1 : ℕ) : ℝ) * (Real.exp (-γ₁) + Real.exp (-γ₂)) * D_V := by
  have hstab := focused_score_perturbation_stability s₁ s₂ mask values i_star
    ⟨i_star, hm₁.1⟩
    (((n - 1 : ℕ) : ℝ) * Real.exp (-γ₁))
    (((n - 1 : ℕ) : ℝ) * Real.exp (-γ₂))
    D_V hD
    (logit_margin_implies_focused s₁ mask i_star γ₁ hm₁)
    (logit_margin_implies_focused s₂ mask i_star γ₂ hm₂)
    hdisp
  have hrhs :
      (((n - 1 : ℕ) : ℝ) * Real.exp (-γ₁) + ((n - 1 : ℕ) : ℝ) * Real.exp (-γ₂)) * D_V =
        ((n - 1 : ℕ) : ℝ) * (Real.exp (-γ₁) + Real.exp (-γ₂)) * D_V := by ring
  linarith

/-! ## 5. First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` Edges -/

/-- First-class `TheoremFamily` for full multi-head joint Q/K/V perturbation stability on
`AttentionAblation.MultiHeadPerturbationCarrier`. -/
def multiHeadJointQKV_theoremFamily (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H n : ℕ) :
    TheoremFamily (MultiHeadPerturbationCarrier E F H n) where
  region := {c | (∀ h, ∃ i, (c.mask h).getScalar i = true) ∧
      (∀ h i, ‖c.v₁ h i‖ ≤ c.B_V h) ∧
      (∀ h i, ‖c.v₁ h i - c.v₂ h i‖ ≤ c.δ_V h)}
  conclusion := fun c =>
    ‖multiHeadOutput c.s₁ c.mask c.v₁ c.proj - multiHeadOutput c.s₂ c.mask c.v₂ c.proj‖ ≤
      ∑ h : Fin H, ‖c.proj h‖ * (c.B_V h * weightL1Diff (c.s₁ h) (c.s₂ h) (c.mask h) + c.δ_V h)
  family := .robustness
  signature :=
    { observable := .perturbationRobustness
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc =>
    multiHead_joint_qkv_perturbation c.s₁ c.s₂ c.mask c.v₁ c.v₂ c.proj c.B_V c.δ_V
      hc.1 hc.2.1 hc.2.2

/-- **Kernel-Checked Dominance**: `multiHeadJointQKV_theoremFamily` dominates
`AttentionAblation.multiHeadValuePerturbation_theoremFamily` (when `s₁ = s₂`, `weightL1Diff = 0`,
recovering the exact fixed-score value perturbation bound). -/
theorem multiHeadJointQKV_dominates_valuePerturbation
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H n : ℕ) :
    Dominates
      (multiHeadJointQKV_theoremFamily E F H n).toClaimSpec
      (multiHeadValuePerturbation_theoremFamily E F H n).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · intro c hc
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · intro c hc hqkv
    rcases hc with ⟨hs, _, _, _⟩
    dsimp only [multiHeadJointQKV_theoremFamily, multiHeadValuePerturbation_theoremFamily] at hqkv ⊢
    rw [hs] at hqkv ⊢
    simpa [weightL1Diff_self] using hqkv

/-- **Kernel-Checked Strict Dominance**: whenever `1 ≤ H` and `1 ≤ n`,
`multiHeadJointQKV_theoremFamily` **strictly dominates**
`AttentionAblation.multiHeadValuePerturbation_theoremFamily`, witnessed by a non-identical score pair
`s₁ ≠ s₂` inside the joint Q/K/V region and outside the fixed-score value-perturbation region. -/
theorem multiHeadJointQKV_strictlyDominates_valuePerturbation
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H n : ℕ} (hH : 1 ≤ H) (hn : 1 ≤ n) :
    StrictlyDominates
      (multiHeadJointQKV_theoremFamily E F H n).toClaimSpec
      (multiHeadValuePerturbation_theoremFamily E F H n).toClaimSpec := by
  refine ⟨multiHeadJointQKV_dominates_valuePerturbation E F H n, ?_⟩
  intro hrev
  let t0 : Tensor ℝ [n] := TorchLean.Tensor.Internal.Rep.ofFn (fun _ => (0 : ℝ))
  let t1 : Tensor ℝ [n] := TorchLean.Tensor.Internal.Rep.ofFn (fun _ => (1 : ℝ))
  let mAll : Tensor Bool [n] := TorchLean.Tensor.Internal.Rep.ofFn (fun _ => true)
  let c : MultiHeadPerturbationCarrier E F H n :=
    { s₁ := fun _ => t0
      s₂ := fun _ => t1
      mask := fun _ => mAll
      v₁ := fun _ _ => 0
      v₂ := fun _ _ => 0
      proj := fun _ => 0
      B_V := fun _ => 0
      δ_V := fun _ => 0 }
  have hc_mem : c ∈ (multiHeadJointQKV_theoremFamily E F H n).region := by
    refine ⟨fun _ => ⟨⟨0, hn⟩, ?_⟩, fun _ _ => by simp [c], fun _ _ => by simp [c]⟩
    simp [c, mAll, TorchLean.Tensor.getScalar_eq_apply]
  have hval_mem := hrev.1 hc_mem
  have hs_eq : c.s₁ = c.s₂ := hval_mem.1
  have hhead : t0 = t1 := congrFun hs_eq ⟨0, hH⟩
  have hpt : t0.getScalar ⟨0, hn⟩ = t1.getScalar ⟨0, hn⟩ := congrArg (fun t => t.getScalar ⟨0, hn⟩) hhead
  have h0 : t0.getScalar ⟨0, hn⟩ = 0 := by
    simp [t0, TorchLean.Tensor.getScalar_eq_apply]
  have h1 : t1.getScalar ⟨0, hn⟩ = 1 := by
    simp [t1, TorchLean.Tensor.getScalar_eq_apply]
  rw [h0, h1] at hpt
  norm_num at hpt

/-- Shared carrier for centered vs. raw single-head score-perturbation bounds. -/
structure ScorePerturbationCarrier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  s₁ : Tensor ℝ [n]
  s₂ : Tensor ℝ [n]
  mask : Tensor Bool [n]
  values : Fin n → E
  v_bar : E
  R_V : ℝ

/-- First-class `TheoremFamily` for centered score-perturbation stability. -/
def centeredScorePerturbation_theoremFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) : TheoremFamily (ScorePerturbationCarrier E n) where
  region := {c | (∃ i, c.mask.getScalar i = true) ∧ ∀ i, ‖c.values i - c.v_bar‖ ≤ c.R_V}
  conclusion := fun c =>
    ‖rowOutput c.s₁ c.mask c.values - rowOutput c.s₂ c.mask c.values‖ ≤
      c.R_V * weightL1Diff c.s₁ c.s₂ c.mask
  family := .robustness
  signature :=
    { observable := .perturbationRobustness
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc =>
    rowOutput_score_perturbation_centered c.s₁ c.s₂ c.mask c.values c.v_bar hc.1 c.R_V hc.2

/-- First-class `TheoremFamily` for uncentered (`v_bar = 0`) score-perturbation stability. -/
def rawScorePerturbation_theoremFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) : TheoremFamily (ScorePerturbationCarrier E n) where
  region := {c | c.v_bar = 0 ∧ (∃ i, c.mask.getScalar i = true) ∧ ∀ i, ‖c.values i‖ ≤ c.R_V}
  conclusion := fun c =>
    ‖rowOutput c.s₁ c.mask c.values - rowOutput c.s₂ c.mask c.values‖ ≤
      c.R_V * weightL1Diff c.s₁ c.s₂ c.mask
  family := .robustness
  signature :=
    { observable := .perturbationRobustness
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc =>
    rowOutput_score_perturbation_l1 c.s₁ c.s₂ c.mask c.values c.R_V hc.2.2

/-- **Kernel-Checked Dominance**: centered score-perturbation stability dominates the raw
uncentered (`v_bar = 0`) bound. -/
theorem centeredScorePerturbation_dominates_rawScorePerturbation
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Dominates
      (centeredScorePerturbation_theoremFamily E n).toClaimSpec
      (rawScorePerturbation_theoremFamily E n).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  intro c hc
  rcases hc with ⟨hv0, hmask, hval⟩
  refine ⟨hmask, fun i => ?_⟩
  simpa [hv0] using hval i

/-- Carrier for logit-margin exponential attention stability. -/
structure LogitMarginCarrier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  s₁ : Tensor ℝ [n]
  s₂ : Tensor ℝ [n]
  mask : Tensor Bool [n]
  values : Fin n → E
  i_star : Fin n
  γ₁ : ℝ
  γ₂ : ℝ
  D_V : ℝ

/-- First-class `TheoremFamily` for end-to-end logit-margin output stability. -/
def logitMarginStability_theoremFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) : TheoremFamily (LogitMarginCarrier E n) where
  region := {c | 0 ≤ c.D_V ∧ HasLogitMargin c.s₁ c.mask c.i_star c.γ₁ ∧
      HasLogitMargin c.s₂ c.mask c.i_star c.γ₂ ∧
      ∀ j, c.mask.getScalar j = true → ‖c.values j - c.values c.i_star‖ ≤ c.D_V}
  conclusion := fun c =>
    ‖rowOutput c.s₁ c.mask c.values - rowOutput c.s₂ c.mask c.values‖ ≤
      ((n - 1 : ℕ) : ℝ) * (Real.exp (-c.γ₁) + Real.exp (-c.γ₂)) * c.D_V
  family := .robustness
  signature :=
    { observable := .perturbationRobustness
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc =>
    logit_margin_output_stability c.s₁ c.s₂ c.mask c.values c.i_star c.γ₁ c.γ₂ c.D_V
      hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

end OpenTheory.Theorems.Robustness.AttentionLogitStability
