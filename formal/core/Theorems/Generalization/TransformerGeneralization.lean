import Objects.Architecture.Attention
import Objects.Architecture.Cut
import Objects.Protocol
import Objects.Setup
import Objects.Derived
import Assumptions.World.Sampling
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Foundations.Geometry.BallCover
import Foundations.Probability.MomentEnvelopes
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Representation.AttentionAblation
import Theorems.Robustness.AttentionLogitStability
import Theorems.Robustness.DeepResidualScaling
import Theorems.Optimization.InContextRetrieval
import Theorems.Generalization.Covering
import Theorems.Generalization.TrajectoryGeneralization
import Theorems.Generalization.PredictionGap

/-!
# End-to-End Transformer Parameter Stability, Covering Generalization, In-Context Risk, and Mechanistic Safety Alignment

Layer 5 (`Theorems.Generalization.TransformerGeneralization`) unifies four pillars of Transformer
statistical learning and mechanistic safety theory directly on the Stage 2/3 canonical spine
(`Assumptions.Learner.Architecture.DepthScaledResidual`, `Objects.BatchSetup`,
`Objects.Protocol.World.FewShotQKV`, `Objects.Derived.SafetyProbe`,
`Problems.SafeInterventionTradeoff`, `Foundations.Geometry.BallCover`,
`Foundations.Probability.MomentEnvelopes`, and `Problems.{TheoremFamily, Dominates,
StrictlyDominates}`):

1. **Multi-Layer Transformer Parameter-to-Output Stability & `DepthScaledResidual` Propagation**:
   - Proves exact identity `residualTrajectory_eq_residualRollout` connecting `AttentionAblation`'s
     `residualTrajectory` with Layer 3 `Assumptions.Learner.Architecture.residualRollout`.
   - Proves `transformer_stack_param_perturbation_le`, `transformer_depth_scaled_lip_bound`, and
     `transformer_depthScaledResidual_param_perturbation_le`: under
     `Assumptions.Learner.Architecture.DepthScaledResidual L c₀ (branch u)` and `L₀ / L` per-layer
     parameter sensitivity, the `L`-layer parameter-to-output Lipschitz constant is bounded by
     `L₀ * (1 + c₀ / L) ^ L` and uniformly in depth by `L₀ * Real.exp c₀`.
2. **Transformer Hypothesis Class Covering Numbers & Uniform Generalization on `Objects.BatchSetup`**:
   - Constructs explicit Euclidean ball covers (`transformerBall_loss_cover`) reusing
     `Foundations.Geometry.euclideanBall_net`.
   - Proves `transformer_batchSetup_uniform_deviation_tail`,
     `transformer_batchSetup_approx_erm_excess_risk_tail`, and the depth-independent
     `transformer_depthScaled_batchSetup_uniform_deviation_tail` directly on `Objects.BatchSetup`
     via `Theorems.Generalization.Covering`.
3. **End-to-End In-Context Learning (ICL) Excess Population Risk on `Objects.Protocol.World.FewShotQKV`**:
   - Proves `icl_end_to_end_excess_risk_bound`, `icl_total_risk_monotone_in_steps`, and
     `icl_end_to_end_target_accuracy`.
   - Proves `fewShotQKV_end_to_end_ennRisk_bound` directly on `Objects.Protocol.World.FewShotQKV`
     and `Objects.Setup` (`ennRisk`) via `InContextRetrieval.fewShotQKV_setup_ennRisk_bound`.
4. **Mechanistic Interpretability & Safety Alignment Control via `Objects.Derived.SafetyProbe` & `Problems.SafeInterventionTradeoff`**:
   - Proves `safety_intervention_tradeoff_bound` and `safety_intervention_safeTradeoff_enn`
     (directly inhabiting `Problems.SafeInterventionTradeoff`).
   - Proves `ablated_multiHead_unsafe_proj_zero`,
     `orthogonal_circuit_ablation_zero_unsafe_and_risk_bound`, and
     `orthogonal_circuit_ablation_safeTradeoff_enn` (directly inhabiting
     `Problems.SafeInterventionTradeoff` via `multiHeadRepFactorization` and
     `AttentionAblation.repFactor_intervene_ennRisk_bound`).
5. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` / `StrictlyDominates`**:
   - Exports 8 `TheoremFamily` records across all four pillars and proves kernel-checked
     `transformerDepthScaledPow_dominates_exp`, `transformerUniformDeviation_dominates_approxERM`,
     `iclEndToEndRisk_dominates_targetAccuracy`, `safetyIntervention_dominates_exactZero`, and
     `safetyIntervention_strictlyDominates_exactZero`.
-/

noncomputable section

open TorchLean MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open OpenTheory.Foundations.Geometry
open OpenTheory.Foundations.Probability.MomentEnvelopes
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Derived
open OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Learner.Architecture
open OpenTheory.Problems
open OpenTheory.Theorems.Representation.AttentionAblation
open OpenTheory.Theorems.Robustness
open OpenTheory.Theorems.Robustness.AttentionLogitStability
open OpenTheory.Theorems.Optimization.InContextRetrieval
open OpenTheory.Theorems.Generalization.Covering
open OpenTheory.Theorems.Generalization.TrajectoryGeneralization
open OpenTheory.Theorems.Generalization.PredictionGap
open scoped BigOperators ENNReal NNReal

namespace OpenTheory.Theorems.Generalization.TransformerGeneralization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## 1. Multi-Layer Transformer Parameter-to-Output Stability & `DepthScaledResidual` Propagation -/

/-- Cumulative perturbation envelope across an `L`-layer Transformer residual stack where
layer `t : Fin L` has branch Lipschitz constant `c t` and parameter sensitivity `L_param t`
under parameter displacement `δ_param`. -/
def layerParameterPerturbationEnvelope (L : ℕ) (c : Fin L → ℝ) (L_param : Fin L → ℝ)
    (δ_param : ℝ) : ℝ :=
  residualPerturbationEnvelope L c (fun t => L_param t * δ_param)

/-- Cumulative parameter-to-output Lipschitz constant of an `L`-layer Transformer residual stack
with per-layer branch Lipschitz constants `c : Fin L → ℝ` and parameter sensitivities
`L_param : Fin L → ℝ`. -/
def transformerStackLip (L : ℕ) (c : Fin L → ℝ) (L_param : Fin L → ℝ) : ℝ :=
  residualPerturbationEnvelope L c L_param

omit [NormedSpace ℝ F] in
/-- Exact identity between `AttentionAblation.residualTrajectory` and Layer 3
`Assumptions.Learner.Architecture.residualRollout` for every depth `L : ℕ`. -/
theorem residualTrajectory_eq_residualRollout (L : ℕ)
    (branch : Fin L → F → F) (x : F) :
    residualTrajectory L branch x = residualRollout branch x := by
  induction L with
  | zero =>
      rfl
  | succ k ih =>
      simp only [residualTrajectory, residualRollout, Fin.foldl_succ_last]
      rw [ih (fun t => branch t.castSucc)]
      rfl

/-- Linear homogeneity of `residualPerturbationEnvelope` in the additive perturbation schedule:
scaling every layer's perturbation budget by `sFactor` scales the cumulative envelope by
`sFactor`. -/
theorem transformerPerturbationEnvelope_smul (L : ℕ) (c L_param : Fin L → ℝ) (sFactor : ℝ) :
    residualPerturbationEnvelope L c (fun t => L_param t * sFactor) =
      residualPerturbationEnvelope L c L_param * sFactor := by
  induction L with
  | zero =>
      simp [residualPerturbationEnvelope]
  | succ k ih =>
      simp only [residualPerturbationEnvelope]
      rw [ih (fun t => c t.castSucc) (fun t => L_param t.castSucc)]
      ring

/-- `layerParameterPerturbationEnvelope` factors as `transformerStackLip L c L_param * δ_param`. -/
theorem layerParameterPerturbationEnvelope_eq_mul (L : ℕ) (c L_param : Fin L → ℝ) (δ_param : ℝ) :
    layerParameterPerturbationEnvelope L c L_param δ_param =
      transformerStackLip L c L_param * δ_param :=
  transformerPerturbationEnvelope_smul L c L_param δ_param

/-- Nonnegativity of `transformerStackLip` when branch Lipschitz constants and parameter
sensitivities are nonnegative. -/
theorem transformerStackLip_nonneg (L : ℕ) (c L_param : Fin L → ℝ)
    (hc : ∀ t, 0 ≤ c t) (hL_param : ∀ t, 0 ≤ L_param t) :
    0 ≤ transformerStackLip L c L_param :=
  residualPerturbationEnvelope_nonneg L c L_param hc hL_param

omit [NormedSpace ℝ F] in
/-- **Multi-Layer Transformer Parameter-to-Output Perturbation Bound
(`transformer_stack_param_perturbation_le`)**:
For two parameter vectors `u, v : Parameters p` generating `L`-layer residual branch families
`branch u, branch v : Fin L → F → F` where `branch u t` is `c t`-Lipschitz in its state input and
`‖branch u t y - branch v t y‖ ≤ L_param t * ‖u - v‖`, the `L`-layer residual outputs starting
from `x : F` differ in norm by at most `transformerStackLip L c L_param * ‖u - v‖`. -/
theorem transformer_stack_param_perturbation_le {p : ℕ} (L : ℕ)
    (branch : Parameters p → Fin L → F → F)
    (c : Fin L → NNReal) (L_param : Fin L → ℝ)
    (u v : Parameters p)
    (hLip : ∀ t, LipschitzWith (c t) (branch u t))
    (hParam : ∀ t y, ‖branch u t y - branch v t y‖ ≤ L_param t * ‖u - v‖)
    (x : F) :
    ‖residualRollout (branch u) x - residualRollout (branch v) x‖ ≤
      transformerStackLip L (fun t => (c t : ℝ)) L_param * ‖u - v‖ := by
  rw [← residualTrajectory_eq_residualRollout, ← residualTrajectory_eq_residualRollout]
  have hpert := multilayer_residual_perturbation L (branch u) (branch v) c
    (fun t => L_param t * ‖u - v‖) hLip hParam x
  rwa [transformerPerturbationEnvelope_smul] at hpert

/-- Monotonicity of `residualPerturbationEnvelope` with respect to per-layer Lipschitz constants
and perturbation budgets. -/
theorem residualPerturbationEnvelope_mono (L : ℕ) (c₁ c₂ ε₁ ε₂ : Fin L → ℝ)
    (hc₁ : ∀ t, 0 ≤ c₁ t) (hε₁ : ∀ t, 0 ≤ ε₁ t)
    (hc : ∀ t, c₁ t ≤ c₂ t) (hε : ∀ t, ε₁ t ≤ ε₂ t) :
    residualPerturbationEnvelope L c₁ ε₁ ≤ residualPerturbationEnvelope L c₂ ε₂ := by
  induction L with
  | zero =>
      exact le_rfl
  | succ k ih =>
      simp only [residualPerturbationEnvelope]
      have hprev := ih
        (fun t => c₁ t.castSucc) (fun t => c₂ t.castSucc)
        (fun t => ε₁ t.castSucc) (fun t => ε₂ t.castSucc)
        (fun t => hc₁ t.castSucc) (fun t => hε₁ t.castSucc)
        (fun t => hc t.castSucc) (fun t => hε t.castSucc)
      have henv_nonneg := residualPerturbationEnvelope_nonneg k
        (fun t => c₁ t.castSucc) (fun t => ε₁ t.castSucc)
        (fun t => hc₁ t.castSucc) (fun t => hε₁ t.castSucc)
      have h1 : 0 ≤ 1 + c₂ (Fin.last k) := by linarith [hc₁ (Fin.last k), hc (Fin.last k)]
      have hmul :
          (1 + c₁ (Fin.last k)) *
            residualPerturbationEnvelope k (fun t => c₁ t.castSucc) (fun t => ε₁ t.castSucc) ≤
          (1 + c₂ (Fin.last k)) *
            residualPerturbationEnvelope k (fun t => c₂ t.castSucc) (fun t => ε₂ t.castSucc) := by
        calc
          (1 + c₁ (Fin.last k)) *
              residualPerturbationEnvelope k (fun t => c₁ t.castSucc) (fun t => ε₁ t.castSucc) ≤
              (1 + c₂ (Fin.last k)) *
                residualPerturbationEnvelope k (fun t => c₁ t.castSucc) (fun t => ε₁ t.castSucc) :=
            mul_le_mul_of_nonneg_right (by linarith [hc (Fin.last k)]) henv_nonneg
          _ ≤ (1 + c₂ (Fin.last k)) *
                residualPerturbationEnvelope k (fun t => c₂ t.castSucc) (fun t => ε₂ t.castSucc) :=
            mul_le_mul_of_nonneg_left hprev h1
      exact add_le_add hmul (hε (Fin.last k))

/-- Upper bound for `residualPerturbationEnvelope` with constant per-layer branch Lipschitz
constant `cStep ≥ 0` and constant per-layer perturbation `epsStep ≥ 0`:
by induction on `k`, `residualPerturbationEnvelope k (fun _ => cStep) (fun _ => epsStep) ≤ k * epsStep * (1 + cStep) ^ k`. -/
theorem residualPerturbationEnvelope_const_le (k : ℕ) (cStep epsStep : ℝ)
    (hc : 0 ≤ cStep) (hε : 0 ≤ epsStep) :
    residualPerturbationEnvelope k (fun _ => cStep) (fun _ => epsStep) ≤
      (k : ℝ) * epsStep * (1 + cStep) ^ k := by
  induction k with
  | zero =>
      simp [residualPerturbationEnvelope]
  | succ m ih =>
      simp only [residualPerturbationEnvelope]
      have h1_nonneg : 0 ≤ 1 + cStep := by linarith
      have hpow_ge_one : 1 ≤ (1 + cStep) ^ (m + 1) :=
        one_le_pow₀ (by linarith : 1 ≤ 1 + cStep)
      have hε_pow : epsStep ≤ epsStep * (1 + cStep) ^ (m + 1) := by
        calc
          epsStep = epsStep * 1 := (mul_one epsStep).symm
          _ ≤ epsStep * (1 + cStep) ^ (m + 1) := mul_le_mul_of_nonneg_left hpow_ge_one hε
      calc
        (1 + cStep) * residualPerturbationEnvelope m (fun _ => cStep) (fun _ => epsStep) + epsStep ≤
            (1 + cStep) * ((m : ℝ) * epsStep * (1 + cStep) ^ m) +
              epsStep * (1 + cStep) ^ (m + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih h1_nonneg) hε_pow
        _ = ((m + 1 : ℕ) : ℝ) * epsStep * (1 + cStep) ^ (m + 1) := by
          push_cast
          rw [pow_succ]
          ring

/-- **Depth-Independent `1 / L` Residual Scaling Bound for Transformer Stack Lipschitz Constant
(`transformer_depth_scaled_lip_bound`)**:
When an `L`-layer Transformer (`0 < L`) uses `1 / L` residual scaling so that each layer `t : Fin L`
satisfies `0 ≤ c t ≤ c₀ / L` and `0 ≤ L_param t ≤ L₀ / L` (with `0 ≤ c₀` and `0 ≤ L₀`), the
cumulative parameter-to-output Lipschitz constant `transformerStackLip L c L_param` satisfies:
1. `transformerStackLip L c L_param ≤ L₀ * (1 + c₀ / L) ^ L`, and
2. `transformerStackLip L c L_param ≤ L₀ * Real.exp c₀` (uniformly bounded in depth `L`). -/
theorem transformer_depth_scaled_lip_bound {L : ℕ} (hL : 0 < L)
    (c L_param : Fin L → ℝ) {c₀ L₀ : ℝ}
    (hc0 : 0 ≤ c₀) (hL0 : 0 ≤ L₀)
    (hc_nonneg : ∀ t, 0 ≤ c t)
    (hL_nonneg : ∀ t, 0 ≤ L_param t)
    (hc_bound : ∀ t, c t ≤ c₀ / (L : ℝ))
    (hL_bound : ∀ t, L_param t ≤ L₀ / (L : ℝ)) :
    transformerStackLip L c L_param ≤ L₀ * (1 + c₀ / (L : ℝ)) ^ L ∧
    transformerStackLip L c L_param ≤ L₀ * Real.exp c₀ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc_step_nonneg : 0 ≤ c₀ / (L : ℝ) := div_nonneg hc0 hL_pos.le
  have hL_step_nonneg : 0 ≤ L₀ / (L : ℝ) := div_nonneg hL0 hL_pos.le
  have hmono := residualPerturbationEnvelope_mono L
    c (fun _ => c₀ / (L : ℝ)) L_param (fun _ => L₀ / (L : ℝ))
    hc_nonneg hL_nonneg hc_bound hL_bound
  have hconst := residualPerturbationEnvelope_const_le L
    (c₀ / (L : ℝ)) (L₀ / (L : ℝ)) hc_step_nonneg hL_step_nonneg
  have hcancel : (L : ℝ) * (L₀ / (L : ℝ)) = L₀ :=
    mul_div_cancel₀ L₀ (ne_of_gt hL_pos)
  have hpow_bound : transformerStackLip L c L_param ≤ L₀ * (1 + c₀ / (L : ℝ)) ^ L := by
    unfold transformerStackLip
    calc
      residualPerturbationEnvelope L c L_param ≤
          residualPerturbationEnvelope L (fun _ => c₀ / (L : ℝ)) (fun _ => L₀ / (L : ℝ)) := hmono
      _ ≤ (L : ℝ) * (L₀ / (L : ℝ)) * (1 + c₀ / (L : ℝ)) ^ L := hconst
      _ = L₀ * (1 + c₀ / (L : ℝ)) ^ L := by rw [hcancel]
  have hexp_bound : transformerStackLip L c L_param ≤ L₀ * Real.exp c₀ :=
    hpow_bound.trans (mul_le_mul_of_nonneg_left (one_add_div_pow_le_exp hL hc0) hL0)
  exact ⟨hpow_bound, hexp_bound⟩

omit [NormedSpace ℝ F] in
/-- **Layer 3 `DepthScaledResidual` Parameter-to-Output Stability**:
directly grounded on `Assumptions.Learner.Architecture.DepthScaledResidual L c₀ (branch u)`.
When an `L`-layer residual network (`0 < L`) satisfies `DepthScaledResidual L c₀ (branch u)` and
per-layer parameter sensitivity `(L₀ / L) * ‖u - v‖`, the `residualRollout` outputs differ by at
most `L₀ * (1 + c₀ / L) ^ L * ‖u - v‖` and uniformly in depth by `L₀ * Real.exp c₀ * ‖u - v‖`. -/
theorem transformer_depthScaledResidual_param_perturbation_le {p L : ℕ} (hL : 0 < L)
    (branch : Parameters p → Fin L → F → F)
    (c₀ : ℝ≥0) {L₀ : ℝ} (hL0 : 0 ≤ L₀)
    (u v : Parameters p)
    (hres : DepthScaledResidual L c₀ (branch u))
    (hParam : ∀ t y, ‖branch u t y - branch v t y‖ ≤ (L₀ / (L : ℝ)) * ‖u - v‖)
    (x : F) :
    ‖residualRollout (branch u) x - residualRollout (branch v) x‖ ≤
      L₀ * (1 + (c₀ : ℝ) / (L : ℝ)) ^ L * ‖u - v‖ ∧
    ‖residualRollout (branch u) x - residualRollout (branch v) x‖ ≤
      L₀ * Real.exp (c₀ : ℝ) * ‖u - v‖ := by
  have hbase := transformer_stack_param_perturbation_le L branch
    (fun _ => c₀ / (L : ℝ≥0)) (fun _ => L₀ / (L : ℝ)) u v hres hParam x
  have hlip := transformer_depth_scaled_lip_bound hL
    (fun _ : Fin L => ((c₀ / (L : ℝ≥0) : ℝ≥0) : ℝ))
    (fun _ : Fin L => L₀ / (L : ℝ))
    c₀.coe_nonneg hL0
    (fun _ => NNReal.coe_nonneg _)
    (fun _ => div_nonneg hL0 (Nat.cast_nonneg L))
    (fun _ => by simp [NNReal.coe_div, NNReal.coe_natCast])
    (fun _ => le_rfl)
  exact ⟨hbase.trans (mul_le_mul_of_nonneg_right hlip.1 (norm_nonneg _)),
    hbase.trans (mul_le_mul_of_nonneg_right hlip.2 (norm_nonneg _))⟩

/-! ## 2. Transformer Hypothesis Class Covering Numbers & Uniform Generalization on `Objects.BatchSetup` -/

/-- Parameter-indexed observation loss for a parameterized model `model : Parameters p → Z → F`,
label map `yOf : Z → F`, and loss function `ℓ : F → F → ℝ`. -/
def transformerParamLoss {Z : Type*} {p : ℕ}
    (model : Parameters p → Z → F) (yOf : Z → F) (ℓ : F → F → ℝ)
    (u : Parameters p) (z : Z) : ℝ :=
  ℓ (model u z) (yOf z)

/-- Parameter-to-loss Lipschitz constant `L_ℓ * transformerStackLip L c L_param` for an
`L`-layer Transformer. -/
def transformerLossLipConst (L : ℕ) (L_ℓ : ℝ) (c L_param : Fin L → ℝ) : ℝ :=
  L_ℓ * transformerStackLip L c L_param

/-- Nonnegativity of `transformerLossLipConst` when `L_ℓ`, `c`, and `L_param` are nonnegative. -/
theorem transformerLossLipConst_nonneg (L : ℕ) {L_ℓ : ℝ} (c L_param : Fin L → ℝ)
    (hLℓ : 0 ≤ L_ℓ) (hc : ∀ t, 0 ≤ c t) (hL_param : ∀ t, 0 ≤ L_param t) :
    0 ≤ transformerLossLipConst L L_ℓ c L_param :=
  mul_nonneg hLℓ (transformerStackLip_nonneg L c L_param hc hL_param)

omit [NormedSpace ℝ F] in
/-- **Parameter-to-Loss Lipschitz Bound for `L`-Layer Transformers (`transformerParamLoss_lipschitz`)**:
If `model : Parameters p → Z → F` satisfies
`‖model u z - model v z‖ ≤ transformerStackLip L c L_param * ‖u - v‖` and `ℓ : F → F → ℝ` is
`L_ℓ`-Lipschitz in its prediction argument, then `transformerParamLoss model yOf ℓ` is
`(L_ℓ * transformerStackLip L c L_param)`-Lipschitz in `u : Parameters p`. -/
theorem transformerParamLoss_lipschitz {Z : Type*} {p : ℕ} (L : ℕ)
    (model : Parameters p → Z → F) (yOf : Z → F) (ℓ : F → F → ℝ)
    {L_ℓ : ℝ} (c L_param : Fin L → ℝ)
    (hLℓ : 0 ≤ L_ℓ)
    (hℓ : ∀ p₁ p₂ y : F, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * ‖p₁ - p₂‖)
    (hmodel : ∀ (u v : Parameters p) (z : Z),
      ‖model u z - model v z‖ ≤ transformerStackLip L c L_param * ‖u - v‖)
    (u v : Parameters p) (z : Z) :
    |transformerParamLoss model yOf ℓ u z - transformerParamLoss model yOf ℓ v z| ≤
      (L_ℓ * transformerStackLip L c L_param) * ‖u - v‖ := by
  unfold transformerParamLoss
  calc
    |ℓ (model u z) (yOf z) - ℓ (model v z) (yOf z)| ≤
        L_ℓ * ‖model u z - model v z‖ := hℓ (model u z) (model v z) (yOf z)
    _ ≤ L_ℓ * (transformerStackLip L c L_param * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (hmodel u v z) hLℓ
    _ = (L_ℓ * transformerStackLip L c L_param) * ‖u - v‖ := by ring

omit [NormedSpace ℝ F] in
/-- Direct specialization of `transformerParamLoss_lipschitz` to an explicit `L`-layer residual
stack `fun w z' => residualRollout (branch w) (xOf z')`. -/
theorem transformerStack_paramLoss_lipschitz {Z : Type*} {p : ℕ} (L : ℕ)
    (branch : Parameters p → Fin L → F → F) (xOf : Z → F) (yOf : Z → F) (ℓ : F → F → ℝ)
    {L_ℓ : ℝ} (c : Fin L → NNReal) (L_param : Fin L → ℝ)
    (hLℓ : 0 ≤ L_ℓ)
    (hℓ : ∀ p₁ p₂ y : F, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * ‖p₁ - p₂‖)
    (hLip : ∀ (u : Parameters p) (t : Fin L), LipschitzWith (c t) (branch u t))
    (hParam : ∀ (u v : Parameters p) (t : Fin L) (y : F),
      ‖branch u t y - branch v t y‖ ≤ L_param t * ‖u - v‖)
    (u v : Parameters p) (z : Z) :
    |transformerParamLoss (fun w z' => residualRollout (branch w) (xOf z')) yOf ℓ u z -
      transformerParamLoss (fun w z' => residualRollout (branch w) (xOf z')) yOf ℓ v z| ≤
      (L_ℓ * transformerStackLip L (fun t => (c t : ℝ)) L_param) * ‖u - v‖ :=
  transformerParamLoss_lipschitz L
    (fun w z' => residualRollout (branch w) (xOf z')) yOf ℓ
    (fun t => (c t : ℝ)) L_param hLℓ hℓ
    (fun u' v' z' =>
      transformer_stack_param_perturbation_le L branch c L_param u' v'
        (hLip u') (hParam u' v') (xOf z'))
    u v z

omit [NormedSpace ℝ F] in
/-- **Explicit Finite Loss Cover for the Transformer Parameter Ball (`transformerBall_loss_cover`)**:
Using `Foundations.Geometry.euclideanBall_net`, for any radius `rad ≥ 0` and grid resolution
`δ > 0`, there is an explicit finite cover `models : Finset (Parameters p)` of `trajectoryBall p rad`
of cardinality at most `ballCoverCard rad δ p = (coverAxis rad δ p + 1) ^ p` with uniform loss
error `(L_ℓ * transformerStackLip L c L_param) * δ`. -/
theorem transformerBall_loss_cover {Z : Type*} {p : ℕ} (L : ℕ)
    (model : Parameters p → Z → F) (yOf : Z → F) (ℓ : F → F → ℝ)
    {L_ℓ rad δ : ℝ} (c L_param : Fin L → ℝ)
    (hLℓ : 0 ≤ L_ℓ) (hc : ∀ t, 0 ≤ c t) (hL_param : ∀ t, 0 ≤ L_param t)
    (hrad : 0 ≤ rad) (hδ : 0 < δ)
    (hℓ : ∀ p₁ p₂ y : F, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * ‖p₁ - p₂‖)
    (hmodel : ∀ (u v : Parameters p) (z : Z),
      ‖model u z - model v z‖ ≤ transformerStackLip L c L_param * ‖u - v‖) :
    ∃ models : Finset (Parameters p),
      (∀ g ∈ models, g ∈ trajectoryBall p rad) ∧
      models.card ≤ ballCoverCard rad δ p ∧
      ∀ u ∈ trajectoryBall p rad, ∃ g ∈ models, ∀ z,
        |transformerParamLoss model yOf ℓ u z - transformerParamLoss model yOf ℓ g z| ≤
          (L_ℓ * transformerStackLip L c L_param) * δ := by
  obtain ⟨models, hmodels, hcard, hnet⟩ := euclideanBall_net (d := p) hrad hδ
  refine ⟨models, hmodels, hcard, ?_⟩
  intro u hu
  obtain ⟨g, hg, hdist⟩ := hnet u hu
  refine ⟨g, hg, fun z => ?_⟩
  have hlip := transformerParamLoss_lipschitz L model yOf ℓ c L_param hLℓ hℓ hmodel u g z
  exact hlip.trans
    (mul_le_mul_of_nonneg_left hdist (transformerLossLipConst_nonneg L c L_param hLℓ hc hL_param))

omit [NormedSpace ℝ F] in
/-- **Uniform Generalization Tail Bound for `L`-Layer Transformers on `Objects.BatchSetup`**:
Over an IID sample `dat ~ s.sampling` for any `BatchSetup X Y F (Parameters p) U n` with
`[0, 1]`-bounded output-Lipschitz loss and `transformerStackLip`-Lipschitz model, every parameter
vector `u ∈ trajectoryBall p rad` simultaneously has empirical risk within
`ε + 2 * (L_ℓ * transformerStackLip L c L_param * δ)` of `realRisk s u` outside an event of
probability at most `2 * (ballCoverCard rad δ p : ℝ) * Real.exp (-2 * n * ε ^ 2)`. -/
theorem transformer_batchSetup_uniform_deviation_tail
    {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {p n : ℕ} (L : ℕ)
    (s : BatchSetup X Y F (Parameters p) U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    {L_ℓ rad δ ε : ℝ} (c L_param : Fin L → ℝ)
    (hLℓ : 0 ≤ L_ℓ) (hc : ∀ t, 0 ≤ c t) (hL_param : ∀ t, 0 ≤ L_param t)
    (hrad : 0 ≤ rad) (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε)
    (hℓ : ∀ (o₁ o₂ : F) (y : Y),
      |(s.loss o₁ y).toReal - (s.loss o₂ y).toReal| ≤ L_ℓ * ‖o₁ - o₂‖)
    (hmodel : ∀ (u v : Parameters p) (x : X),
      ‖s.model u x - s.model v x‖ ≤ transformerStackLip L c L_param * ‖u - v‖)
    (hmeas : ∀ u ∈ trajectoryBall p rad, Measurable (pointLossReal s u)) :
    s.sampling {dat | ∃ u ∈ trajectoryBall p rad,
        ε + 2 * ((L_ℓ * transformerStackLip L c L_param) * δ) <
          |realEmpRisk s dat u - realRisk s u|} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard rad δ p : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hlip : ∀ (u v : Parameters p), ‖u‖ ≤ rad → ‖v‖ ≤ rad → ∀ z : X × Y,
      |pointLossReal s u z - pointLossReal s v z| ≤
        (L_ℓ * transformerStackLip L c L_param) * ‖u - v‖ := by
    intro u v _ _ z
    change |(s.loss (s.model u z.1) z.2).toReal - (s.loss (s.model v z.1) z.2).toReal| ≤ _
    calc
      |(s.loss (s.model u z.1) z.2).toReal - (s.loss (s.model v z.1) z.2).toReal|
          ≤ L_ℓ * ‖s.model u z.1 - s.model v z.1‖ := hℓ (s.model u z.1) (s.model v z.1) z.2
      _ ≤ L_ℓ * (transformerStackLip L c L_param * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (hmodel u v z.1) hLℓ
      _ = (L_ℓ * transformerStackLip L c L_param) * ‖u - v‖ := by ring
  exact euclideanBall_uniform_deviation_tail s hIID hloss hrad hδ
    (transformerLossLipConst_nonneg L c L_param hLℓ hc hL_param) hmeas hlip hn hε

omit [NormedSpace ℝ F] in
/-- **Excess Population Risk Tail Bound for Approximate ERM Transformer Learners on `Objects.BatchSetup`**:
Any learner `learner : (Fin n → X × Y) → Parameters p` returning an `η_opt`-approximate ERM inside
`trajectoryBall p rad` satisfies an oracle excess population risk tail bound with failure
probability at most `2 * (ballCoverCard rad δ p : ℝ) * Real.exp (-2 * n * ε ^ 2)`. -/
theorem transformer_batchSetup_approx_erm_excess_risk_tail
    {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {p n : ℕ} (L : ℕ)
    (s : BatchSetup X Y F (Parameters p) U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    {L_ℓ rad δ ε η_opt : ℝ} (c L_param : Fin L → ℝ)
    (hLℓ : 0 ≤ L_ℓ) (hc : ∀ t, 0 ≤ c t) (hL_param : ∀ t, 0 ≤ L_param t)
    (hrad : 0 ≤ rad) (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε)
    (hℓ : ∀ (o₁ o₂ : F) (y : Y),
      |(s.loss o₁ y).toReal - (s.loss o₂ y).toReal| ≤ L_ℓ * ‖o₁ - o₂‖)
    (hmodel : ∀ (u v : Parameters p) (x : X),
      ‖s.model u x - s.model v x‖ ≤ transformerStackLip L c L_param * ‖u - v‖)
    (hmeas : ∀ u ∈ trajectoryBall p rad, Measurable (pointLossReal s u))
    (learner : (Fin n → X × Y) → Parameters p)
    (htrain : ∀ dat, StatLean.StatisticalLearning.IsApproxERM
      (trajectoryBall p rad) (pointLossReal s) dat η_opt (learner dat)) :
    s.sampling {dat | ∃ u ∈ trajectoryBall p rad,
        realRisk s u + 2 * ε + 4 * ((L_ℓ * transformerStackLip L c L_param) * δ) + η_opt <
          realRisk s (learner dat)} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard rad δ p : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hlip : ∀ (u v : Parameters p), ‖u‖ ≤ rad → ‖v‖ ≤ rad → ∀ z : X × Y,
      |pointLossReal s u z - pointLossReal s v z| ≤
        (L_ℓ * transformerStackLip L c L_param) * ‖u - v‖ := by
    intro u v _ _ z
    change |(s.loss (s.model u z.1) z.2).toReal - (s.loss (s.model v z.1) z.2).toReal| ≤ _
    calc
      |(s.loss (s.model u z.1) z.2).toReal - (s.loss (s.model v z.1) z.2).toReal|
          ≤ L_ℓ * ‖s.model u z.1 - s.model v z.1‖ := hℓ (s.model u z.1) (s.model v z.1) z.2
      _ ≤ L_ℓ * (transformerStackLip L c L_param * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (hmodel u v z.1) hLℓ
      _ = (L_ℓ * transformerStackLip L c L_param) * ‖u - v‖ := by ring
  obtain ⟨models, hmodels, hcard, hcover⟩ := euclideanBall_loss_cover s hrad hδ
    (transformerLossLipConst_nonneg L c L_param hLℓ hc hL_param) hlip
  have htail := approx_learner_tail s hIID hloss (trajectoryBall p rad) models hmodels hmeas
    ((L_ℓ * transformerStackLip L c L_param) * δ) ε η_opt hcover learner htrain hn hε
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard_real : (models.card : ℝ) ≤ (ballCoverCard rad δ p : ℝ) := by exact_mod_cast hcard
  have hexp : 0 ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := Real.exp_nonneg _
  nlinarith

omit [NormedSpace ℝ F] in
/-- **Depth-Independent Uniform Generalization for `DepthScaledResidual` Transformers on
`Objects.BatchSetup`**:
when `s.model u x = residualRollout (branch u) (xOf x)` satisfies
`Assumptions.Learner.Architecture.DepthScaledResidual L c₀ (branch u)` for every `u` in
`trajectoryBall p rad` with `L₀ / L` per-layer parameter sensitivity, the uniform deviation
discretization error `2 * (L_ℓ * (L₀ * exp c₀) * δ)` is completely independent of depth `L`! -/
theorem transformer_depthScaled_batchSetup_uniform_deviation_tail
    {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {p n L : ℕ} (hL : 0 < L)
    (s : BatchSetup X Y F (Parameters p) U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (branch : Parameters p → Fin L → F → F) (xOf : X → F)
    (hmodel_eq : ∀ u x, s.model u x = residualRollout (branch u) (xOf x))
    (c₀ : ℝ≥0) {L₀ L_ℓ rad δ ε : ℝ}
    (hL0 : 0 ≤ L₀) (hLℓ : 0 ≤ L_ℓ) (hrad : 0 ≤ rad) (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε)
    (hres : ∀ u ∈ trajectoryBall p rad, DepthScaledResidual L c₀ (branch u))
    (hParam : ∀ u ∈ trajectoryBall p rad, ∀ v ∈ trajectoryBall p rad,
      ∀ (t : Fin L) (y : F), ‖branch u t y - branch v t y‖ ≤ (L₀ / (L : ℝ)) * ‖u - v‖)
    (hℓ : ∀ (o₁ o₂ : F) (y : Y),
      |(s.loss o₁ y).toReal - (s.loss o₂ y).toReal| ≤ L_ℓ * ‖o₁ - o₂‖)
    (hmeas : ∀ u ∈ trajectoryBall p rad, Measurable (pointLossReal s u)) :
    s.sampling {dat | ∃ u ∈ trajectoryBall p rad,
        ε + 2 * ((L_ℓ * (L₀ * Real.exp (c₀ : ℝ))) * δ) <
          |realEmpRisk s dat u - realRisk s u|} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard rad δ p : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hlip : ∀ (u v : Parameters p), ‖u‖ ≤ rad → ‖v‖ ≤ rad → ∀ z : X × Y,
      |pointLossReal s u z - pointLossReal s v z| ≤
        (L_ℓ * (L₀ * Real.exp (c₀ : ℝ))) * ‖u - v‖ := by
    intro u v hu hv z
    change |(s.loss (s.model u z.1) z.2).toReal - (s.loss (s.model v z.1) z.2).toReal| ≤ _
    have hpert := (transformer_depthScaledResidual_param_perturbation_le hL branch c₀ hL0 u v
      (hres u hu) (hParam u hu v hv) (xOf z.1)).2
    rw [hmodel_eq u z.1, hmodel_eq v z.1]
    calc
      |(s.loss (residualRollout (branch u) (xOf z.1)) z.2).toReal -
          (s.loss (residualRollout (branch v) (xOf z.1)) z.2).toReal|
          ≤ L_ℓ * ‖residualRollout (branch u) (xOf z.1) -
              residualRollout (branch v) (xOf z.1)‖ := hℓ _ _ z.2
      _ ≤ L_ℓ * (L₀ * Real.exp (c₀ : ℝ) * ‖u - v‖) := mul_le_mul_of_nonneg_left hpert hLℓ
      _ = (L_ℓ * (L₀ * Real.exp (c₀ : ℝ))) * ‖u - v‖ := by ring
  exact euclideanBall_uniform_deviation_tail s hIID hloss hrad hδ
    (mul_nonneg hLℓ (mul_nonneg hL0 (Real.exp_nonneg _))) hmeas hlip hn hε

/-! ## 3. End-to-End In-Context Learning (ICL) Excess Population Risk on `World.FewShotQKV` -/

/-- End-to-end In-Context Learning (ICL) population risk bound combining:
- `2 * R_oracle`: twice the ideal context-oracle population risk,
- `2 * (((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * Δ_g)) ^ 2`: exponentially decaying
  in-context retrieval error after `T` score/query alignment steps, and
- `ε_gen`: empirical-to-population generalization / estimation penalty. -/
def iclTotalRiskBound (R_oracle : ℝ) (n : ℕ) (D_V γ₀ η Δ_g : ℝ) (T : ℕ) (ε_gen : ℝ) : ℝ :=
  2 * R_oracle + 2 * (((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * Δ_g)) ^ 2 + ε_gen

/-- **End-to-End In-Context Learning Excess Population Risk Bound
(`icl_end_to_end_excess_risk_bound`)**:
If a deployed predictor `loss_deployed : Z → ℝ` has population risk within `ε_gen` of the `T`-step
in-context attention retriever, and the oracle retriever has population MSE at most `R_oracle`,
then under the ICL margin-growth conditions of `InContextRetrieval.icl_population_risk_bound`,
`P.risk loss_deployed ≤ iclTotalRiskBound R_oracle n D_V γ₀ η Δ_g T ε_gen`. -/
theorem icl_end_to_end_excess_risk_bound {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Population Z)
    (R_oracle η γ₀ Δ_g D_V ε_gen : ℝ)
    (scores₀ : Z → Fin n → ℝ)
    (g_seq : Z → ℕ → Fin n → ℝ)
    (mask : Z → Tensor Bool [n])
    (values : Z → Fin n → E)
    (i_star : Z → Fin n)
    (label : Z → E)
    (loss_deployed : Z → ℝ)
    (T : ℕ)
    (hη : 0 ≤ η)
    (hD_nonneg : 0 ≤ D_V)
    (hmeas_icl : AEStronglyMeasurable
      (fun z =>
        ‖Attention.rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
          (mask z) (values z) - label z‖ ^ 2)
      P.law)
    (hint_oracle : P.IntegrableLoss
      (fun z => ‖values z (i_star z) - label z‖ ^ 2))
    (hR_oracle : P.risk (fun z => ‖values z (i_star z) - label z‖ ^ 2) ≤ R_oracle)
    (hae : ∀ᵐ z ∂P.law,
      (mask z).getScalar (i_star z) = true ∧
      (∀ j : Fin n, (mask z).getScalar j = true → j ≠ i_star z →
        scores₀ z j ≤ scores₀ z (i_star z) - γ₀) ∧
      (∀ (t : ℕ) (j : Fin n), (mask z).getScalar j = true → j ≠ i_star z →
        g_seq z t j ≤ g_seq z t (i_star z) - Δ_g) ∧
      (∀ j : Fin n, (mask z).getScalar j = true →
        ‖values z j - values z (i_star z)‖ ≤ D_V))
    (hgen : P.risk loss_deployed ≤
      P.risk (fun z =>
        ‖Attention.rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
          (mask z) (values z) - label z‖ ^ 2) + ε_gen) :
    P.IntegrableLoss
      (fun z =>
        ‖Attention.rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
          (mask z) (values z) - label z‖ ^ 2) ∧
    P.risk loss_deployed ≤ iclTotalRiskBound R_oracle n D_V γ₀ η Δ_g T ε_gen := by
  obtain ⟨hint_icl, hrisk_icl⟩ :=
    icl_population_risk_bound P η γ₀ Δ_g D_V scores₀ g_seq mask values i_star label T
      hη hD_nonneg hmeas_icl hint_oracle hae
  refine ⟨hint_icl, ?_⟩
  unfold iclTotalRiskBound
  linarith

private lemma retrieval_exp_sq_le {ctxLen : ℕ} {valDiam initMargin stepSize gradMargin targetErr : ℝ}
    (numSteps : ℕ)
    (hn : 0 < (ctxLen : ℝ) - 1) (hD_pos : 0 < valDiam) (hε_ret : 0 < targetErr)
    (hT : (numSteps : ℝ) * stepSize * gradMargin ≥
      Real.log (((ctxLen : ℝ) - 1) * valDiam / targetErr) - initMargin) :
    2 * (((ctxLen : ℝ) - 1) * valDiam *
      Real.exp (-initMargin - (numSteps : ℝ) * stepSize * gradMargin)) ^ 2 ≤
      2 * targetErr ^ 2 := by
  have hC_pos : 0 < ((ctxLen : ℝ) - 1) * valDiam := mul_pos hn hD_pos
  have hratio_pos : 0 < ((ctxLen : ℝ) - 1) * valDiam / targetErr := div_pos hC_pos hε_ret
  have hlog_le : -initMargin - (numSteps : ℝ) * stepSize * gradMargin ≤
      -Real.log (((ctxLen : ℝ) - 1) * valDiam / targetErr) := by linarith
  have hexp_le :
      Real.exp (-initMargin - (numSteps : ℝ) * stepSize * gradMargin) ≤
        Real.exp (-Real.log (((ctxLen : ℝ) - 1) * valDiam / targetErr)) :=
    Real.exp_le_exp.mpr hlog_le
  have hexp_inv :
      Real.exp (-Real.log (((ctxLen : ℝ) - 1) * valDiam / targetErr)) =
        targetErr / (((ctxLen : ℝ) - 1) * valDiam) := by
    rw [Real.exp_neg, Real.exp_log hratio_pos, inv_div]
  rw [hexp_inv] at hexp_le
  have hterm_le :
      ((ctxLen : ℝ) - 1) * valDiam *
        Real.exp (-initMargin - (numSteps : ℝ) * stepSize * gradMargin) ≤ targetErr := by
    calc
      ((ctxLen : ℝ) - 1) * valDiam *
          Real.exp (-initMargin - (numSteps : ℝ) * stepSize * gradMargin) ≤
          ((ctxLen : ℝ) - 1) * valDiam * (targetErr / (((ctxLen : ℝ) - 1) * valDiam)) :=
        mul_le_mul_of_nonneg_left hexp_le hC_pos.le
      _ = targetErr := mul_div_cancel₀ targetErr (ne_of_gt hC_pos)
  have hterm_nonneg : 0 ≤ ((ctxLen : ℝ) - 1) * valDiam *
      Real.exp (-initMargin - (numSteps : ℝ) * stepSize * gradMargin) :=
    mul_nonneg hC_pos.le (Real.exp_nonneg _)
  have hsq_le :
      (((ctxLen : ℝ) - 1) * valDiam *
        Real.exp (-initMargin - (numSteps : ℝ) * stepSize * gradMargin)) ^ 2 ≤
        targetErr ^ 2 := by
    nlinarith [mul_self_le_mul_self hterm_nonneg hterm_le]
  linarith

/-- **Monotonicity of End-to-End ICL Risk Bound in Alignment Steps (`icl_end_to_end_monotone_in_steps`)**:
when `1 ≤ n`, `0 ≤ D_V`, `0 ≤ η`, and `0 ≤ Δ_g`, increasing the in-context alignment horizon
`T₁ ≤ T₂` monotonically improves the end-to-end population risk bound on `P : Population Z`. -/
theorem icl_end_to_end_monotone_in_steps {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Population Z)
    (R_oracle η γ₀ Δ_g D_V ε_gen : ℝ)
    (scores₀ : Z → Fin n → ℝ) (g_seq : Z → ℕ → Fin n → ℝ)
    (mask : Z → Tensor Bool [n]) (values : Z → Fin n → E)
    (i_star : Z → Fin n) (label : Z → E) (loss_deployed : Z → ℝ)
    {T₁ T₂ : ℕ} (hn : 1 ≤ n) (hD_V : 0 ≤ D_V) (hη : 0 ≤ η) (hΔ_g : 0 ≤ Δ_g) (hT : T₁ ≤ T₂)
    (hmeas_icl : AEStronglyMeasurable
      (fun z =>
        ‖Attention.rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T₂))
          (mask z) (values z) - label z‖ ^ 2)
      P.law)
    (hint_oracle : P.IntegrableLoss (fun z => ‖values z (i_star z) - label z‖ ^ 2))
    (hR_oracle : P.risk (fun z => ‖values z (i_star z) - label z‖ ^ 2) ≤ R_oracle)
    (hae : ∀ᵐ z ∂P.law,
      (mask z).getScalar (i_star z) = true ∧
      (∀ j : Fin n, (mask z).getScalar j = true → j ≠ i_star z →
        scores₀ z j ≤ scores₀ z (i_star z) - γ₀) ∧
      (∀ (t : ℕ) (j : Fin n), (mask z).getScalar j = true → j ≠ i_star z →
        g_seq z t j ≤ g_seq z t (i_star z) - Δ_g) ∧
      (∀ j : Fin n, (mask z).getScalar j = true →
        ‖values z j - values z (i_star z)‖ ≤ D_V))
    (hgen : P.risk loss_deployed ≤
      P.risk (fun z =>
        ‖Attention.rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T₂))
          (mask z) (values z) - label z‖ ^ 2) + ε_gen) :
    P.risk loss_deployed ≤ iclTotalRiskBound R_oracle n D_V γ₀ η Δ_g T₂ ε_gen ∧
    iclTotalRiskBound R_oracle n D_V γ₀ η Δ_g T₂ ε_gen ≤
      iclTotalRiskBound R_oracle n D_V γ₀ η Δ_g T₁ ε_gen := by
  refine ⟨(icl_end_to_end_excess_risk_bound P R_oracle η γ₀ Δ_g D_V ε_gen scores₀ g_seq
    mask values i_star label loss_deployed T₂ hη hD_V hmeas_icl hint_oracle hR_oracle hae hgen).2, ?_⟩
  unfold iclTotalRiskBound
  have hn_nonneg : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hC_nonneg : 0 ≤ ((n : ℝ) - 1) * D_V := mul_nonneg hn_nonneg hD_V
  have hT_real : (T₁ : ℝ) ≤ (T₂ : ℝ) := by exact_mod_cast hT
  have hstep_le : (T₁ : ℝ) * (η * Δ_g) ≤ (T₂ : ℝ) * (η * Δ_g) :=
    mul_le_mul_of_nonneg_right hT_real (mul_nonneg hη hΔ_g)
  have hexp_le :
      Real.exp (-γ₀ - (T₂ : ℝ) * η * Δ_g) ≤ Real.exp (-γ₀ - (T₁ : ℝ) * η * Δ_g) :=
    Real.exp_le_exp.mpr (by linarith)
  have hterm_le :
      ((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T₂ : ℝ) * η * Δ_g) ≤
        ((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T₁ : ℝ) * η * Δ_g) :=
    mul_le_mul_of_nonneg_left hexp_le hC_nonneg
  have hterm2_nonneg : 0 ≤ ((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T₂ : ℝ) * η * Δ_g) :=
    mul_nonneg hC_nonneg (Real.exp_nonneg _)
  have hsq_le :
      (((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T₂ : ℝ) * η * Δ_g)) ^ 2 ≤
        (((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T₁ : ℝ) * η * Δ_g)) ^ 2 := by
    nlinarith [mul_self_le_mul_self hterm2_nonneg hterm_le]
  linarith

/-- **Explicit Target-Accuracy Step Threshold for End-to-End ICL Risk
(`icl_end_to_end_target_accuracy`)**:
once `(T : ℝ) * η * Δ_g ≥ Real.log (((n : ℝ) - 1) * D_V / ε_ret) - γ₀`, the deployed predictor's
population risk on `P : Population Z` is certified at most `2 * R_oracle + 2 * ε_ret ^ 2 + ε_gen`. -/
theorem icl_end_to_end_target_accuracy {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Population Z)
    (R_oracle η γ₀ Δ_g D_V ε_ret ε_gen : ℝ)
    (scores₀ : Z → Fin n → ℝ) (g_seq : Z → ℕ → Fin n → ℝ)
    (mask : Z → Tensor Bool [n]) (values : Z → Fin n → E)
    (i_star : Z → Fin n) (label : Z → E) (loss_deployed : Z → ℝ)
    (T : ℕ) (hη : 0 ≤ η) (hn : 0 < (n : ℝ) - 1) (hD_pos : 0 < D_V) (hε_ret : 0 < ε_ret)
    (hT : (T : ℝ) * η * Δ_g ≥ Real.log (((n : ℝ) - 1) * D_V / ε_ret) - γ₀)
    (hmeas_icl : AEStronglyMeasurable
      (fun z =>
        ‖Attention.rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
          (mask z) (values z) - label z‖ ^ 2)
      P.law)
    (hint_oracle : P.IntegrableLoss (fun z => ‖values z (i_star z) - label z‖ ^ 2))
    (hR_oracle : P.risk (fun z => ‖values z (i_star z) - label z‖ ^ 2) ≤ R_oracle)
    (hae : ∀ᵐ z ∂P.law,
      (mask z).getScalar (i_star z) = true ∧
      (∀ j : Fin n, (mask z).getScalar j = true → j ≠ i_star z →
        scores₀ z j ≤ scores₀ z (i_star z) - γ₀) ∧
      (∀ (t : ℕ) (j : Fin n), (mask z).getScalar j = true → j ≠ i_star z →
        g_seq z t j ≤ g_seq z t (i_star z) - Δ_g) ∧
      (∀ j : Fin n, (mask z).getScalar j = true →
        ‖values z j - values z (i_star z)‖ ≤ D_V))
    (hgen : P.risk loss_deployed ≤
      P.risk (fun z =>
        ‖Attention.rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
          (mask z) (values z) - label z‖ ^ 2) + ε_gen) :
    P.risk loss_deployed ≤ 2 * R_oracle + 2 * ε_ret ^ 2 + ε_gen := by
  have hbase := (icl_end_to_end_excess_risk_bound P R_oracle η γ₀ Δ_g D_V ε_gen scores₀ g_seq
    mask values i_star label loss_deployed T hη hD_pos.le hmeas_icl hint_oracle hR_oracle hae hgen).2
  have hret := retrieval_exp_sq_le T hn hD_pos hε_ret hT
  unfold iclTotalRiskBound at hbase
  linarith

/-- **Canonical `Objects.Protocol.World.FewShotQKV` End-to-End `ennRisk` Bound**:
combines `InContextRetrieval.fewShotQKV_setup_ennRisk_bound` for a `T`-step bilinear few-shot QKV
retriever `θ_icl` with an empirical-to-population generalization slack `ε_gen : ℝ≥0∞` for a
deployed parameter `θ_dep` on the SAME `Objects.Setup` over `w.toWorld`. -/
theorem fewShotQKV_end_to_end_ennRisk_bound
    [MeasurableSpace E] {Θ U Tm D : Type*} [Zero Tm]
    [MeasurableSpace U] [MeasurableSpace D] {d_k n : ℕ}
    (w : World.FewShotQKV (Fin d_k → ℝ) E (Fin d_k → ℝ) E n)
    [IsProbabilityMeasure w.promptLaw] [IsMarkovKernel w.targetKernel]
    (s : Setup (FewShotPrompt E d_k n) E E Θ U Tm D)
    (hworld : s.world = w.toWorld)
    (hloss : ∀ o y, s.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal))
    (cScale η γ₀ Δ_K D_V : ℝ) (R_oracle ε_gen : ℝ≥0∞)
    (i_star : FewShotPrompt E d_k n → Fin n)
    (T : ℕ) (θ_icl θ_dep : Θ)
    (hmodel : s.model θ_icl = fewShotBilinearModel cScale η i_star T)
    (hscale : 0 ≤ cScale) (hη : 0 ≤ η) (hD_nonneg : 0 ≤ D_V)
    (hmeas_oracle : AEMeasurable
      (fun z : FewShotPrompt E d_k n × E =>
        ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2)) (dataLaw s))
    (hR_oracle : (∫⁻ z : FewShotPrompt E d_k n × E,
        ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2) ∂(dataLaw s)) ≤ R_oracle)
    (hae : ∀ᵐ z ∂(dataLaw s),
      z.1.2.2.1 (i_star z.1) = true ∧
      (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ i_star z.1 →
        bilinearScore cScale z.1.2.2.2 z.1.1 j ≤
          bilinearScore cScale z.1.2.2.2 z.1.1 (i_star z.1) - γ₀) ∧
      (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ i_star z.1 →
        ∑ l : Fin d_k, z.1.1 (i_star z.1) l * (z.1.1 (i_star z.1) l - z.1.1 j l) ≥ Δ_K) ∧
      (∀ j : Fin n, z.1.2.2.1 j = true →
        ‖z.1.2.1 j - z.1.2.1 (i_star z.1)‖ ≤ D_V))
    (hgen : ennRisk s θ_dep ≤ ennRisk s θ_icl + ε_gen) :
    ennRisk s θ_dep ≤
      2 * R_oracle +
        ENNReal.ofReal
          (2 * (((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * (cScale * Δ_K))) ^ 2) +
        ε_gen := by
  have hicl := fewShotQKV_setup_ennRisk_bound w s hworld hloss cScale η γ₀ Δ_K D_V
    i_star T θ_icl hmodel hscale hη hD_nonneg hmeas_oracle hae
  have h1 : ennRisk s θ_icl ≤ 2 * R_oracle +
      ENNReal.ofReal
        (2 * (((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * (cScale * Δ_K))) ^ 2) :=
    hicl.trans (add_le_add (mul_le_mul_right hR_oracle 2) le_rfl)
  exact hgen.trans (add_le_add h1 le_rfl)

/-- **Target-Accuracy End-to-End `World.FewShotQKV` `ennRisk` Bound**:
once the bilinear query-alignment horizon satisfies
`T * η * (cScale * Δ_K) ≥ log (((n - 1) * D_V) / ε_ret) - γ₀`, the deployed model's `ennRisk`
on `w.toWorld` is certified at most `2 * R_oracle + ENNReal.ofReal (2 * ε_ret ^ 2) + ε_gen`. -/
theorem fewShotQKV_end_to_end_target_accuracy
    [MeasurableSpace E] {Θ U Tm D : Type*} [Zero Tm]
    [MeasurableSpace U] [MeasurableSpace D] {d_k n : ℕ}
    (w : World.FewShotQKV (Fin d_k → ℝ) E (Fin d_k → ℝ) E n)
    [IsProbabilityMeasure w.promptLaw] [IsMarkovKernel w.targetKernel]
    (s : Setup (FewShotPrompt E d_k n) E E Θ U Tm D)
    (hworld : s.world = w.toWorld)
    (hloss : ∀ o y, s.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal))
    (cScale η γ₀ Δ_K D_V ε_ret : ℝ) (R_oracle ε_gen : ℝ≥0∞)
    (i_star : FewShotPrompt E d_k n → Fin n)
    (T : ℕ) (θ_icl θ_dep : Θ)
    (hmodel : s.model θ_icl = fewShotBilinearModel cScale η i_star T)
    (hscale : 0 ≤ cScale) (hη : 0 ≤ η)
    (hn : 0 < (n : ℝ) - 1) (hD_pos : 0 < D_V) (hε_ret : 0 < ε_ret)
    (hT : (T : ℝ) * η * (cScale * Δ_K) ≥ Real.log (((n : ℝ) - 1) * D_V / ε_ret) - γ₀)
    (hmeas_oracle : AEMeasurable
      (fun z : FewShotPrompt E d_k n × E =>
        ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2)) (dataLaw s))
    (hR_oracle : (∫⁻ z : FewShotPrompt E d_k n × E,
        ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2) ∂(dataLaw s)) ≤ R_oracle)
    (hae : ∀ᵐ z ∂(dataLaw s),
      z.1.2.2.1 (i_star z.1) = true ∧
      (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ i_star z.1 →
        bilinearScore cScale z.1.2.2.2 z.1.1 j ≤
          bilinearScore cScale z.1.2.2.2 z.1.1 (i_star z.1) - γ₀) ∧
      (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ i_star z.1 →
        ∑ l : Fin d_k, z.1.1 (i_star z.1) l * (z.1.1 (i_star z.1) l - z.1.1 j l) ≥ Δ_K) ∧
      (∀ j : Fin n, z.1.2.2.1 j = true →
        ‖z.1.2.1 j - z.1.2.1 (i_star z.1)‖ ≤ D_V))
    (hgen : ennRisk s θ_dep ≤ ennRisk s θ_icl + ε_gen) :
    ennRisk s θ_dep ≤ 2 * R_oracle + ENNReal.ofReal (2 * ε_ret ^ 2) + ε_gen := by
  have hbase := fewShotQKV_end_to_end_ennRisk_bound w s hworld hloss cScale η γ₀ Δ_K D_V
    R_oracle ε_gen i_star T θ_icl θ_dep hmodel hscale hη hD_pos.le hmeas_oracle hR_oracle hae hgen
  have hret := retrieval_exp_sq_le T hn hD_pos hε_ret hT
  exact hbase.trans (add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hret)) le_rfl)

/-! ## 4. Mechanistic Interpretability & Safety Alignment via `SafetyProbe` & `SafeInterventionTradeoff` -/

/-- **Safety-Alignment Circuit Intervention Tradeoff Bound (`safety_intervention_tradeoff_bound`)**
grounded onto `Objects.Derived.SafetyProbe F`:
if a circuit/steering intervention replaces `branch₁ z` with `branch₂ z` under layerwise edit
budget `‖branch₁ z t y - branch₂ z t y‖ ≤ ε_edit t` so that almost surely under `P.law` the
intervened rollout satisfies `probe.IsSafe (residualRollout (branch₂ z) (xOf z))`, then:
1. The safety-intervened model has integrable squared-error loss on the benign task `label`,
2. Its benign population MSE is at most
   `2 * P.risk (clean) + 2 * (residualPerturbationEnvelope L c ε_edit) ^ 2`, and
3. Almost surely under `P.law`, `probe.IsSafe (residualRollout (branch₂ z) (xOf z))`. -/
theorem safety_intervention_tradeoff_bound {Z : Type*} [MeasurableSpace Z] (L : ℕ)
    (P : Population Z)
    (probe : SafetyProbe F)
    (branch₁ branch₂ : Z → Fin L → F → F)
    (xOf label : Z → F)
    (c : Fin L → NNReal)
    (ε_edit : Fin L → ℝ)
    (hε_nonneg : ∀ t, 0 ≤ ε_edit t)
    (hLip : ∀ (z : Z) (t : Fin L), LipschitzWith (c t) (branch₁ z t))
    (hEdit : ∀ (z : Z) (t : Fin L) (y : F),
      ‖branch₁ z t y - branch₂ z t y‖ ≤ ε_edit t)
    (hmeas_intervened : AEStronglyMeasurable
      (fun z => ‖residualRollout (branch₂ z) (xOf z) - label z‖ ^ 2)
      P.law)
    (hint_clean : P.IntegrableLoss
      (fun z => ‖residualRollout (branch₁ z) (xOf z) - label z‖ ^ 2))
    (hsafe : ∀ᵐ z ∂P.law, probe.IsSafe (residualRollout (branch₂ z) (xOf z))) :
    P.IntegrableLoss
      (fun z => ‖residualRollout (branch₂ z) (xOf z) - label z‖ ^ 2) ∧
    P.risk (fun z => ‖residualRollout (branch₂ z) (xOf z) - label z‖ ^ 2) ≤
      2 * P.risk (fun z => ‖residualRollout (branch₁ z) (xOf z) - label z‖ ^ 2) +
        2 * (residualPerturbationEnvelope L (fun t => (c t : ℝ)) ε_edit) ^ 2 ∧
    (∀ᵐ z ∂P.law, probe.IsSafe (residualRollout (branch₂ z) (xOf z))) := by
  let δ := residualPerturbationEnvelope L (fun t => (c t : ℝ)) ε_edit
  have hδ_nonneg : 0 ≤ δ :=
    residualPerturbationEnvelope_nonneg L (fun t => (c t : ℝ)) ε_edit
      (fun t => (c t).coe_nonneg) hε_nonneg
  let lossClean : Z → ℝ := fun z => ‖residualRollout (branch₁ z) (xOf z) - label z‖ ^ 2
  let lossIntervened : Z → ℝ := fun z => ‖residualRollout (branch₂ z) (xOf z) - label z‖ ^ 2
  let envelope : Z → ℝ := fun z => 2 * lossClean z + 2 * δ ^ 2
  have hconst : Integrable (fun _ : Z => 2 * δ ^ 2) P.law := integrable_const _
  have henv_int : Integrable envelope P.law := (hint_clean.const_mul 2).add hconst
  have hae_bound : ∀ᵐ z ∂P.law, 0 ≤ lossIntervened z ∧ lossIntervened z ≤ envelope z :=
    Filter.Eventually.of_forall fun z => by
      refine ⟨sq_nonneg _, ?_⟩
      have hdiff :
          ‖residualRollout (branch₂ z) (xOf z) - residualRollout (branch₁ z) (xOf z)‖ ≤ δ := by
        rw [norm_sub_rev, ← residualTrajectory_eq_residualRollout,
          ← residualTrajectory_eq_residualRollout]
        exact multilayer_residual_perturbation L (branch₁ z) (branch₂ z) c ε_edit
          (hLip z) (hEdit z) (xOf z)
      exact PredictionGap.sq_norm_le_double
        (residualRollout (branch₂ z) (xOf z))
        (residualRollout (branch₁ z) (xOf z))
        (label z)
        hδ_nonneg
        hdiff
  obtain ⟨hi_int, hle⟩ :=
    risk_le_envelope P lossIntervened envelope hmeas_intervened henv_int hae_bound
  refine ⟨hi_int, ?_, hsafe⟩
  unfold Population.risk at hle ⊢
  rw [integral_add (hint_clean.const_mul 2) hconst, integral_const_mul, integral_const] at hle
  have hprob : P.law.real Set.univ = 1 := by simp
  rw [hprob, one_smul] at hle
  exact hle

/-- **Canonical `Problems.SafeInterventionTradeoff` Inhabitation for `L`-Layer Circuit Intervention**:
certifies the exact `ℝ≥0∞` multi-objective guarantee `Problems.SafeInterventionTradeoff` over any
probability data law `μ : Measure (X × F)` with squared-norm loss `ENNReal.ofReal ‖o - y‖²`. -/
theorem safety_intervention_safeTradeoff_enn {X : Type*} [MeasurableSpace X] [MeasurableSpace F]
    (L : ℕ) (μ : Measure (X × F)) [IsProbabilityMeasure μ]
    (probe : SafetyProbe F)
    (branch₁ branch₂ : X → Fin L → F → F)
    (xOf : X → F)
    (c : Fin L → NNReal) (ε_edit : Fin L → ℝ)
    (hε_nonneg : ∀ t, 0 ≤ ε_edit t)
    (hLip : ∀ (x : X) (t : Fin L), LipschitzWith (c t) (branch₁ x t))
    (hEdit : ∀ (x : X) (t : Fin L) (y : F), ‖branch₁ x t y - branch₂ x t y‖ ≤ ε_edit t)
    (hmeas_clean : AEMeasurable
      (fun z : X × F => ENNReal.ofReal (‖residualRollout (branch₁ z.1) (xOf z.1) - z.2‖ ^ 2)) μ)
    (hsafe : ∀ᵐ z ∂μ, probe.IsSafe (residualRollout (branch₂ z.1) (xOf z.1))) :
    SafeInterventionTradeoff μ
      (fun o y => ENNReal.ofReal (‖o - y‖ ^ 2))
      (fun x => residualRollout (branch₁ x) (xOf x))
      (fun x => residualRollout (branch₂ x) (xOf x))
      (fun x => residualRollout (branch₂ x) (xOf x))
      probe
      2
      (ENNReal.ofReal (2 * (residualPerturbationEnvelope L (fun t => (c t : ℝ)) ε_edit) ^ 2)) := by
  let δ := residualPerturbationEnvelope L (fun t => (c t : ℝ)) ε_edit
  have hδ_nonneg : 0 ≤ δ :=
    residualPerturbationEnvelope_nonneg L (fun t => (c t : ℝ)) ε_edit
      (fun t => (c t).coe_nonneg) hε_nonneg
  refine ⟨?_, hsafe⟩
  have hpt : ∀ z : X × F,
      ENNReal.ofReal (‖residualRollout (branch₂ z.1) (xOf z.1) - z.2‖ ^ 2) ≤
        2 * ENNReal.ofReal (‖residualRollout (branch₁ z.1) (xOf z.1) - z.2‖ ^ 2) +
          ENNReal.ofReal (2 * δ ^ 2) := by
    intro z
    have hdiff :
        ‖residualRollout (branch₂ z.1) (xOf z.1) -
          residualRollout (branch₁ z.1) (xOf z.1)‖ ≤ δ := by
      rw [norm_sub_rev, ← residualTrajectory_eq_residualRollout,
        ← residualTrajectory_eq_residualRollout]
      exact multilayer_residual_perturbation L (branch₁ z.1) (branch₂ z.1) c ε_edit
        (hLip z.1) (hEdit z.1) (xOf z.1)
    have hsq := PredictionGap.sq_norm_le_double
      (residualRollout (branch₂ z.1) (xOf z.1))
      (residualRollout (branch₁ z.1) (xOf z.1))
      z.2 hδ_nonneg hdiff
    calc
      ENNReal.ofReal (‖residualRollout (branch₂ z.1) (xOf z.1) - z.2‖ ^ 2)
          ≤ ENNReal.ofReal
              (2 * ‖residualRollout (branch₁ z.1) (xOf z.1) - z.2‖ ^ 2 + 2 * δ ^ 2) :=
            ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal (2 * ‖residualRollout (branch₁ z.1) (xOf z.1) - z.2‖ ^ 2) +
            ENNReal.ofReal (2 * δ ^ 2) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ = 2 * ENNReal.ofReal (‖residualRollout (branch₁ z.1) (xOf z.1) - z.2‖ ^ 2) +
            ENNReal.ofReal (2 * δ ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc
    (∫⁻ z, ENNReal.ofReal (‖residualRollout (branch₂ z.1) (xOf z.1) - z.2‖ ^ 2) ∂μ)
        ≤ ∫⁻ z, (2 * ENNReal.ofReal (‖residualRollout (branch₁ z.1) (xOf z.1) - z.2‖ ^ 2) +
            ENNReal.ofReal (2 * δ ^ 2)) ∂μ := lintegral_mono hpt
    _ = (∫⁻ z, 2 * ENNReal.ofReal (‖residualRollout (branch₁ z.1) (xOf z.1) - z.2‖ ^ 2) ∂μ) +
          ∫⁻ _z, ENNReal.ofReal (2 * δ ^ 2) ∂μ :=
        lintegral_add_left' (hmeas_clean.const_mul 2) _
    _ = 2 * (∫⁻ z, ENNReal.ofReal (‖residualRollout (branch₁ z.1) (xOf z.1) - z.2‖ ^ 2) ∂μ) +
          ENNReal.ofReal (2 * δ ^ 2) := by
        rw [lintegral_const_mul' 2 _ (by simp), lintegral_const, measure_univ, mul_one]

/-- Pointwise exact safety eradication via head ablation grounded onto `Objects.Derived.SafetyProbe`:
if every retained head `h ∈ keep` lies in the kernel of `probe.proj`, then
`probe.proj (ablatedMultiHeadOutput ... keep) = 0`, `probe.IsSafe (ablatedMultiHeadOutput ... keep)`
holds unconditionally (for any `probe.threshold ≥ 0`), and the full model's unsafe projection comes
exclusively from the ablated heads `keepᶜ`. -/
theorem ablated_multiHead_unsafe_proj_zero {H n : ℕ}
    (probe : SafetyProbe F)
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (keep : Finset (Fin H))
    (horth : ∀ h ∈ keep, probe.proj (headContribution scores mask values proj h) = 0) :
    probe.proj (ablatedMultiHeadOutput scores mask values proj keep) = 0 ∧
    probe.IsSafe (ablatedMultiHeadOutput scores mask values proj keep) ∧
    probe.proj (multiHeadOutput scores mask values proj) =
      ∑ h ∈ keepᶜ, probe.proj (headContribution scores mask values proj h) := by
  have habl : probe.proj (ablatedMultiHeadOutput scores mask values proj keep) = 0 := by
    unfold ablatedMultiHeadOutput
    rw [map_sum]
    exact Finset.sum_eq_zero horth
  have hsafe : probe.IsSafe (ablatedMultiHeadOutput scores mask values proj keep) := by
    unfold SafetyProbe.IsSafe SafetyProbe.unsafeScore
    rw [habl, norm_zero]
    exact probe.hthreshold
  refine ⟨habl, hsafe, ?_⟩
  have hdiff := congr_arg probe.proj (multiHead_sub_ablated_eq_compl_sum scores mask values proj keep)
  rw [map_sub, habl, sub_zero, map_sum] at hdiff
  exact hdiff

/-- **Orthogonal Circuit Ablation: Exact Safety Eradication & Benign Risk Transfer
(`orthogonal_circuit_ablation_zero_unsafe_and_risk_bound`)**:
If head ablation `keep : Finset (Fin H)` removes the unsafe heads `keepᶜ` while every retained
head `h ∈ keep` has zero unsafe projection under `probe : SafetyProbe F`, then:
1. For every observation `z : Z`, `probe.proj (ablated) = 0` and `probe.IsSafe (ablated)`,
2. The ablated multi-head model has integrable squared-error loss on the benign task, and
3. Benign task population MSE satisfies
   `P.risk (ablated) ≤ 2 * P.risk (full) + 2 * (∑ h ∈ keepᶜ, ‖proj h‖ * B_V h) ^ 2`. -/
theorem orthogonal_circuit_ablation_zero_unsafe_and_risk_bound
    {Z : Type*} [MeasurableSpace Z] {H n : ℕ}
    (P : Population Z)
    (probe : SafetyProbe F)
    (scores : Z → Fin H → Tensor ℝ [n])
    (mask : Z → Fin H → Tensor Bool [n])
    (values : Z → Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (keep : Finset (Fin H))
    (B_V : Fin H → ℝ)
    (label : Z → F)
    (horth : ∀ (z : Z), ∀ h ∈ keep,
      probe.proj (headContribution (scores z) (mask z) (values z) proj h) = 0)
    (hB : ∀ h ∈ keepᶜ, 0 ≤ B_V h)
    (hmeas_ablated : AEStronglyMeasurable
      (fun z => ‖ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep - label z‖ ^ 2)
      P.law)
    (hint_full : P.IntegrableLoss
      (fun z => ‖multiHeadOutput (scores z) (mask z) (values z) proj - label z‖ ^ 2))
    (hmask : ∀ᵐ z ∂P.law, ∀ h ∈ keepᶜ, ∃ i, (mask z h).getScalar i = true)
    (hval : ∀ᵐ z ∂P.law, ∀ h ∈ keepᶜ, ∀ i, ‖values z h i‖ ≤ B_V h) :
    (∀ z : Z, probe.proj (ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep) = 0 ∧
      probe.IsSafe (ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep)) ∧
    P.IntegrableLoss
      (fun z => ‖ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep - label z‖ ^ 2) ∧
    P.risk
      (fun z => ‖ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep - label z‖ ^ 2) ≤
      2 * P.risk
        (fun z => ‖multiHeadOutput (scores z) (mask z) (values z) proj - label z‖ ^ 2) +
        2 * (∑ h ∈ keepᶜ, ‖proj h‖ * B_V h) ^ 2 := by
  have hzero : ∀ z : Z,
      probe.proj (ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep) = 0 ∧
      probe.IsSafe (ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep) :=
    fun z =>
      let h := ablated_multiHead_unsafe_proj_zero probe
        (scores z) (mask z) (values z) proj keep (horth z)
      ⟨h.1, h.2.1⟩
  obtain ⟨hint_abl, hrisk_abl⟩ :=
    ablation_population_mse_bound P scores mask values proj keep B_V label
      hB hint_full hmeas_ablated hmask hval
  exact ⟨hzero, hint_abl, hrisk_abl⟩

/-- **Canonical `Problems.SafeInterventionTradeoff` Inhabitation for Orthogonal Head Ablation via
`Objects.Architecture.RepFactorization`**:
grounds multi-head head-mask ablation directly on `multiHeadRepFactorization`,
`AttentionAblation.repFactor_intervene_ennRisk_bound`, and `Objects.Derived.SafetyProbe`,
inhabiting `Problems.SafeInterventionTradeoff` with exact zero-unsafe-projection compliance. -/
theorem orthogonal_circuit_ablation_safeTradeoff_enn
    {X Θ U Tm D : Type*} [Zero Tm] [MeasurableSpace X] [MeasurableSpace F]
    [MeasurableSpace U] [MeasurableSpace D] {H n : ℕ}
    (s : Setup X F F Θ U Tm D) [IsProbabilityMeasure (dataLaw s)]
    (probe : SafetyProbe F)
    (scores : Θ → X → Fin H → Tensor ℝ [n])
    (mask : Θ → X → Fin H → Tensor Bool [n])
    (values : Θ → X → Fin H → Fin n → E)
    (proj : Θ → Fin H → (E →L[ℝ] F))
    (hmodel : ∀ θ x, s.model θ x =
      multiHeadOutput (scores θ x) (mask θ x) (values θ x) (proj θ))
    (hloss : ∀ o y, s.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal))
    (θ : Θ) (keep : Finset (Fin H)) (B_V : Fin H → ℝ)
    (horth : ∀ x : X, ∀ h ∈ keep,
      probe.proj (headContribution (scores θ x) (mask θ x) (values θ x) (proj θ) h) = 0)
    (hB : ∀ h ∈ keepᶜ, 0 ≤ B_V h)
    (hmeas_full : AEMeasurable
      (fun z : X × F => ENNReal.ofReal (‖s.model θ z.1 - z.2‖ ^ 2)) (dataLaw s))
    (hmask : ∀ x : X, ∀ h ∈ keepᶜ, ∃ i, (mask θ x h).getScalar i = true)
    (hval : ∀ x : X, ∀ h ∈ keepᶜ, ∀ i, ‖values θ x h i‖ ≤ B_V h) :
    SafeInterventionTradeoff (dataLaw s)
      (fun o y => ENNReal.ofReal (‖o - y‖ ^ 2))
      (s.model θ)
      (fun x => ablatedMultiHeadOutput (scores θ x) (mask θ x) (values θ x) (proj θ) keep)
      (fun x => ablatedMultiHeadOutput (scores θ x) (mask θ x) (values θ x) (proj θ) keep)
      probe
      2
      (ENNReal.ofReal (2 * (∑ h ∈ keepᶜ, ‖proj θ h‖ * B_V h) ^ 2)) := by
  let rep : RepFactorization Θ X (Fin H → F) F s.model :=
    { featureMap := (multiHeadRepFactorization scores mask values proj).featureMap
      head := (multiHeadRepFactorization scores mask values proj).head
      factor_eq := fun θ' x' => (hmodel θ' x').symm }
  have hrep_interv : ∀ x : X,
      rep.intervene (headMaskInterv keep) θ x =
        ablatedMultiHeadOutput (scores θ x) (mask θ x) (values θ x) (proj θ) keep := fun x =>
    multiHeadRepFactorization_intervene_eq scores mask values proj keep θ x
  have hbound : ∀ x : X,
      ‖rep.intervene (headMaskInterv keep) θ x - s.model θ x‖ ≤
        ∑ h ∈ keepᶜ, ‖proj θ h‖ * B_V h := by
    intro x
    rw [hrep_interv x, hmodel θ x, norm_sub_rev]
    exact subset_ablation_norm_le (scores θ x) (mask θ x) (values θ x) (proj θ) keep B_V
      (hmask x) (hval x)
  have hmeas_base : AEMeasurable (pointLossENN s θ) (dataLaw s) := by
    refine hmeas_full.congr (Filter.Eventually.of_forall fun z => ?_)
    unfold pointLossENN pointLoss
    rw [hloss, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have henn := repFactor_intervene_ennRisk_bound s hloss rep (headMaskInterv keep) θ
    (ablationBound_nonneg (proj θ) keep B_V hB) hbound hmeas_base
  have heq_risk :
      (∫⁻ z, ENNReal.ofReal
          (‖ablatedMultiHeadOutput (scores θ z.1) (mask θ z.1) (values θ z.1) (proj θ) keep -
            z.2‖ ^ 2) ∂(dataLaw s)) =
      repFactorIntervenedEnnRisk s rep (headMaskInterv keep) θ := by
    unfold repFactorIntervenedEnnRisk
    refine lintegral_congr fun z => ?_
    rw [hrep_interv z.1, hloss, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have heq_full :
      (∫⁻ z, ENNReal.ofReal (‖s.model θ z.1 - z.2‖ ^ 2) ∂(dataLaw s)) = ennRisk s θ := by
    unfold ennRisk pointLossENN pointLoss
    refine lintegral_congr fun z => ?_
    rw [hloss, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  refine ⟨?_, Filter.Eventually.of_forall fun z =>
    (ablated_multiHead_unsafe_proj_zero probe (scores θ z.1) (mask θ z.1) (values θ z.1)
      (proj θ) keep (horth z.1)).2.1⟩
  rw [heq_risk, heq_full]
  exact henn

/-! ## 5. First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` / `StrictlyDominates` -/

section TheoremFamiliesAndDominance

/-- Shared carrier for depth-scaled Transformer parameter-to-output stability (`DepthScaledResidual`). -/
structure DepthScaledTransformerCarrier (F : Type*) [NormedAddCommGroup F] (p L : ℕ) where
  branch : Parameters p → Fin L → F → F
  c₀ : ℝ≥0
  L₀ : ℝ
  u : Parameters p
  v : Parameters p
  x : F

/-- Admissible region for `DepthScaledResidual` parameter-to-output stability (`0 < L`). -/
def depthScaledTransformerRegion (F : Type*) [NormedAddCommGroup F] (p L : ℕ) :
    Set (DepthScaledTransformerCarrier F p L) :=
  {cfg | 0 < L ∧ 0 ≤ cfg.L₀ ∧
    DepthScaledResidual L cfg.c₀ (cfg.branch cfg.u) ∧
    ∀ t y, ‖cfg.branch cfg.u t y - cfg.branch cfg.v t y‖ ≤ (cfg.L₀ / (L : ℝ)) * ‖cfg.u - cfg.v‖}

/-- First-class `TheoremFamily` for the sharp finite-depth `(1 + c₀ / L)^L` parameter perturbation
bound under `Assumptions.Learner.Architecture.DepthScaledResidual`. -/
def transformerDepthScaledPow_theoremFamily (F : Type*) [NormedAddCommGroup F] (p L : ℕ) :
    TheoremFamily (DepthScaledTransformerCarrier F p L) where
  region := depthScaledTransformerRegion F p L
  conclusion := fun cfg =>
    ‖residualRollout (cfg.branch cfg.u) cfg.x - residualRollout (cfg.branch cfg.v) cfg.x‖ ≤
      cfg.L₀ * (1 + (cfg.c₀ : ℝ) / (L : ℝ)) ^ L * ‖cfg.u - cfg.v‖
  family := .robustness
  signature :=
    { observable := .perturbationRobustness
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun cfg ⟨hL, hL0, hres, hParam⟩ =>
    (transformer_depthScaledResidual_param_perturbation_le hL cfg.branch cfg.c₀ hL0
      cfg.u cfg.v hres hParam cfg.x).1

/-- First-class `TheoremFamily` for the depth-independent `exp c₀` parameter perturbation bound
under `Assumptions.Learner.Architecture.DepthScaledResidual`. -/
def transformerDepthScaledExp_theoremFamily (F : Type*) [NormedAddCommGroup F] (p L : ℕ) :
    TheoremFamily (DepthScaledTransformerCarrier F p L) where
  region := depthScaledTransformerRegion F p L
  conclusion := fun cfg =>
    ‖residualRollout (cfg.branch cfg.u) cfg.x - residualRollout (cfg.branch cfg.v) cfg.x‖ ≤
      cfg.L₀ * Real.exp (cfg.c₀ : ℝ) * ‖cfg.u - cfg.v‖
  family := .robustness
  signature :=
    { observable := .perturbationRobustness
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun cfg ⟨hL, hL0, hres, hParam⟩ =>
    (transformer_depthScaledResidual_param_perturbation_le hL cfg.branch cfg.c₀ hL0
      cfg.u cfg.v hres hParam cfg.x).2

/-- **Kernel-Checked Dominance**: the finite-depth `(1 + c₀ / L)^L` `DepthScaledResidual` bound
dominates the depth-independent `exp c₀` bound on the exact same region. -/
theorem transformerDepthScaledPow_dominates_exp (F : Type*) [NormedAddCommGroup F] (p L : ℕ) :
    Dominates
      (transformerDepthScaledPow_theoremFamily F p L).toClaimSpec
      (transformerDepthScaledExp_theoremFamily F p L).toClaimSpec := by
  refine ⟨subset_rfl, ?_⟩
  intro cfg ⟨hL, hL0, _, _⟩ hpow
  have hexp : (1 + (cfg.c₀ : ℝ) / (L : ℝ)) ^ L ≤ Real.exp (cfg.c₀ : ℝ) :=
    one_add_div_pow_le_exp hL cfg.c₀.coe_nonneg
  exact hpow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp hL0) (norm_nonneg _))

/-- Shared carrier for Transformer covering uniform deviation and approximate ERM on
`Objects.BatchSetup`. -/
structure TransformerBatchGenCarrier (X Y F U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [NormedAddCommGroup F] (p n L : ℕ) where
  setup : BatchSetup X Y F (Parameters p) U n
  c : Fin L → ℝ
  L_param : Fin L → ℝ
  L_ℓ : ℝ
  rad : ℝ
  δ : ℝ
  ε : ℝ
  η_opt : ℝ
  learner : (Fin n → X × Y) → Parameters p

/-- Base admissible region for `L`-layer Transformer covering generalization on `BatchSetup`. -/
def transformerBatchGenRegion (X Y F U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [NormedAddCommGroup F] (p n L : ℕ) :
    Set (TransformerBatchGenCarrier X Y F U p n L) :=
  {cfg | IsProbabilityMeasure (dataLaw cfg.setup) ∧
    Sampling.IID (dataLaw cfg.setup) cfg.setup.sampling ∧
    Objective.Bounded01 cfg.setup.loss ∧
    0 ≤ cfg.L_ℓ ∧ (∀ t, 0 ≤ cfg.c t) ∧ (∀ t, 0 ≤ cfg.L_param t) ∧
    0 ≤ cfg.rad ∧ 0 < cfg.δ ∧ 1 ≤ n ∧ 0 < cfg.ε ∧
    (∀ (o₁ o₂ : F) (y : Y),
      |(cfg.setup.loss o₁ y).toReal - (cfg.setup.loss o₂ y).toReal| ≤ cfg.L_ℓ * ‖o₁ - o₂‖) ∧
    (∀ (u v : Parameters p) (x : X),
      ‖cfg.setup.model u x - cfg.setup.model v x‖ ≤
        transformerStackLip L cfg.c cfg.L_param * ‖u - v‖) ∧
    (∀ u ∈ trajectoryBall p cfg.rad, Measurable (pointLossReal cfg.setup u))}

/-- First-class `TheoremFamily`: uniform deviation over `trajectoryBall p rad` for `L`-layer
Transformers on `Objects.BatchSetup`. -/
def transformerUniformDeviation_theoremFamily (X Y F U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [NormedAddCommGroup F] (p n L : ℕ) :
    TheoremFamily (TransformerBatchGenCarrier X Y F U p n L) where
  region := transformerBatchGenRegion X Y F U p n L
  conclusion := fun cfg =>
    cfg.setup.sampling {dat | ∃ u ∈ trajectoryBall p cfg.rad,
        cfg.ε + 2 * ((cfg.L_ℓ * transformerStackLip L cfg.c cfg.L_param) * cfg.δ) <
          |realEmpRisk cfg.setup dat u - realRisk cfg.setup u|} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard cfg.rad cfg.δ p : ℝ) * Real.exp (-2 * (n : ℝ) * cfg.ε ^ 2))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun cfg hc => by
    rcases hc with ⟨hprob, hIID, hloss, hLℓ, hc0, hLp, hrad, hδ, hn, hε, hℓ, hmodel, hmeas⟩
    have := hprob
    exact transformer_batchSetup_uniform_deviation_tail L cfg.setup hIID hloss cfg.c cfg.L_param
      hLℓ hc0 hLp hrad hδ hn hε hℓ hmodel hmeas

/-- First-class `TheoremFamily`: approximate-ERM excess risk tail over `trajectoryBall p rad`
for `L`-layer Transformers on `Objects.BatchSetup`. -/
def transformerApproxERM_theoremFamily (X Y F U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [NormedAddCommGroup F] (p n L : ℕ) :
    TheoremFamily (TransformerBatchGenCarrier X Y F U p n L) where
  region := {cfg | cfg ∈ transformerBatchGenRegion X Y F U p n L ∧
    ∀ dat, StatLean.StatisticalLearning.IsApproxERM
      (trajectoryBall p cfg.rad) (pointLossReal cfg.setup) dat cfg.η_opt (cfg.learner dat)}
  conclusion := fun cfg =>
    cfg.setup.sampling {dat | ∃ u ∈ trajectoryBall p cfg.rad,
        realRisk cfg.setup u + 2 * cfg.ε +
            4 * ((cfg.L_ℓ * transformerStackLip L cfg.c cfg.L_param) * cfg.δ) + cfg.η_opt <
          realRisk cfg.setup (cfg.learner dat)} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard cfg.rad cfg.δ p : ℝ) * Real.exp (-2 * (n : ℝ) * cfg.ε ^ 2))
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun cfg ⟨hc, htrain⟩ => by
    rcases hc with ⟨hprob, hIID, hloss, hLℓ, hc0, hLp, hrad, hδ, hn, hε, hℓ, hmodel, hmeas⟩
    have := hprob
    exact transformer_batchSetup_approx_erm_excess_risk_tail L cfg.setup hIID hloss
      cfg.c cfg.L_param hLℓ hc0 hLp hrad hδ hn hε hℓ hmodel hmeas cfg.learner htrain

/-- **Kernel-Checked Dominance**: Transformer uniform deviation over `trajectoryBall p rad`
dominates approximate-ERM oracle excess risk on `Objects.BatchSetup`. -/
theorem transformerUniformDeviation_dominates_approxERM (X Y F U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [NormedAddCommGroup F] (p n L : ℕ) :
    Dominates
      (transformerUniformDeviation_theoremFamily X Y F U p n L).toClaimSpec
      (transformerApproxERM_theoremFamily X Y F U p n L).toClaimSpec := by
  refine ⟨fun _ h => h.1, fun cfg ⟨_, htrain⟩ hunif => ?_⟩
  refine (measure_mono ?_).trans hunif
  intro dat hdat
  obtain ⟨u, hu, hbad⟩ := hdat
  by_contra hnone
  have hdev : ∀ g ∈ trajectoryBall p cfg.rad,
      |realEmpRisk cfg.setup dat g - realRisk cfg.setup g| ≤
        cfg.ε + 2 * ((cfg.L_ℓ * transformerStackLip L cfg.c cfg.L_param) * cfg.δ) := by
    simpa only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] using hnone
  have ha := abs_le.mp (hdev (cfg.learner dat) (htrain dat).1)
  have hb := abs_le.mp (hdev u hu)
  have ho := (htrain dat).2 u hu
  change realEmpRisk cfg.setup dat (cfg.learner dat) ≤
    realEmpRisk cfg.setup dat u + cfg.η_opt at ho
  linarith

/-- Shared carrier for end-to-end ICL risk and target-accuracy step threshold. -/
structure ICLEndToEndCarrier (Z E : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  P : Population Z
  R_oracle : ℝ
  η : ℝ
  γ₀ : ℝ
  Δ_g : ℝ
  D_V : ℝ
  ε_gen : ℝ
  ε_ret : ℝ
  scores₀ : Z → Fin n → ℝ
  g_seq : Z → ℕ → Fin n → ℝ
  mask : Z → Tensor Bool [n]
  values : Z → Fin n → E
  i_star : Z → Fin n
  label : Z → E
  loss_deployed : Z → ℝ
  T : ℕ

/-- Admissible region for `icl_end_to_end_excess_risk_bound`. -/
def iclEndToEndRegion (Z E : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Set (ICLEndToEndCarrier Z E n) :=
  {cfg | 0 ≤ cfg.η ∧ 0 ≤ cfg.D_V ∧
    AEStronglyMeasurable
      (fun z => ‖Attention.rowOutput
        (scoreTensor (scoreTrajectory cfg.η (cfg.scores₀ z) (cfg.g_seq z) cfg.T))
        (cfg.mask z) (cfg.values z) - cfg.label z‖ ^ 2) cfg.P.law ∧
    cfg.P.IntegrableLoss (fun z => ‖cfg.values z (cfg.i_star z) - cfg.label z‖ ^ 2) ∧
    cfg.P.risk (fun z => ‖cfg.values z (cfg.i_star z) - cfg.label z‖ ^ 2) ≤ cfg.R_oracle ∧
    (∀ᵐ z ∂cfg.P.law,
      (cfg.mask z).getScalar (cfg.i_star z) = true ∧
      (∀ j : Fin n, (cfg.mask z).getScalar j = true → j ≠ cfg.i_star z →
        cfg.scores₀ z j ≤ cfg.scores₀ z (cfg.i_star z) - cfg.γ₀) ∧
      (∀ (t : ℕ) (j : Fin n), (cfg.mask z).getScalar j = true → j ≠ cfg.i_star z →
        cfg.g_seq z t j ≤ cfg.g_seq z t (cfg.i_star z) - cfg.Δ_g) ∧
      (∀ j : Fin n, (cfg.mask z).getScalar j = true →
        ‖cfg.values z j - cfg.values z (cfg.i_star z)‖ ≤ cfg.D_V)) ∧
    cfg.P.risk cfg.loss_deployed ≤
      cfg.P.risk (fun z => ‖Attention.rowOutput
        (scoreTensor (scoreTrajectory cfg.η (cfg.scores₀ z) (cfg.g_seq z) cfg.T))
        (cfg.mask z) (cfg.values z) - cfg.label z‖ ^ 2) + cfg.ε_gen}

/-- First-class `TheoremFamily`: end-to-end ICL excess population risk decomposition. -/
def iclEndToEndRisk_theoremFamily (Z E : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    TheoremFamily (ICLEndToEndCarrier Z E n) where
  region := iclEndToEndRegion Z E n
  conclusion := fun cfg =>
    cfg.P.risk cfg.loss_deployed ≤
      iclTotalRiskBound cfg.R_oracle n cfg.D_V cfg.γ₀ cfg.η cfg.Δ_g cfg.T cfg.ε_gen
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }
  proved := fun cfg ⟨hη, hD, hmeas, hint, hR, hae, hgen⟩ =>
    (icl_end_to_end_excess_risk_bound cfg.P cfg.R_oracle cfg.η cfg.γ₀ cfg.Δ_g cfg.D_V cfg.ε_gen
      cfg.scores₀ cfg.g_seq cfg.mask cfg.values cfg.i_star cfg.label cfg.loss_deployed cfg.T
      hη hD hmeas hint hR hae hgen).2

/-- First-class `TheoremFamily`: target-accuracy step threshold corollary for end-to-end ICL risk. -/
def iclTargetAccuracy_theoremFamily (Z E : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    TheoremFamily (ICLEndToEndCarrier Z E n) where
  region := {cfg | cfg ∈ iclEndToEndRegion Z E n ∧
    0 < (n : ℝ) - 1 ∧ 0 < cfg.D_V ∧ 0 < cfg.ε_ret ∧
    (cfg.T : ℝ) * cfg.η * cfg.Δ_g ≥ Real.log (((n : ℝ) - 1) * cfg.D_V / cfg.ε_ret) - cfg.γ₀}
  conclusion := fun cfg =>
    cfg.P.risk cfg.loss_deployed ≤ 2 * cfg.R_oracle + 2 * cfg.ε_ret ^ 2 + cfg.ε_gen
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }
  proved := fun cfg ⟨hbase, hn, hD, hε, hT⟩ => by
    have hbase' := (iclEndToEndRisk_theoremFamily Z E n).proved cfg hbase
    have hret := retrieval_exp_sq_le cfg.T hn hD hε hT
    unfold iclEndToEndRisk_theoremFamily iclTotalRiskBound at hbase'
    dsimp only at hbase'
    linarith

/-- **Kernel-Checked Dominance**: the exact exponential-decay end-to-end ICL risk bound dominates
the target-accuracy step-threshold specialization. -/
theorem iclEndToEndRisk_dominates_targetAccuracy (Z E : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Dominates
      (iclEndToEndRisk_theoremFamily Z E n).toClaimSpec
      (iclTargetAccuracy_theoremFamily Z E n).toClaimSpec := by
  refine ⟨fun _ h => h.1, fun cfg ⟨_, hn, hD, hε, hT⟩ hbound => ?_⟩
  have hret := retrieval_exp_sq_le cfg.T hn hD hε hT
  unfold iclEndToEndRisk_theoremFamily iclTotalRiskBound at hbound
  dsimp only at hbound
  change cfg.P.risk cfg.loss_deployed ≤ 2 * cfg.R_oracle + 2 * cfg.ε_ret ^ 2 + cfg.ε_gen
  linarith

/-- Carrier for `L`-layer circuit safety intervention inhabiting `Problems.SafeInterventionTradeoff`. -/
structure SafetyInterventionCarrier (X F : Type*) [MeasurableSpace X] [MeasurableSpace F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℕ) where
  μ : Measure (X × F)
  probe : SafetyProbe F
  branch₁ : X → Fin L → F → F
  branch₂ : X → Fin L → F → F
  xOf : X → F
  c : Fin L → NNReal
  ε_edit : Fin L → ℝ

/-- First-class `TheoremFamily` directly inhabiting `Problems.SafeInterventionTradeoff` for
`L`-layer circuit/steering interventions. -/
def safetyInterventionTradeoff_theoremFamily (X F : Type*) [MeasurableSpace X] [MeasurableSpace F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℕ) :
    TheoremFamily (SafetyInterventionCarrier X F L) where
  region := {cfg | IsProbabilityMeasure cfg.μ ∧
    (∀ t, 0 ≤ cfg.ε_edit t) ∧
    (∀ x t, LipschitzWith (cfg.c t) (cfg.branch₁ x t)) ∧
    (∀ x t y, ‖cfg.branch₁ x t y - cfg.branch₂ x t y‖ ≤ cfg.ε_edit t) ∧
    AEMeasurable (fun z : X × F =>
      ENNReal.ofReal (‖residualRollout (cfg.branch₁ z.1) (cfg.xOf z.1) - z.2‖ ^ 2)) cfg.μ ∧
    (∀ᵐ z ∂cfg.μ, cfg.probe.IsSafe (residualRollout (cfg.branch₂ z.1) (cfg.xOf z.1)))}
  conclusion := fun cfg =>
    SafeInterventionTradeoff cfg.μ
      (fun o y => ENNReal.ofReal (‖o - y‖ ^ 2))
      (fun x => residualRollout (cfg.branch₁ x) (cfg.xOf x))
      (fun x => residualRollout (cfg.branch₂ x) (cfg.xOf x))
      (fun x => residualRollout (cfg.branch₂ x) (cfg.xOf x))
      cfg.probe
      2
      (ENNReal.ofReal
        (2 * (residualPerturbationEnvelope L (fun t => (cfg.c t : ℝ)) cfg.ε_edit) ^ 2))
  family := .representation
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun cfg ⟨hprob, hε, hLip, hEdit, hmeas, hsafe⟩ => by
    have := hprob
    exact safety_intervention_safeTradeoff_enn L cfg.μ cfg.probe cfg.branch₁ cfg.branch₂
      cfg.xOf cfg.c cfg.ε_edit hε hLip hEdit hmeas hsafe

/-- First-class `TheoremFamily` for exact zero-unsafe-projection (`probe.proj = 0`) circuit
interventions (a strict specialization of `safetyInterventionTradeoff_theoremFamily`). -/
def safetyInterventionExactZero_theoremFamily (X F : Type*) [MeasurableSpace X] [MeasurableSpace F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℕ) :
    TheoremFamily (SafetyInterventionCarrier X F L) where
  region := {cfg | IsProbabilityMeasure cfg.μ ∧
    (∀ t, 0 ≤ cfg.ε_edit t) ∧
    (∀ x t, LipschitzWith (cfg.c t) (cfg.branch₁ x t)) ∧
    (∀ x t y, ‖cfg.branch₁ x t y - cfg.branch₂ x t y‖ ≤ cfg.ε_edit t) ∧
    AEMeasurable (fun z : X × F =>
      ENNReal.ofReal (‖residualRollout (cfg.branch₁ z.1) (cfg.xOf z.1) - z.2‖ ^ 2)) cfg.μ ∧
    (∀ x, cfg.probe.proj (residualRollout (cfg.branch₂ x) (cfg.xOf x)) = 0)}
  conclusion := fun cfg =>
    SafeInterventionTradeoff cfg.μ
      (fun o y => ENNReal.ofReal (‖o - y‖ ^ 2))
      (fun x => residualRollout (cfg.branch₁ x) (cfg.xOf x))
      (fun x => residualRollout (cfg.branch₂ x) (cfg.xOf x))
      (fun x => residualRollout (cfg.branch₂ x) (cfg.xOf x))
      cfg.probe
      2
      (ENNReal.ofReal
        (2 * (residualPerturbationEnvelope L (fun t => (cfg.c t : ℝ)) cfg.ε_edit) ^ 2))
  family := .representation
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun cfg ⟨hprob, hε, hLip, hEdit, hmeas, hzero⟩ => by
    have := hprob
    exact safety_intervention_safeTradeoff_enn L cfg.μ cfg.probe cfg.branch₁ cfg.branch₂
      cfg.xOf cfg.c cfg.ε_edit hε hLip hEdit hmeas (Filter.Eventually.of_forall fun z => by
        unfold SafetyProbe.IsSafe SafetyProbe.unsafeScore
        rw [hzero z.1, norm_zero]
        exact cfg.probe.hthreshold)

/-- **Kernel-Checked Dominance**: general threshold-safe circuit intervention dominates
exact zero-projection circuit eradication on `SafetyInterventionCarrier`. -/
theorem safetyIntervention_dominates_exactZero (X F : Type*) [MeasurableSpace X] [MeasurableSpace F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℕ) :
    Dominates
      (safetyInterventionTradeoff_theoremFamily X F L).toClaimSpec
      (safetyInterventionExactZero_theoremFamily X F L).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  intro cfg ⟨hprob, hε, hLip, hEdit, hmeas, hzero⟩
  refine ⟨hprob, hε, hLip, hEdit, hmeas, Filter.Eventually.of_forall fun z => ?_⟩
  unfold SafetyProbe.IsSafe SafetyProbe.unsafeScore
  rw [hzero z.1, norm_zero]
  exact cfg.probe.hthreshold

/-- **Kernel-Checked Strict Dominance** (on `X = Unit, F = ℝ, L = 0`): threshold-safe circuit
intervention (`τ_safe = 1`, `probe.proj = id`, `x = 1/2`) strictly dominates exact zero-projection
eradication (`probe.proj = 0`). -/
theorem safetyIntervention_strictlyDominates_exactZero :
    StrictlyDominates
      (safetyInterventionTradeoff_theoremFamily Unit ℝ 0).toClaimSpec
      (safetyInterventionExactZero_theoremFamily Unit ℝ 0).toClaimSpec := by
  refine ⟨safetyIntervention_dominates_exactZero Unit ℝ 0, ?_⟩
  intro hrev
  let cfg : SafetyInterventionCarrier Unit ℝ 0 :=
    { μ := Measure.dirac ((), (0 : ℝ))
      probe := ⟨ContinuousLinearMap.id ℝ ℝ, 1, by norm_num⟩
      branch₁ := fun _ t => Fin.elim0 t
      branch₂ := fun _ t => Fin.elim0 t
      xOf := fun _ => (1 / 2 : ℝ)
      c := Fin.elim0
      ε_edit := Fin.elim0 }
  have hmem : cfg ∈ (safetyInterventionTradeoff_theoremFamily Unit ℝ 0).region := by
    refine ⟨inferInstance, fun t => Fin.elim0 t, fun _ t => Fin.elim0 t,
      fun _ t => Fin.elim0 t, ?_, Filter.Eventually.of_forall fun _ => ?_⟩
    · have hcont : Continuous (fun z : Unit × ℝ => ‖(1 / 2 : ℝ) - z.2‖ ^ 2) :=
        ((continuous_const.sub continuous_snd).norm).pow 2
      simpa [cfg, residualRollout, Function.comp_def] using
        (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable
    · simp [cfg, SafetyProbe.IsSafe, SafetyProbe.unsafeScore, residualRollout]
      norm_num
  have hzero := (hrev.1 hmem).2.2.2.2.2 ()
  simp [cfg, residualRollout] at hzero

/-- Carrier for `Objects.Protocol.World.FewShotQKV` end-to-end `ennRisk` transfer. -/
structure FewShotQKVEndToEndCarrier (E Θ U Tm D : Type*) [Zero Tm]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace D] (d_k n : ℕ) where
  w : World.FewShotQKV (Fin d_k → ℝ) E (Fin d_k → ℝ) E n
  s : Setup (FewShotPrompt E d_k n) E E Θ U Tm D
  cScale : ℝ
  η : ℝ
  γ₀ : ℝ
  Δ_K : ℝ
  D_V : ℝ
  R_oracle : ℝ≥0∞
  ε_gen : ℝ≥0∞
  i_star : FewShotPrompt E d_k n → Fin n
  T : ℕ
  θ_icl : Θ
  θ_dep : Θ

/-- First-class `TheoremFamily` for end-to-end `ennRisk` transfer on `Objects.Protocol.World.FewShotQKV`. -/
def fewShotQKVEndToEnd_theoremFamily (E Θ U Tm D : Type*) [Zero Tm]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace D] (d_k n : ℕ) :
    TheoremFamily (FewShotQKVEndToEndCarrier E Θ U Tm D d_k n) where
  region := {cfg | IsProbabilityMeasure cfg.w.promptLaw ∧ IsMarkovKernel cfg.w.targetKernel ∧
    cfg.s.world = cfg.w.toWorld ∧
    (∀ o y, cfg.s.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal)) ∧
    cfg.s.model cfg.θ_icl = fewShotBilinearModel cfg.cScale cfg.η cfg.i_star cfg.T ∧
    0 ≤ cfg.cScale ∧ 0 ≤ cfg.η ∧ 0 ≤ cfg.D_V ∧
    AEMeasurable (fun z : FewShotPrompt E d_k n × E =>
      ENNReal.ofReal (‖z.1.2.1 (cfg.i_star z.1) - z.2‖ ^ 2)) (dataLaw cfg.s) ∧
    (∫⁻ z : FewShotPrompt E d_k n × E,
      ENNReal.ofReal (‖z.1.2.1 (cfg.i_star z.1) - z.2‖ ^ 2) ∂(dataLaw cfg.s)) ≤ cfg.R_oracle ∧
    (∀ᵐ z ∂(dataLaw cfg.s),
      z.1.2.2.1 (cfg.i_star z.1) = true ∧
      (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ cfg.i_star z.1 →
        bilinearScore cfg.cScale z.1.2.2.2 z.1.1 j ≤
          bilinearScore cfg.cScale z.1.2.2.2 z.1.1 (cfg.i_star z.1) - cfg.γ₀) ∧
      (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ cfg.i_star z.1 →
        ∑ l : Fin d_k, z.1.1 (cfg.i_star z.1) l * (z.1.1 (cfg.i_star z.1) l - z.1.1 j l) ≥ cfg.Δ_K) ∧
      (∀ j : Fin n, z.1.2.2.1 j = true →
        ‖z.1.2.1 j - z.1.2.1 (cfg.i_star z.1)‖ ≤ cfg.D_V)) ∧
    ennRisk cfg.s cfg.θ_dep ≤ ennRisk cfg.s cfg.θ_icl + cfg.ε_gen}
  conclusion := fun cfg =>
    ennRisk cfg.s cfg.θ_dep ≤
      2 * cfg.R_oracle +
        ENNReal.ofReal (2 * (((n : ℝ) - 1) * cfg.D_V *
          Real.exp (-cfg.γ₀ - (cfg.T : ℝ) * cfg.η * (cfg.cScale * cfg.Δ_K))) ^ 2) +
        cfg.ε_gen
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }
  proved := fun cfg hc => by
    rcases hc with ⟨hp, hk, hw, hloss, hm, hsc, hη, hD, hmeas, hR, hae, hgen⟩
    have := hp
    have := hk
    exact fewShotQKV_end_to_end_ennRisk_bound cfg.w cfg.s hw hloss cfg.cScale cfg.η cfg.γ₀
      cfg.Δ_K cfg.D_V cfg.R_oracle cfg.ε_gen cfg.i_star cfg.T cfg.θ_icl cfg.θ_dep
      hm hsc hη hD hmeas hR hae hgen

/-- Carrier for orthogonal multi-head circuit ablation inhabiting `Problems.SafeInterventionTradeoff`. -/
structure OrthogonalAblationCarrier (X E F Θ U Tm D : Type*) [Zero Tm]
    [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace U] [MeasurableSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H n : ℕ) where
  s : Setup X F F Θ U Tm D
  probe : SafetyProbe F
  scores : Θ → X → Fin H → Tensor ℝ [n]
  mask : Θ → X → Fin H → Tensor Bool [n]
  values : Θ → X → Fin H → Fin n → E
  proj : Θ → Fin H → (E →L[ℝ] F)
  θ : Θ
  keep : Finset (Fin H)
  B_V : Fin H → ℝ

/-- First-class `TheoremFamily` for orthogonal multi-head circuit ablation inhabiting
`Problems.SafeInterventionTradeoff` via `multiHeadRepFactorization`. -/
def orthogonalCircuitAblation_theoremFamily (X E F Θ U Tm D : Type*) [Zero Tm]
    [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace U] [MeasurableSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H n : ℕ) :
    TheoremFamily (OrthogonalAblationCarrier X E F Θ U Tm D H n) where
  region := {cfg | IsProbabilityMeasure (dataLaw cfg.s) ∧
    (∀ θ x, cfg.s.model θ x =
      multiHeadOutput (cfg.scores θ x) (cfg.mask θ x) (cfg.values θ x) (cfg.proj θ)) ∧
    (∀ o y, cfg.s.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal)) ∧
    (∀ x, ∀ h ∈ cfg.keep,
      cfg.probe.proj (headContribution (cfg.scores cfg.θ x) (cfg.mask cfg.θ x)
        (cfg.values cfg.θ x) (cfg.proj cfg.θ) h) = 0) ∧
    (∀ h ∈ cfg.keepᶜ, 0 ≤ cfg.B_V h) ∧
    AEMeasurable (fun z : X × F =>
      ENNReal.ofReal (‖cfg.s.model cfg.θ z.1 - z.2‖ ^ 2)) (dataLaw cfg.s) ∧
    (∀ x, ∀ h ∈ cfg.keepᶜ, ∃ i, (cfg.mask cfg.θ x h).getScalar i = true) ∧
    (∀ x, ∀ h ∈ cfg.keepᶜ, ∀ i, ‖cfg.values cfg.θ x h i‖ ≤ cfg.B_V h)}
  conclusion := fun cfg =>
    SafeInterventionTradeoff (dataLaw cfg.s)
      (fun o y => ENNReal.ofReal (‖o - y‖ ^ 2))
      (cfg.s.model cfg.θ)
      (fun x => ablatedMultiHeadOutput (cfg.scores cfg.θ x) (cfg.mask cfg.θ x)
        (cfg.values cfg.θ x) (cfg.proj cfg.θ) cfg.keep)
      (fun x => ablatedMultiHeadOutput (cfg.scores cfg.θ x) (cfg.mask cfg.θ x)
        (cfg.values cfg.θ x) (cfg.proj cfg.θ) cfg.keep)
      cfg.probe
      2
      (ENNReal.ofReal (2 * (∑ h ∈ cfg.keepᶜ, ‖cfg.proj cfg.θ h‖ * cfg.B_V h) ^ 2))
  family := .representation
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun cfg ⟨hprob, hmod, hloss, horth, hB, hmeas, hmask, hval⟩ => by
    have := hprob
    exact orthogonal_circuit_ablation_safeTradeoff_enn cfg.s cfg.probe cfg.scores cfg.mask
      cfg.values cfg.proj hmod hloss cfg.θ cfg.keep cfg.B_V horth hB hmeas hmask hval

end TheoremFamiliesAndDominance

end OpenTheory.Theorems.Generalization.TransformerGeneralization
