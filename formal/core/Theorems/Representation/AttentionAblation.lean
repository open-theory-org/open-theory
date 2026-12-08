import Objects.Architecture.Attention
import Objects.Architecture.Cut
import Objects.Setup
import Objects.Derived
import Foundations.Probability.MomentEnvelopes
import Assumptions.Lattice
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Multi-Head Attention Ablation, Value-Perturbation Sensitivity, Residual Propagation & Risk Transfer

Layer 5 (`Theorems.Representation.AttentionAblation`) grounds deterministic multi-head attention
ablation, value perturbation, multi-layer residual propagation, and population MSE risk transfer
directly onto Layer 1–4 primitives (`Objects.Architecture.{Attention,Cut}`, `Objects.{Setup,Derived}`,
`Foundations.Probability.MomentEnvelopes`, `Assumptions.Lattice`, and `Problems.{Taxonomy,
Guarantees,Dominance}`):

1. **Multi-Head Attention & Subset/Single-Head Ablation**:
   `headContribution`, `multiHeadOutput`, `ablatedMultiHeadOutput`, `singleHeadAblatedOutput`,
   `headContribution_norm_le`, `headContribution_blocked`, `subset_ablation_norm_le`,
   `single_head_ablation_norm_le`, and `multiHead_value_perturbation`.
2. **Representation-Factorization & `ArchCut` Circuit Grounding**:
   `multiHeadRepFactorization`, `headMaskInterv`, `multiHeadRepFactorization_intervene_eq`,
   `archCut_ablation_population_mse_bound`, and `repFactor_ablation_population_mse_bound`
   connecting head ablation and arbitrary `Objects.Architecture.ArchCut` interventions directly to
   `Objects.Derived.{ennRisk, archCutAblatedEnnRisk, repFactorIntervenedEnnRisk}`.
3. **Residual Block & Multi-Layer Residual Perturbation Propagation**:
   `residualPerturbationEnvelope`, `residualTrajectory`, `residual_block_ablation_bound`,
   `multilayer_residual_perturbation`, `ablation_population_mse_bound`, and
   `multilayer_residual_population_mse_bound` (reusing `Foundations.Probability.MomentEnvelopes`).
4. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` Edges**:
   `subsetAblation_theoremFamily`, `singleHeadAblation_theoremFamily`,
   `subsetAblation_dominates_singleHeadAblation`, `multiHeadValuePerturbation_theoremFamily`
   (on shared `MultiHeadPerturbationCarrier` dominated by `AttentionLogitStability`),
   `multilayerResidualPerturbation_theoremFamily`, and `archCutAblationRisk_theoremFamily`.
-/

noncomputable section

open TorchLean MeasureTheory
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Objects.Architecture OpenTheory.Objects.Architecture.Attention
open OpenTheory.Foundations.Probability.MomentEnvelopes
open OpenTheory.Assumptions.Lattice
open OpenTheory.Problems
open scoped BigOperators ENNReal NNReal

namespace OpenTheory.Theorems.Representation.AttentionAblation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## 0. Quadratic Norm Envelope Helper -/

omit [NormedSpace ℝ E] in
/-- Elementary quadratic perturbation inequality `‖a - y‖² ≤ 2 ‖b - y‖² + 2 ε²` whenever
`‖a - b‖ ≤ ε` and `0 ≤ ε`. -/
theorem sq_norm_le_double (a b y : E) {ε : ℝ} (hε : 0 ≤ ε) (hdiff : ‖a - b‖ ≤ ε) :
    ‖a - y‖ ^ 2 ≤ 2 * ‖b - y‖ ^ 2 + 2 * ε ^ 2 := by
  have htri : ‖a - y‖ ≤ ‖a - b‖ + ‖b - y‖ := by
    have hsplit : a - y = (a - b) + (b - y) := by abel
    rw [hsplit]
    exact norm_add_le (a - b) (b - y)
  have hle : ‖a - y‖ ≤ ε + ‖b - y‖ := le_trans htri (add_le_add hdiff le_rfl)
  have hnn : 0 ≤ ‖a - y‖ := norm_nonneg _
  have hnn2 : 0 ≤ ε + ‖b - y‖ := add_nonneg hε (norm_nonneg _)
  have hsq : ‖a - y‖ ^ 2 ≤ (ε + ‖b - y‖) ^ 2 := sq_le_sq' (by linarith) hle
  nlinarith [sq_nonneg (ε - ‖b - y‖)]

/-! ## 1. Multi-Head Attention Decomposition & Circuit Ablation Bounds -/

/-- Output contribution of a single attention head `h` with scores `scores h`,
hard mask `mask h`, values `values h`, and linear output projection `proj h : E →L[ℝ] F`. -/
def headContribution {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (h : Fin H) : F :=
  proj h (rowOutput (scores h) (mask h) (values h))

/-- Full multi-head attention output: sum of all head contributions `∑ h : Fin H, headContribution ... h`. -/
def multiHeadOutput {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F)) : F :=
  ∑ h : Fin H, headContribution scores mask values proj h

/-- Head-ablated multi-head attention output retaining only the heads in `keep : Finset (Fin H)`
(equivalent to zeroing out all heads in `keepᶜ`). -/
def ablatedMultiHeadOutput {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (keep : Finset (Fin H)) : F :=
  ∑ h ∈ keep, headContribution scores mask values proj h

/-- Single-head ablation removing head `h₀` (retaining `{h₀}ᶜ`). -/
def singleHeadAblatedOutput {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (h₀ : Fin H) : F :=
  ablatedMultiHeadOutput scores mask values proj ({h₀}ᶜ : Finset (Fin H))

/-- Norm bound on a single head's output contribution:
if head `h` has at least one unmasked key and all values satisfy `‖values h i‖ ≤ B`,
then `‖headContribution ... h‖ ≤ ‖proj h‖ * B`. -/
theorem headContribution_norm_le {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (h : Fin H)
    (hmask : ∃ i, (mask h).getScalar i = true)
    (B : ℝ) (hval : ∀ i, ‖values h i‖ ≤ B) :
    ‖headContribution scores mask values proj h‖ ≤ ‖proj h‖ * B := by
  unfold headContribution
  calc
    ‖proj h (rowOutput (scores h) (mask h) (values h))‖
        ≤ ‖proj h‖ * ‖rowOutput (scores h) (mask h) (values h)‖ :=
          ContinuousLinearMap.le_opNorm (proj h) _
    _ ≤ ‖proj h‖ * B :=
          mul_le_mul_of_nonneg_left
            (rowOutput_norm_le (scores h) (mask h) (values h) hmask B hval)
            (norm_nonneg (proj h))

/-- A head whose mask blocks every key contributes exactly `0`. -/
theorem headContribution_blocked {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (h : Fin H)
    (hblock : ∀ i, (mask h).getScalar i = false) :
    headContribution scores mask values proj h = 0 := by
  unfold headContribution
  rw [rowOutput_blocked (scores h) (mask h) (values h) hblock, map_zero]

/-- Exact algebraic decomposition of multi-head subset ablation error:
`multiHeadOutput - ablatedMultiHeadOutput keep = ∑ h ∈ keepᶜ, headContribution h`. -/
theorem multiHead_sub_ablated_eq_compl_sum {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (keep : Finset (Fin H)) :
    multiHeadOutput scores mask values proj -
      ablatedMultiHeadOutput scores mask values proj keep =
      ∑ h ∈ keepᶜ, headContribution scores mask values proj h := by
  unfold multiHeadOutput ablatedMultiHeadOutput
  have hsplit := Finset.sum_add_sum_compl keep
    (fun h : Fin H => headContribution scores mask values proj h)
  exact (eq_sub_of_add_eq' hsplit).symm

/-- **Subset Head-Ablation Stability Bound**:
ablating all heads outside `keep : Finset (Fin H)` changes the multi-head attention output
by at most `∑ h ∈ keepᶜ, ‖proj h‖ * B_V h`. -/
theorem subset_ablation_norm_le {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (keep : Finset (Fin H))
    (B_V : Fin H → ℝ)
    (hmask : ∀ h ∈ keepᶜ, ∃ i, (mask h).getScalar i = true)
    (hval : ∀ h ∈ keepᶜ, ∀ i, ‖values h i‖ ≤ B_V h) :
    ‖multiHeadOutput scores mask values proj -
      ablatedMultiHeadOutput scores mask values proj keep‖ ≤
      ∑ h ∈ keepᶜ, ‖proj h‖ * B_V h := by
  rw [multiHead_sub_ablated_eq_compl_sum]
  calc
    ‖∑ h ∈ keepᶜ, headContribution scores mask values proj h‖
        ≤ ∑ h ∈ keepᶜ, ‖headContribution scores mask values proj h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ keepᶜ, ‖proj h‖ * B_V h :=
          Finset.sum_le_sum fun h hh =>
            headContribution_norm_le scores mask values proj h (hmask h hh) (B_V h) (hval h hh)

/-- **Single-Head Ablation Stability Bound**:
ablating head `h₀` perturbs the multi-head attention output by at most `‖proj h₀‖ * B`. -/
theorem single_head_ablation_norm_le {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (h₀ : Fin H)
    (hmask : ∃ i, (mask h₀).getScalar i = true)
    (B : ℝ) (hval : ∀ i, ‖values h₀ i‖ ≤ B) :
    ‖multiHeadOutput scores mask values proj -
      singleHeadAblatedOutput scores mask values proj h₀‖ ≤
      ‖proj h₀‖ * B := by
  unfold singleHeadAblatedOutput
  have hcompl : (({h₀}ᶜ : Finset (Fin H))ᶜ : Finset (Fin H)) = {h₀} := compl_compl _
  have hsub := subset_ablation_norm_le scores mask values proj ({h₀}ᶜ) (fun _ => B)
    (fun h hh => by
      rw [hcompl, Finset.mem_singleton] at hh
      subst hh
      exact hmask)
    (fun h hh => by
      rw [hcompl, Finset.mem_singleton] at hh
      subst hh
      exact hval)
  simpa [hcompl] using hsub

/-- **Multi-Head Value Perturbation Bound**:
with scores and masks fixed across all heads, perturbing each head `h`'s values by at most `δ h`
changes the multi-head attention output by at most `∑ h : Fin H, ‖proj h‖ * δ h`. -/
theorem multiHead_value_perturbation {H n : ℕ}
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (v₁ v₂ : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (δ : Fin H → ℝ)
    (hmask : ∀ h : Fin H, ∃ i, (mask h).getScalar i = true)
    (hδ : ∀ h : Fin H, ∀ i, ‖v₁ h i - v₂ h i‖ ≤ δ h) :
    ‖multiHeadOutput scores mask v₁ proj - multiHeadOutput scores mask v₂ proj‖ ≤
      ∑ h : Fin H, ‖proj h‖ * δ h := by
  unfold multiHeadOutput headContribution
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ h : Fin H, (proj h (rowOutput (scores h) (mask h) (v₁ h)) -
        proj h (rowOutput (scores h) (mask h) (v₂ h)))‖
        ≤ ∑ h : Fin H, ‖proj h (rowOutput (scores h) (mask h) (v₁ h)) -
            proj h (rowOutput (scores h) (mask h) (v₂ h))‖ := norm_sum_le _ _
    _ = ∑ h : Fin H, ‖proj h (rowOutput (scores h) (mask h) (v₁ h) -
            rowOutput (scores h) (mask h) (v₂ h))‖ := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← map_sub]
    _ ≤ ∑ h : Fin H, ‖proj h‖ * ‖rowOutput (scores h) (mask h) (v₁ h) -
            rowOutput (scores h) (mask h) (v₂ h)‖ :=
          Finset.sum_le_sum fun h _ => ContinuousLinearMap.le_opNorm (proj h) _
    _ ≤ ∑ h : Fin H, ‖proj h‖ * δ h :=
          Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left
              (rowOutput_perturbation (scores h) (mask h) (v₁ h) (v₂ h) (hmask h) (δ h) (hδ h))
              (norm_nonneg (proj h))

/-! ## 2. Grounding Head Ablation on `Objects.Architecture.Cut` (`RepFactorization` & `ArchCut`) -/

/-- Head-mask intervention on the head-contribution representation `Fin H → F`: keeps heads in
`keep` and zeroes heads outside `keep`. -/
def headMaskInterv {H : ℕ} (keep : Finset (Fin H)) (v : Fin H → F) : Fin H → F :=
  fun h => if h ∈ keep then v h else 0

/-- Grounding a parameterized multi-head attention model as an `Objects.Architecture.RepFactorization`
whose internal representation space is `Fin H → F` (per-head contributions) and whose linear
readout sums across heads. -/
def multiHeadRepFactorization {Θ X : Type*} {H n : ℕ}
    (scores : Θ → X → Fin H → Tensor ℝ [n])
    (mask : Θ → X → Fin H → Tensor Bool [n])
    (values : Θ → X → Fin H → Fin n → E)
    (proj : Θ → Fin H → (E →L[ℝ] F)) :
    RepFactorization Θ X (Fin H → F) F
      (fun θ x => multiHeadOutput (scores θ x) (mask θ x) (values θ x) (proj θ)) where
  featureMap := fun θ x h => headContribution (scores θ x) (mask θ x) (values θ x) (proj θ) h
  head := fun _ v => ∑ h : Fin H, v h
  factor_eq := fun _ _ => rfl

/-- Applying `headMaskInterv keep` via `RepFactorization.intervene` reproduces the exact
`ablatedMultiHeadOutput`. -/
theorem multiHeadRepFactorization_intervene_eq {Θ X : Type*} {H n : ℕ}
    (scores : Θ → X → Fin H → Tensor ℝ [n])
    (mask : Θ → X → Fin H → Tensor Bool [n])
    (values : Θ → X → Fin H → Fin n → E)
    (proj : Θ → Fin H → (E →L[ℝ] F))
    (keep : Finset (Fin H)) (θ : Θ) (x : X) :
    (multiHeadRepFactorization scores mask values proj).intervene (headMaskInterv keep) θ x =
      ablatedMultiHeadOutput (scores θ x) (mask θ x) (values θ x) (proj θ) keep := by
  unfold RepFactorization.intervene multiHeadRepFactorization headMaskInterv ablatedMultiHeadOutput
  dsimp only
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext h
  simp

/-- **General `ArchCut` Ablation Risk Bound on `Objects.Setup`**:
for ANY grammar architecture `t`, ANY `ArchCut t` cut `c`, ANY intervention `interv` with pointwise
causal effect `c.ablationEffect interv p x ≤ ε`, and ANY `Objects.Setup` with squared-norm loss
`‖o - y‖²`, the `ℝ≥0∞`-valued ablated population risk `archCutAblatedEnnRisk` satisfies
`archCutAblatedEnnRisk s c interv p ≤ 2 * ennRisk s p + ENNReal.ofReal (2 * ε ^ 2)`. -/
theorem archCut_ablation_ennRisk_bound
    {U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D]
    {ps ins outs : List Spec.Shape} {t : Arch ps ins outs}
    (s : Setup (TorchLean.TensorPack ℝ ins) (TorchLean.TensorPack ℝ outs)
      (TorchLean.TensorPack ℝ outs) (TorchLean.TensorPack ℝ ps) U T D)
    [IsProbabilityMeasure (dataLaw s)]
    (hmodel : s.model = t.eval)
    (hloss : ∀ o y, s.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal))
    (c : ArchCut t)
    (interv : TorchLean.TensorPack ℝ c.mid → TorchLean.TensorPack ℝ c.mid)
    (p : TorchLean.TensorPack ℝ ps)
    {ε : ℝ} (hε : 0 ≤ ε)
    (heff : ∀ x, c.ablationEffect interv p x ≤ ε)
    (hmeas_base : AEMeasurable (pointLossENN s p) (dataLaw s)) :
    archCutAblatedEnnRisk s c interv p ≤
      2 * ennRisk s p + ENNReal.ofReal (2 * ε ^ 2) := by
  have hpt : ∀ z : TorchLean.TensorPack ℝ ins × TorchLean.TensorPack ℝ outs,
      (s.loss (c.ablate interv p z.1) z.2).toENNReal ≤
        2 * pointLossENN s p z + ENNReal.ofReal (2 * ε ^ 2) := by
    intro z
    have hsq := sq_norm_le_double (c.ablate interv p z.1) (t.eval p z.1) z.2 hε (heff z.1)
    have h1 : (s.loss (c.ablate interv p z.1) z.2).toENNReal =
        ENNReal.ofReal (‖c.ablate interv p z.1 - z.2‖ ^ 2) := by
      rw [hloss, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    have h2 : pointLossENN s p z = ENNReal.ofReal (‖t.eval p z.1 - z.2‖ ^ 2) := by
      unfold pointLossENN pointLoss
      rw [hmodel, hloss, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rw [h1, h2]
    calc ENNReal.ofReal (‖c.ablate interv p z.1 - z.2‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ‖t.eval p z.1 - z.2‖ ^ 2 + 2 * ε ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal (2 * ‖t.eval p z.1 - z.2‖ ^ 2) + ENNReal.ofReal (2 * ε ^ 2) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ = 2 * ENNReal.ofReal (‖t.eval p z.1 - z.2‖ ^ 2) + ENNReal.ofReal (2 * ε ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc archCutAblatedEnnRisk s c interv p
      = ∫⁻ z, (s.loss (c.ablate interv p z.1) z.2).toENNReal ∂(dataLaw s) := rfl
    _ ≤ ∫⁻ z, (2 * pointLossENN s p z + ENNReal.ofReal (2 * ε ^ 2)) ∂(dataLaw s) :=
        lintegral_mono hpt
    _ = (∫⁻ z, 2 * pointLossENN s p z ∂(dataLaw s)) +
          ∫⁻ _, ENNReal.ofReal (2 * ε ^ 2) ∂(dataLaw s) :=
        lintegral_add_left' (hmeas_base.const_mul 2) _
    _ = 2 * ennRisk s p + ENNReal.ofReal (2 * ε ^ 2) := by
        rw [lintegral_const_mul' 2 _ (by simp), lintegral_const, measure_univ, mul_one]
        rfl

omit [NormedSpace ℝ F] in
/-- **General `RepFactorization` Intervention Risk Bound on `Objects.Setup`**:
for ANY `Objects.Setup` with squared-norm loss `‖o - y‖²`, ANY `RepFactorization rep` of `s.model`,
and ANY intervention `interv` with pointwise displacement `‖rep.intervene interv θ x - s.model θ x‖ ≤ ε`,
the intervened population risk `repFactorIntervenedEnnRisk` satisfies
`repFactorIntervenedEnnRisk s rep interv θ ≤ 2 * ennRisk s θ + ENNReal.ofReal (2 * ε ^ 2)`. -/
theorem repFactor_intervene_ennRisk_bound
    {X Θ H U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X F F Θ U T D)
    [IsProbabilityMeasure (dataLaw s)]
    (hloss : ∀ o y, s.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal))
    (rep : RepFactorization Θ X H F s.model)
    (interv : H → H) (θ : Θ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ x, ‖rep.intervene interv θ x - s.model θ x‖ ≤ ε)
    (hmeas_base : AEMeasurable (pointLossENN s θ) (dataLaw s)) :
    repFactorIntervenedEnnRisk s rep interv θ ≤
      2 * ennRisk s θ + ENNReal.ofReal (2 * ε ^ 2) := by
  have hpt : ∀ z : X × F,
      (s.loss (rep.intervene interv θ z.1) z.2).toENNReal ≤
        2 * pointLossENN s θ z + ENNReal.ofReal (2 * ε ^ 2) := by
    intro z
    have hsq := sq_norm_le_double (rep.intervene interv θ z.1) (s.model θ z.1) z.2 hε (hdiff z.1)
    have h1 : (s.loss (rep.intervene interv θ z.1) z.2).toENNReal =
        ENNReal.ofReal (‖rep.intervene interv θ z.1 - z.2‖ ^ 2) := by
      rw [hloss, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    have h2 : pointLossENN s θ z = ENNReal.ofReal (‖s.model θ z.1 - z.2‖ ^ 2) := by
      unfold pointLossENN pointLoss
      rw [hloss, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rw [h1, h2]
    calc ENNReal.ofReal (‖rep.intervene interv θ z.1 - z.2‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ‖s.model θ z.1 - z.2‖ ^ 2 + 2 * ε ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal (2 * ‖s.model θ z.1 - z.2‖ ^ 2) + ENNReal.ofReal (2 * ε ^ 2) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ = 2 * ENNReal.ofReal (‖s.model θ z.1 - z.2‖ ^ 2) + ENNReal.ofReal (2 * ε ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc repFactorIntervenedEnnRisk s rep interv θ
      = ∫⁻ z, (s.loss (rep.intervene interv θ z.1) z.2).toENNReal ∂(dataLaw s) := rfl
    _ ≤ ∫⁻ z, (2 * pointLossENN s θ z + ENNReal.ofReal (2 * ε ^ 2)) ∂(dataLaw s) :=
        lintegral_mono hpt
    _ = (∫⁻ z, 2 * pointLossENN s θ z ∂(dataLaw s)) +
          ∫⁻ _, ENNReal.ofReal (2 * ε ^ 2) ∂(dataLaw s) :=
        lintegral_add_left' (hmeas_base.const_mul 2) _
    _ = 2 * ennRisk s θ + ENNReal.ofReal (2 * ε ^ 2) := by
        rw [lintegral_const_mul' 2 _ (by simp), lintegral_const, measure_univ, mul_one]
        rfl

/-! ## 3. Residual Block & Multi-Layer Residual Perturbation Propagation -/

/-- One-layer post-attention residual block:
`residualBlock ffn x attnOut = (x + attnOut) + ffn (x + attnOut)`. -/
def residualBlock (ffn : F → F) (x attnOut : F) : F :=
  (x + attnOut) + ffn (x + attnOut)

omit [NormedSpace ℝ F] in
/-- Residual block perturbation bound: if `ffn` is `L_ffn`-Lipschitz,
perturbing the attention output from `a₁` to `a₂` perturbs the block output by at most
`(1 + L_ffn) * ‖a₁ - a₂‖`. -/
theorem residualBlock_perturbation {L_ffn : NNReal} {ffn : F → F}
    (hffn : LipschitzWith L_ffn ffn) (x a₁ a₂ : F) :
    ‖residualBlock ffn x a₁ - residualBlock ffn x a₂‖ ≤
      (1 + (L_ffn : ℝ)) * ‖a₁ - a₂‖ := by
  unfold residualBlock
  have hsub : ((x + a₁) + ffn (x + a₁)) - ((x + a₂) + ffn (x + a₂)) =
      (a₁ - a₂) + (ffn (x + a₁) - ffn (x + a₂)) := by abel
  rw [hsub]
  have hlip : ‖ffn (x + a₁) - ffn (x + a₂)‖ ≤ (L_ffn : ℝ) * ‖a₁ - a₂‖ := by
    have h := hffn.dist_le_mul (x + a₁) (x + a₂)
    simpa [dist_eq_norm, add_sub_add_left_eq_sub] using h
  calc
    ‖(a₁ - a₂) + (ffn (x + a₁) - ffn (x + a₂))‖
        ≤ ‖a₁ - a₂‖ + ‖ffn (x + a₁) - ffn (x + a₂)‖ := norm_add_le _ _
    _ ≤ ‖a₁ - a₂‖ + (L_ffn : ℝ) * ‖a₁ - a₂‖ := add_le_add le_rfl hlip
    _ = (1 + (L_ffn : ℝ)) * ‖a₁ - a₂‖ := by ring

/-- One-layer Transformer residual block head-ablation bound:
ablating heads outside `keep` changes the residual block output by at most
`(1 + L_ffn) * ∑ h ∈ keepᶜ, ‖proj h‖ * B_V h`. -/
theorem residual_block_ablation_bound {H n : ℕ} {L_ffn : NNReal} {ffn : F → F}
    (hffn : LipschitzWith L_ffn ffn)
    (x : F)
    (scores : Fin H → Tensor ℝ [n])
    (mask : Fin H → Tensor Bool [n])
    (values : Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (keep : Finset (Fin H))
    (B_V : Fin H → ℝ)
    (hmask : ∀ h ∈ keepᶜ, ∃ i, (mask h).getScalar i = true)
    (hval : ∀ h ∈ keepᶜ, ∀ i, ‖values h i‖ ≤ B_V h) :
    ‖residualBlock ffn x (multiHeadOutput scores mask values proj) -
      residualBlock ffn x (ablatedMultiHeadOutput scores mask values proj keep)‖ ≤
      (1 + (L_ffn : ℝ)) * (∑ h ∈ keepᶜ, ‖proj h‖ * B_V h) := by
  have hnonneg : 0 ≤ 1 + (L_ffn : ℝ) := by linarith [L_ffn.coe_nonneg]
  calc
    ‖residualBlock ffn x (multiHeadOutput scores mask values proj) -
      residualBlock ffn x (ablatedMultiHeadOutput scores mask values proj keep)‖
        ≤ (1 + (L_ffn : ℝ)) *
            ‖multiHeadOutput scores mask values proj -
              ablatedMultiHeadOutput scores mask values proj keep‖ :=
          residualBlock_perturbation hffn x _ _
    _ ≤ (1 + (L_ffn : ℝ)) * (∑ h ∈ keepᶜ, ‖proj h‖ * B_V h) :=
          mul_le_mul_of_nonneg_left
            (subset_ablation_norm_le scores mask values proj keep B_V hmask hval)
            hnonneg

/-- Exact recurrence for the cumulative perturbation envelope across an `L`-layer residual stack
where layer `t` has branch Lipschitz constant `c t` and pointwise branch perturbation `ε t`:
`E_0 = 0`, `E_{t+1} = (1 + c_t) * E_t + ε_t`. -/
def residualPerturbationEnvelope : (L : ℕ) → (Fin L → ℝ) → (Fin L → ℝ) → ℝ
  | 0, _, _ => 0
  | L + 1, c, ε =>
      (1 + c (Fin.last L)) *
        residualPerturbationEnvelope L (fun t => c t.castSucc) (fun t => ε t.castSucc) +
        ε (Fin.last L)

/-- State trajectory of an `L`-layer residual network `x_{t+1} = x_t + branch_t(x_t)`. -/
def residualTrajectory : (L : ℕ) → (Fin L → F → F) → F → F
  | 0, _, x => x
  | L + 1, branch, x =>
      let prev := residualTrajectory L (fun t => branch t.castSucc) x
      prev + branch (Fin.last L) prev

/-- Nonnegativity of `residualPerturbationEnvelope` when branch Lipschitz constants
and stage perturbations are nonnegative. -/
theorem residualPerturbationEnvelope_nonneg (L : ℕ) (c ε : Fin L → ℝ)
    (hc : ∀ t, 0 ≤ c t) (hε : ∀ t, 0 ≤ ε t) :
    0 ≤ residualPerturbationEnvelope L c ε := by
  induction L with
  | zero => exact le_refl 0
  | succ L ih =>
      unfold residualPerturbationEnvelope
      have hih := ih (fun t => c t.castSucc) (fun t => ε t.castSucc)
        (fun t => hc t.castSucc) (fun t => hε t.castSucc)
      have h1 : 0 ≤ 1 + c (Fin.last L) := by linarith [hc (Fin.last L)]
      exact add_nonneg (mul_nonneg h1 hih) (hε (Fin.last L))

omit [NormedSpace ℝ F] in
/-- **Multilayer Residual Perturbation Stability**: if each residual stage `t : Fin L` has a
branch `branch₁ t` that is `c t`-Lipschitz and differs pointwise from an ablated/perturbed
branch `branch₂ t` by at most `ε t`, then the end-to-end `L`-layer residual trajectories
starting from the same input `x` differ by at most `residualPerturbationEnvelope L c ε`. -/
theorem multilayer_residual_perturbation (L : ℕ)
    (branch₁ branch₂ : Fin L → F → F) (c : Fin L → NNReal) (ε : Fin L → ℝ)
    (hLip : ∀ t, LipschitzWith (c t) (branch₁ t))
    (hPert : ∀ t y, ‖branch₁ t y - branch₂ t y‖ ≤ ε t)
    (x : F) :
    ‖residualTrajectory L branch₁ x - residualTrajectory L branch₂ x‖ ≤
      residualPerturbationEnvelope L (fun t => (c t : ℝ)) ε := by
  induction L with
  | zero =>
      simp [residualTrajectory, residualPerturbationEnvelope]
  | succ L ih =>
      simp only [residualTrajectory, residualPerturbationEnvelope]
      set y₁ := residualTrajectory L (fun t => branch₁ t.castSucc) x
      set y₂ := residualTrajectory L (fun t => branch₂ t.castSucc) x
      have hih := ih
        (fun t => branch₁ t.castSucc) (fun t => branch₂ t.castSucc)
        (fun t => c t.castSucc) (fun t => ε t.castSucc)
        (fun t => hLip t.castSucc) (fun t y => hPert t.castSucc y)
      have hdecomp : (y₁ + branch₁ (Fin.last L) y₁) - (y₂ + branch₂ (Fin.last L) y₂) =
          (y₁ - y₂) + (branch₁ (Fin.last L) y₁ - branch₁ (Fin.last L) y₂) +
            (branch₁ (Fin.last L) y₂ - branch₂ (Fin.last L) y₂) := by abel
      rw [hdecomp]
      have htri1 := norm_add_le
        ((y₁ - y₂) + (branch₁ (Fin.last L) y₁ - branch₁ (Fin.last L) y₂))
        (branch₁ (Fin.last L) y₂ - branch₂ (Fin.last L) y₂)
      have htri2 := norm_add_le (y₁ - y₂) (branch₁ (Fin.last L) y₁ - branch₁ (Fin.last L) y₂)
      have hlip_last : ‖branch₁ (Fin.last L) y₁ - branch₁ (Fin.last L) y₂‖ ≤
          (c (Fin.last L) : ℝ) * ‖y₁ - y₂‖ := by
        simpa [dist_eq_norm] using (hLip (Fin.last L)).dist_le_mul y₁ y₂
      have hpert_last := hPert (Fin.last L) y₂
      have hcomb : ‖y₁ - y₂‖ + (c (Fin.last L) : ℝ) * ‖y₁ - y₂‖ =
          (1 + (c (Fin.last L) : ℝ)) * ‖y₁ - y₂‖ := by ring
      have h1_nonneg : 0 ≤ 1 + (c (Fin.last L) : ℝ) := by
        linarith [(c (Fin.last L)).coe_nonneg]
      have hmul := mul_le_mul_of_nonneg_left hih h1_nonneg
      linarith

/-! ## 4. Statistical Risk Transfer Under Head Ablation & Residual Perturbation -/

/-- Nonnegativity of the head-ablation bound `∑ h ∈ keepᶜ, ‖proj h‖ * B_V h` when
the value bounds `B_V h` are nonnegative on `keepᶜ`. -/
theorem ablationBound_nonneg {H : ℕ}
    (proj : Fin H → (E →L[ℝ] F)) (keep : Finset (Fin H)) (B_V : Fin H → ℝ)
    (hB : ∀ h ∈ keepᶜ, 0 ≤ B_V h) :
    0 ≤ ∑ h ∈ keepᶜ, ‖proj h‖ * B_V h :=
  Finset.sum_nonneg fun h hh => mul_nonneg (norm_nonneg (proj h)) (hB h hh)

/-- Pointwise squared-error risk comparison between the head-ablated multi-head model
and the full multi-head model. -/
theorem ablation_pointwise_sq_error_le {Z : Type*} {H n : ℕ}
    (scores : Z → Fin H → Tensor ℝ [n])
    (mask : Z → Fin H → Tensor Bool [n])
    (values : Z → Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (keep : Finset (Fin H))
    (B_V : Fin H → ℝ)
    (label : Z → F)
    (z : Z)
    (hB : ∀ h ∈ keepᶜ, 0 ≤ B_V h)
    (hmask : ∀ h ∈ keepᶜ, ∃ i, (mask z h).getScalar i = true)
    (hval : ∀ h ∈ keepᶜ, ∀ i, ‖values z h i‖ ≤ B_V h) :
    ‖ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep - label z‖ ^ 2 ≤
      2 * ‖multiHeadOutput (scores z) (mask z) (values z) proj - label z‖ ^ 2 +
        2 * (∑ h ∈ keepᶜ, ‖proj h‖ * B_V h) ^ 2 := by
  have hdiff : ‖ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep -
      multiHeadOutput (scores z) (mask z) (values z) proj‖ ≤
      ∑ h ∈ keepᶜ, ‖proj h‖ * B_V h := by
    rw [norm_sub_rev]
    exact subset_ablation_norm_le (scores z) (mask z) (values z) proj keep B_V hmask hval
  exact sq_norm_le_double
    (ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep)
    (multiHeadOutput (scores z) (mask z) (values z) proj)
    (label z)
    (ablationBound_nonneg proj keep B_V hB)
    hdiff

/-- **Statistical Risk Transfer under Head Ablation** (via `Foundations.Probability.MomentEnvelopes`):
for ANY probability law `P` on observations `Z`, if the full multi-head model's squared prediction
error is `P`-integrable and ablated heads have valid masks and value norms bounded by `B_V h`
almost surely, then the ablated model's squared error is `P`-integrable and satisfies
`P.risk (ablated) ≤ 2 * P.risk (full) + 2 * (∑ h ∈ keepᶜ, ‖proj h‖ * B_V h) ^ 2`. -/
theorem ablation_population_mse_bound {Z : Type*} [MeasurableSpace Z] {H n : ℕ}
    (P : Population Z)
    (scores : Z → Fin H → Tensor ℝ [n])
    (mask : Z → Fin H → Tensor Bool [n])
    (values : Z → Fin H → Fin n → E)
    (proj : Fin H → (E →L[ℝ] F))
    (keep : Finset (Fin H))
    (B_V : Fin H → ℝ)
    (label : Z → F)
    (hB : ∀ h ∈ keepᶜ, 0 ≤ B_V h)
    (hfull : P.IntegrableLoss (fun z =>
      ‖multiHeadOutput (scores z) (mask z) (values z) proj - label z‖ ^ 2))
    (hmeas : AEStronglyMeasurable (fun z =>
      ‖ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep - label z‖ ^ 2) P.law)
    (hmask : ∀ᵐ z ∂P.law, ∀ h ∈ keepᶜ, ∃ i, (mask z h).getScalar i = true)
    (hval : ∀ᵐ z ∂P.law, ∀ h ∈ keepᶜ, ∀ i, ‖values z h i‖ ≤ B_V h) :
    P.IntegrableLoss (fun z =>
      ‖ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep - label z‖ ^ 2) ∧
    P.risk (fun z =>
      ‖ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep - label z‖ ^ 2) ≤
      2 * P.risk (fun z =>
        ‖multiHeadOutput (scores z) (mask z) (values z) proj - label z‖ ^ 2) +
        2 * (∑ h ∈ keepᶜ, ‖proj h‖ * B_V h) ^ 2 := by
  let L_full : Z → ℝ := fun z =>
    ‖multiHeadOutput (scores z) (mask z) (values z) proj - label z‖ ^ 2
  let L_abl : Z → ℝ := fun z =>
    ‖ablatedMultiHeadOutput (scores z) (mask z) (values z) proj keep - label z‖ ^ 2
  let C : ℝ := 2 * (∑ h ∈ keepᶜ, ‖proj h‖ * B_V h) ^ 2
  let bound : Z → ℝ := fun z => 2 * L_full z + C
  have hbound_int : Integrable bound P.law :=
    (hfull.const_mul 2).add (integrable_const C)
  have hae : ∀ᵐ z ∂P.law, 0 ≤ L_abl z ∧ L_abl z ≤ bound z := by
    filter_upwards [hmask, hval] with z hmz hvz
    exact ⟨sq_nonneg _,
      ablation_pointwise_sq_error_le scores mask values proj keep B_V label z hB hmz hvz⟩
  obtain ⟨hint, hle⟩ := risk_le_envelope P L_abl bound hmeas hbound_int hae
  refine ⟨hint, ?_⟩
  have hbound_eval : P.risk bound = 2 * P.risk L_full + C := by
    unfold Population.risk bound
    rw [integral_add (hfull.const_mul 2) (integrable_const C),
      integral_const_mul, integral_const, smul_eq_mul]
    have hprob : P.law.real Set.univ = 1 := by
      simp [Measure.real, measure_univ]
    rw [hprob, one_mul]
  linarith

omit [NormedSpace ℝ F] in
/-- **Population Risk Transfer for an `L`-Layer Residual Transformer under Perturbation/Ablation**:
if the unperturbed `L`-layer residual trajectory has `P`-integrable squared error and each stage
satisfies Lipschitz constant `c t` and perturbation budget `ε t` almost surely, then the perturbed
trajectory's squared error is `P`-integrable and satisfies
`P.risk (perturbed) ≤ 2 * P.risk (unperturbed) + 2 * (residualPerturbationEnvelope L c ε) ^ 2`. -/
theorem multilayer_residual_population_mse_bound {Z : Type*} [MeasurableSpace Z]
    (P : Population Z) (L : ℕ)
    (branch₁ branch₂ : Z → Fin L → F → F)
    (c : Fin L → NNReal) (ε : Fin L → ℝ)
    (input label : Z → F)
    (hε : ∀ t, 0 ≤ ε t)
    (hfull : P.IntegrableLoss (fun z =>
      ‖residualTrajectory L (branch₁ z) (input z) - label z‖ ^ 2))
    (hmeas : AEStronglyMeasurable (fun z =>
      ‖residualTrajectory L (branch₂ z) (input z) - label z‖ ^ 2) P.law)
    (hLip : ∀ᵐ z ∂P.law, ∀ t, LipschitzWith (c t) (branch₁ z t))
    (hPert : ∀ᵐ z ∂P.law, ∀ t y, ‖branch₁ z t y - branch₂ z t y‖ ≤ ε t) :
    P.IntegrableLoss (fun z =>
      ‖residualTrajectory L (branch₂ z) (input z) - label z‖ ^ 2) ∧
    P.risk (fun z =>
      ‖residualTrajectory L (branch₂ z) (input z) - label z‖ ^ 2) ≤
      2 * P.risk (fun z =>
        ‖residualTrajectory L (branch₁ z) (input z) - label z‖ ^ 2) +
        2 * (residualPerturbationEnvelope L (fun t => (c t : ℝ)) ε) ^ 2 := by
  let L_full : Z → ℝ := fun z => ‖residualTrajectory L (branch₁ z) (input z) - label z‖ ^ 2
  let L_pert : Z → ℝ := fun z => ‖residualTrajectory L (branch₂ z) (input z) - label z‖ ^ 2
  let E_env : ℝ := residualPerturbationEnvelope L (fun t => (c t : ℝ)) ε
  have hE_nonneg : 0 ≤ E_env :=
    residualPerturbationEnvelope_nonneg L (fun t => (c t : ℝ)) ε
      (fun t => (c t).coe_nonneg) hε
  let C : ℝ := 2 * E_env ^ 2
  let bound : Z → ℝ := fun z => 2 * L_full z + C
  have hbound_int : Integrable bound P.law :=
    (hfull.const_mul 2).add (integrable_const C)
  have hae : ∀ᵐ z ∂P.law, 0 ≤ L_pert z ∧ L_pert z ≤ bound z := by
    filter_upwards [hLip, hPert] with z hLz hPz
    have hdiff : ‖residualTrajectory L (branch₂ z) (input z) -
        residualTrajectory L (branch₁ z) (input z)‖ ≤ E_env := by
      rw [norm_sub_rev]
      exact multilayer_residual_perturbation L (branch₁ z) (branch₂ z) c ε hLz hPz (input z)
    exact ⟨sq_nonneg _,
      sq_norm_le_double
        (residualTrajectory L (branch₂ z) (input z))
        (residualTrajectory L (branch₁ z) (input z))
        (label z) hE_nonneg hdiff⟩
  obtain ⟨hint, hle⟩ := risk_le_envelope P L_pert bound hmeas hbound_int hae
  refine ⟨hint, ?_⟩
  have hbound_eval : P.risk bound = 2 * P.risk L_full + C := by
    unfold Population.risk bound
    rw [integral_add (hfull.const_mul 2) (integrable_const C),
      integral_const_mul, integral_const, smul_eq_mul]
    have hprob : P.law.real Set.univ = 1 := by
      simp [Measure.real, measure_univ]
    rw [hprob, one_mul]
  linarith

/-! ## 5. First-Class `Problems.TheoremFamily` Records & Kernel-Checked `Dominates` Edges -/

/-- Shared carrier for multi-head subset vs. single-head ablation theorem families. -/
structure MultiHeadAblationCarrier (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H n : ℕ) where
  scores : Fin H → Tensor ℝ [n]
  mask : Fin H → Tensor Bool [n]
  values : Fin H → Fin n → E
  proj : Fin H → (E →L[ℝ] F)
  keep : Finset (Fin H)
  B_V : Fin H → ℝ

/-- First-class `TheoremFamily` for subset multi-head attention ablation. -/
def subsetAblation_theoremFamily (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H n : ℕ) :
    TheoremFamily (MultiHeadAblationCarrier E F H n) where
  region := {c | (∀ h ∈ c.keepᶜ, ∃ i, (c.mask h).getScalar i = true) ∧
      (∀ h ∈ c.keepᶜ, ∀ i, ‖c.values h i‖ ≤ c.B_V h)}
  conclusion := fun c =>
    ‖multiHeadOutput c.scores c.mask c.values c.proj -
      ablatedMultiHeadOutput c.scores c.mask c.values c.proj c.keep‖ ≤
      ∑ h ∈ c.keepᶜ, ‖c.proj h‖ * c.B_V h
  family := .representation
  signature :=
    { observable := .circuitStructure
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc =>
    subset_ablation_norm_le c.scores c.mask c.values c.proj c.keep c.B_V hc.1 hc.2

/-- First-class `TheoremFamily` for single-head attention ablation (specialization `keep = {h₀}ᶜ`). -/
def singleHeadAblation_theoremFamily (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H n : ℕ) (h₀ : Fin H) :
    TheoremFamily (MultiHeadAblationCarrier E F H n) where
  region := {c | c.keep = ({h₀}ᶜ : Finset (Fin H)) ∧
      (∃ i, (c.mask h₀).getScalar i = true) ∧
      (∀ i, ‖c.values h₀ i‖ ≤ c.B_V h₀)}
  conclusion := fun c =>
    ‖multiHeadOutput c.scores c.mask c.values c.proj -
      singleHeadAblatedOutput c.scores c.mask c.values c.proj h₀‖ ≤
      ‖c.proj h₀‖ * c.B_V h₀
  family := .representation
  signature :=
    { observable := .circuitStructure
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc =>
    single_head_ablation_norm_le c.scores c.mask c.values c.proj h₀ hc.2.1 (c.B_V h₀) hc.2.2

/-- **Kernel-Checked Dominance**: subset head ablation dominates single-head ablation. -/
theorem subsetAblation_dominates_singleHeadAblation
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H n : ℕ) (h₀ : Fin H) :
    Dominates
      (subsetAblation_theoremFamily E F H n).toClaimSpec
      (singleHeadAblation_theoremFamily E F H n h₀).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases hc with ⟨hkeep, hmask, hval⟩
    have hcompl : c.keepᶜ = {h₀} := by rw [hkeep, compl_compl]
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · rw [hcompl, Finset.mem_singleton] at hh
      subst hh; exact hmask
    · rw [hcompl, Finset.mem_singleton] at hh
      subst hh; exact hval
  · intro c hc hsub
    rcases hc with ⟨hkeep, _, _⟩
    have hcompl : c.keepᶜ = {h₀} := by rw [hkeep, compl_compl]
    dsimp only [subsetAblation_theoremFamily, singleHeadAblation_theoremFamily,
      singleHeadAblatedOutput] at hsub ⊢
    rw [← hkeep]
    simpa [hcompl] using hsub

/-- Shared carrier for multi-head value perturbation vs. joint Q/K/V logit-and-value stability
(reused directly in `Theorems.Robustness.AttentionLogitStability` to prove strict dominance!). -/
structure MultiHeadPerturbationCarrier (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H n : ℕ) where
  s₁ : Fin H → Tensor ℝ [n]
  s₂ : Fin H → Tensor ℝ [n]
  mask : Fin H → Tensor Bool [n]
  v₁ : Fin H → Fin n → E
  v₂ : Fin H → Fin n → E
  proj : Fin H → (E →L[ℝ] F)
  B_V : Fin H → ℝ
  δ_V : Fin H → ℝ

/-- First-class `TheoremFamily` for fixed-score multi-head value perturbation (`s₁ = s₂`). -/
def multiHeadValuePerturbation_theoremFamily (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H n : ℕ) :
    TheoremFamily (MultiHeadPerturbationCarrier E F H n) where
  region := {c | c.s₁ = c.s₂ ∧
      (∀ h, ∃ i, (c.mask h).getScalar i = true) ∧
      (∀ h i, ‖c.v₁ h i‖ ≤ c.B_V h) ∧
      (∀ h i, ‖c.v₁ h i - c.v₂ h i‖ ≤ c.δ_V h)}
  conclusion := fun c =>
    ‖multiHeadOutput c.s₁ c.mask c.v₁ c.proj - multiHeadOutput c.s₂ c.mask c.v₂ c.proj‖ ≤
      ∑ h : Fin H, ‖c.proj h‖ * c.δ_V h
  family := .representation
  signature :=
    { observable := .perturbationRobustness
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc => by
    rcases hc with ⟨hs, hmask, _, hδ⟩
    rw [← hs]
    exact multiHead_value_perturbation c.s₁ c.mask c.v₁ c.v₂ c.proj c.δ_V hmask hδ

/-- Carrier for `L`-layer residual trajectory perturbation stability. -/
structure MultilayerResidualCarrier (F : Type*) [NormedAddCommGroup F] (L : ℕ) where
  branch₁ : Fin L → F → F
  branch₂ : Fin L → F → F
  c : Fin L → NNReal
  ε : Fin L → ℝ
  x : F

/-- First-class `TheoremFamily` for `L`-layer residual stack perturbation propagation. -/
def multilayerResidualPerturbation_theoremFamily (F : Type*) [NormedAddCommGroup F] (L : ℕ) :
    TheoremFamily (MultilayerResidualCarrier F L) where
  region := {r | (∀ t, LipschitzWith (r.c t) (r.branch₁ t)) ∧
      (∀ t y, ‖r.branch₁ t y - r.branch₂ t y‖ ≤ r.ε t)}
  conclusion := fun r =>
    ‖residualTrajectory L r.branch₁ r.x - residualTrajectory L r.branch₂ r.x‖ ≤
      residualPerturbationEnvelope L (fun t => (r.c t : ℝ)) r.ε
  family := .representation
  signature :=
    { observable := .perturbationRobustness
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := fun r hr =>
    multilayer_residual_perturbation L r.branch₁ r.branch₂ r.c r.ε hr.1 hr.2 r.x

/-- Carrier for `Objects.Setup` + `Objects.Architecture.ArchCut` population risk transfer. -/
structure ArchCutRiskCarrier {U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D]
    (ps ins outs : List Spec.Shape) (t : Arch ps ins outs) where
  setup : Setup (TorchLean.TensorPack ℝ ins) (TorchLean.TensorPack ℝ outs)
    (TorchLean.TensorPack ℝ outs) (TorchLean.TensorPack ℝ ps) U T D
  cut : ArchCut t
  interv : TorchLean.TensorPack ℝ cut.mid → TorchLean.TensorPack ℝ cut.mid
  param : TorchLean.TensorPack ℝ ps
  ε : ℝ

/-- First-class `TheoremFamily` for `ArchCut` circuit-ablation population MSE transfer on
`Objects.Setup` and `Objects.Derived.archCutAblatedEnnRisk`. -/
def archCutAblationRisk_theoremFamily {U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D]
    (ps ins outs : List Spec.Shape) (t : Arch ps ins outs) :
    TheoremFamily (ArchCutRiskCarrier (U := U) (T := T) (D := D) ps ins outs t) where
  region := {r | IsProbabilityMeasure (dataLaw r.setup) ∧
      r.setup.model = t.eval ∧
      (∀ o y, r.setup.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal)) ∧
      0 ≤ r.ε ∧
      (∀ x, r.cut.ablationEffect r.interv r.param x ≤ r.ε) ∧
      AEMeasurable (pointLossENN r.setup r.param) (dataLaw r.setup)}
  conclusion := fun r =>
    archCutAblatedEnnRisk r.setup r.cut r.interv r.param ≤
      2 * ennRisk r.setup r.param + ENNReal.ofReal (2 * r.ε ^ 2)
  family := .representation
  signature :=
    { observable := .circuitStructure
      operator := .sensitivityShift
      quantifier := .expectation
      modality := .upper }
  proved := fun r hr => by
    rcases hr with ⟨hprob, hmodel, hloss, hε, heff, hmeas⟩
    have := hprob
    exact archCut_ablation_ennRisk_bound r.setup hmodel hloss r.cut r.interv r.param hε heff hmeas

end OpenTheory.Theorems.Representation.AttentionAblation
