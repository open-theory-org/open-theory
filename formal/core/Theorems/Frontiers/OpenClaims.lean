import Objects.Architecture.Components
import Objects.Architecture.EuclideanPack
import Objects.Metrics
import Assumptions.Lattice
import Problems.Taxonomy
import Problems.Dominance
import Theorems.Generalization.MLPFixedDesign
import Theorems.Generalization.StabilityTransfer
import Theorems.Generalization.PlateauEndToEnd
import Theorems.Representation.ContinuousFeatureLearning
import Theorems.Instances.SparseParity.FeatureLearning
import Theorems.Instances.ModArith.Master
import Theorems.Instances.ModArith.ExpandedMaster
import StatLean.StatisticalLearning.Core.Defs

/-! # Unified 11-Target Zero-`sorry` `Problems.OpenClaim` Frontier

Layer 5 (`Theorems.Frontiers.OpenClaims`) is the canonical home for the unified open-frontier
targets of OpenTheory — every single target is a first-class zero-`sorry` `Problems.OpenClaim`
carrying a kernel-proved Tier-A non-vacuity witness (`nonvacuous : Witnessed region`):

* **Section 1 — Relocated & Re-grounded General Deep-Learning Open Claims (3 targets)**,
  replacing the legacy `OpenFrontier_*` definitions from `Atlas/Generative/PredictiveTheoryMaster.lean`
  directly on the Stage 2/3 canonical spine (`Objects.Architecture.Zoo.deepMlp`, `EuclideanPack`,
  `MLPFixedDesign.SmoothTwoLayerMLP`, `ContinuousFeatureLearning.IsIsotropicPop`,
  `Objects.Metrics.wasserstein1`, `StabilityTransfer.MetricLipschitzStable`):
  1. `openClaim_nonContractive_deepMLP_randomDesign_generalization` (Family: `generalization`):
     dimension-free `O(L log(1/δ) / ε²)` random-design generalization & excess-risk bound for
     non-contractive depth-`L` (`L ≥ 3`) ReLU MLPs (`Zoo.deepMlp .relu`) without `nonlinearRate < 1`
     or global PL curvature;
  2. `openClaim_continuousMultiIndex_jointMultiStepSGD` (Family: `representation`):
     distribution-independent `O(d · (r m)^α / (ε² δ))` recovery of continuous `r`-dimensional
     smooth multi-index teachers on isotropic `ℝ^d` by `SmoothTwoLayerMLP`;
  3. **Wasserstein-1 Trained-Learner Stability Transfer Tightness**:
     - **Kernel-proved resolution of the unconstrained existential bound**
       (`wasserstein1_metricLipschitzStable_tight` / `wasserstein1_unconstrained_tightness_theoremFamily`):
       proves with exact constant `c = 1` via Dirac distributions `δ_0, δ_ε` and linear averaging
       that unconstrained `MetricLipschitzStable` learners saturate `((L_z : ℝ) + C / wd) * ε`
       under `Objects.Metrics.wasserstein1 ρ ρ' ≤ ENNReal.ofReal ε`;
     - **`openClaim_wasserstein1_stabilityTransfer_minimaxLower`** (Family: `limits`):
       the genuinely open **non-atomic `wd`-regularized-ERM** minimax tightness target ruling out
       atomic Dirac degeneracies (`NullSingletonClass ρ ∧ NullSingletonClass ρ'`) and grounding `wd` operationally via
       `IsRegularizedERM` on `[0, 1]`-bounded `L_z`-Lipschitz losses.
* **Section 2 — Unified 11-Target Zero-`sorry` Open-Claim Catalog**:
  Re-exports all **11** `Problems.OpenClaim`s across General DL (3), Singular Learning Theory (2),
  Sparse Parity (1), and Modular Arithmetic (5), proves `all_11_openClaims_nonvacuous`, and
  collects all kernel-checked open-claim monotonicity / dominance edges.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open TorchLean
open OpenTheory.Objects.Architecture
open OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Generalization.SurrogateCalibration
open OpenTheory.Theorems.Generalization.StabilityTransfer
open OpenTheory.Theorems.Generalization.PlateauEndToEnd
open OpenTheory.Theorems.Representation.ContinuousFeatureLearning
open scoped ENNReal NNReal BigOperators

namespace OpenTheory.Theorems.Frontiers.OpenClaims

/-! ## Section 1: Relocated & Re-grounded General Deep-Learning Open Claims -/

/-! ### 1.1 Non-Contractive Deep ReLU MLP Random-Design Generalization -/

/-- Parameter regime `(d, L, width)` for arbitrary-depth (`L ≥ 3`) non-contractive ReLU MLPs
represented directly in the canonical architecture grammar `Objects.Architecture.Zoo.deepMlp`. -/
structure NonContractiveDeepMLPRegime where
  d : ℕ
  L : ℕ
  width : ℕ

/-- Admissible regime for deep (`L ≥ 3`) ReLU MLPs with positive input dimension and hidden width. -/
def nonContractiveDeepMLPRegion : Set NonContractiveDeepMLPRegime :=
  {cfg | 1 ≤ cfg.d ∧ 3 ≤ cfg.L ∧ 1 ≤ cfg.width}

/-- **Tier-A kernel-proved non-vacuity witness** for `nonContractiveDeepMLPRegion`:
realized at `(d = 2, L = 3, width = 4)`. -/
theorem nonContractiveDeepMLPRegion_witnessed : Witnessed nonContractiveDeepMLPRegion :=
  ⟨⟨2, 3, 4⟩, by norm_num, by norm_num, by norm_num⟩

/-- Scalar forward evaluation of `Objects.Architecture.Zoo.deepMlp .relu d (List.replicate L width) 1`
at parameter pack `θ` and input `x : Fin d → ℝ`. -/
def deepReluMLPEval (cfg : NonContractiveDeepMLPRegime)
    (θ : TensorPack ℝ (Zoo.deepMlpParams cfg.d (List.replicate cfg.L cfg.width) 1))
    (x : Fin cfg.d → ℝ) : ℝ :=
  Tensor.getScalar
    ((Zoo.deepMlp .relu cfg.d (List.replicate cfg.L cfg.width) 1).apply θ (Torch.vector x)) 0

/-- Clipped squared loss `min 1 ((ŷ - y)²)` valued in `[0, 1]`. -/
def clippedSqLoss (yhat y : ℝ) : ℝ :=
  min 1 ((yhat - y) ^ 2)

/-- Dimension-free `O(L log(1/δ) / ε²)` random-design generalization & excess-risk conclusion
for a distribution-independent learner returning a `Zoo.deepMlp .relu` parameter pack against
all unit-Euclidean-norm (`‖θ‖ ≤ 1`) deep ReLU MLP comparators on unit-ball inputs. -/
def nonContractiveDeepMLPConclusion (C : ℝ) (cfg : NonContractiveDeepMLPRegime) : Prop :=
  ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
  ∀ (n : ℕ), C * (cfg.L : ℝ) * Real.log (1 / δ) / ε ^ 2 ≤ (n : ℝ) →
  ∃ (train : (Fin n → (Fin cfg.d → ℝ) × ℝ) →
      TensorPack ℝ (Zoo.deepMlpParams cfg.d (List.replicate cfg.L cfg.width) 1)),
    ∀ (P : Measure ((Fin cfg.d → ℝ) × ℝ)) [IsProbabilityMeasure P],
      (∀ᵐ z ∂P, ‖z.1‖ ≤ 1) →
      StatLean.StatisticalLearning.sampleLaw P n
        {S | ε < |∫ z, clippedSqLoss (deepReluMLPEval cfg (train S) z.1) z.2 ∂P -
              (1 / (n : ℝ)) * ∑ i : Fin n,
                clippedSqLoss (deepReluMLPEval cfg (train S) (S i).1) (S i).2| ∨
            ∃ θ : TensorPack ℝ (Zoo.deepMlpParams cfg.d (List.replicate cfg.L cfg.width) 1),
              ‖θ‖ ≤ 1 ∧
              ∫ z, clippedSqLoss (deepReluMLPEval cfg θ z.1) z.2 ∂P + ε <
                ∫ z, clippedSqLoss (deepReluMLPEval cfg (train S) z.1) z.2 ∂P} ≤
      ENNReal.ofReal δ

/-- **First-Class Zero-`sorry` `Problems.OpenClaim` 1** (relocated & re-grounded from legacy
`OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization`): dimension-free
`C * L * log(1/δ) / ε²` random-design generalization and excess-risk recovery for non-contractive
deep (`L ≥ 3`) ReLU MLPs (`Objects.Architecture.Zoo.deepMlp .relu`) without assuming
`nonlinearRate < 1` or global PL curvature. -/
def openClaim_nonContractive_deepMLP_randomDesign_generalization (C : ℝ) :
    OpenClaim NonContractiveDeepMLPRegime where
  id := "OpenFrontier.GeneralDL.NonContractiveDeepMLPRandomDesignGeneralization"
  region := nonContractiveDeepMLPRegion
  conclusion := nonContractiveDeepMLPConclusion C
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  nonvacuous := nonContractiveDeepMLPRegion_witnessed
  description :=
    "Dimension-free O(L log(1/δ) / ε²) random-design generalization gap and unit-norm excess " ++
    "clipped squared risk for a distribution-independent learner over Objects.Architecture.Zoo.deepMlp " ++
    ".relu (L ≥ 3) on unit-ball inputs, without assuming nonlinearRate < 1 or global PL curvature."

/-- Exact uniform open-frontier `Prop` for non-contractive deep ReLU MLP generalization. -/
def OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d L width : ℕ), 1 ≤ d → 3 ≤ L → 1 ≤ width →
      nonContractiveDeepMLPConclusion C ⟨d, L, width⟩

/-- Exact equivalence between the uniform `Prop` conjecture and existence of a universal constant
`C > 0` resolving `openClaim_nonContractive_deepMLP_randomDesign_generalization C`. -/
theorem openFrontier_nonContractiveDeepMLP_iff_exists_C_holds :
    OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization ↔
      ∃ C : ℝ, 0 < C ∧
        Holds (openClaim_nonContractive_deepMLP_randomDesign_generalization C).region
          (openClaim_nonContractive_deepMLP_randomDesign_generalization C).conclusion := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun cfg hcfg => h cfg.d cfg.L cfg.width hcfg.1 hcfg.2.1 hcfg.2.2⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun d L width hd hL hw => h ⟨d, L, width⟩ ⟨hd, hL, hw⟩⟩

/-- **Kernel-checked monotonicity dominance**: a smaller sample-complexity constant `C₁ ≤ C₂`
strictly strengthens `openClaim_nonContractive_deepMLP_randomDesign_generalization`. -/
theorem openClaim_nonContractiveDeepMLP_monotone_C {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    Dominates
      (openClaim_nonContractive_deepMLP_randomDesign_generalization C₁).toClaimSpec
      (openClaim_nonContractive_deepMLP_randomDesign_generalization C₂).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun cfg _ h1 ε δ hε hδ hδ1 n hn => h1 hε hδ hδ1 n ?_⟩
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
  have hfac : 0 ≤ (cfg.L : ℝ) * Real.log (1 / δ) / ε ^ 2 := by positivity
  have hle : C₁ * (cfg.L : ℝ) * Real.log (1 / δ) / ε ^ 2 ≤
      C₂ * (cfg.L : ℝ) * Real.log (1 / δ) / ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right hC hfac
    simpa only [mul_div_assoc, mul_assoc] using this
  exact hle.trans hn

/-! ### 1.2 Continuous Multi-Index Recovery by Smooth Two-Layer MLPs -/

/-- Parameter regime `(d, m, r)` for continuous `r`-dimensional multi-index recovery in `ℝ^d`
using a width-`m` smooth two-layer MLP (`MLPFixedDesign.SmoothTwoLayerMLP`). -/
structure ContinuousMultiIndexRegime where
  d : ℕ
  m : ℕ
  r : ℕ

/-- Admissible multi-index regime `1 ≤ r ≤ d` and `1 ≤ m`. -/
def continuousMultiIndexRegion : Set ContinuousMultiIndexRegime :=
  {cfg | 1 ≤ cfg.r ∧ cfg.r ≤ cfg.d ∧ 1 ≤ cfg.m}

/-- **Tier-A kernel-proved non-vacuity witness** for `continuousMultiIndexRegion`:
realized at `(d = 4, m = 8, r = 2)`. -/
theorem continuousMultiIndexRegion_witnessed : Witnessed continuousMultiIndexRegion :=
  ⟨⟨4, 8, 2⟩, by norm_num, by norm_num, by norm_num⟩

/-- Bounded-weight 1-Lipschitz teacher predicate for a continuous `r`-index target
`teacher : SmoothTwoLayerMLP r m`. -/
def IsBoundedSmoothTeacher {r m : ℕ} (teacher : SmoothTwoLayerMLP r m) : Prop :=
  (∀ i j, |teacher.W₁ i j| ≤ 1) ∧
  (∀ i, |teacher.W₂ 0 i| ≤ 1) ∧
  LipschitzWith 1 teacher.σ ∧
  teacher.σ 0 = 0

/-- Distribution-independent `O(d · (r m)^α / (ε² δ))` recovery conclusion for continuous
`r`-dimensional smooth multi-index targets on isotropic `ℝ^d` (`IsIsotropicPop P_X`). -/
def continuousMultiIndexConclusion (C : ℝ) (α_exp : ℕ) (cfg : ContinuousMultiIndexRegime) : Prop :=
  ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
  ∀ (n : ℕ), C * (cfg.d : ℝ) * (((cfg.r * cfg.m : ℕ) : ℝ) ^ α_exp) / (ε ^ 2 * δ) ≤ (n : ℝ) →
  ∃ (net_train : (Fin n → (Fin cfg.d → ℝ) × ℝ) → SmoothTwoLayerMLP cfg.d cfg.m),
    ∀ (P_X : Measure (Fin cfg.d → ℝ)) [IsProbabilityMeasure P_X],
      IsIsotropicPop P_X →
      ∀ (U : Matrix (Fin cfg.r) (Fin cfg.d) ℝ), U * U.transpose = 1 →
      ∀ (teacher : SmoothTwoLayerMLP cfg.r cfg.m), IsBoundedSmoothTeacher teacher →
        StatLean.StatisticalLearning.sampleLaw
          (P_X.map (fun x => (x, teacher.forward (U.mulVec x)))) n
          {S | ε < ∫ x, ((net_train S).forward x - teacher.forward (U.mulVec x)) ^ 2 ∂P_X} ≤
        ENNReal.ofReal δ

/-- **First-Class Zero-`sorry` `Problems.OpenClaim` 2** (relocated & re-grounded from legacy
`OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD`): distribution-independent recovery of
arbitrary bounded smooth `r`-dimensional multi-index targets on isotropic `ℝ^d` in
`O(d · (r m)^α / (ε² δ))` samples by `SmoothTwoLayerMLP`. -/
def openClaim_continuousMultiIndex_jointMultiStepSGD (C : ℝ) (α_exp : ℕ) :
    OpenClaim ContinuousMultiIndexRegime where
  id := "OpenFrontier.GeneralDL.ContinuousMultiIndexJointMultiStepSGD"
  region := continuousMultiIndexRegion
  conclusion := continuousMultiIndexConclusion C α_exp
  family := .representation
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  nonvacuous := continuousMultiIndexRegion_witnessed
  description :=
    "Distribution-independent O(d · (r m)^α / (ε² δ)) sample complexity for a SmoothTwoLayerMLP " ++
    "learner recovering arbitrary bounded smooth r-dimensional multi-index teachers on isotropic " ++
    "ℝ^d (ContinuousFeatureLearning.IsIsotropicPop), generalizing one-step μP / stagewise recovery."

/-- Exact uniform open-frontier `Prop` for continuous multi-index recovery. -/
def OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD : Prop :=
  ∃ (C : ℝ) (α_exp : ℕ), 0 < C ∧
    ∀ (d m r : ℕ), 1 ≤ r → r ≤ d → 1 ≤ m →
      continuousMultiIndexConclusion C α_exp ⟨d, m, r⟩

/-- Exact equivalence between the uniform `Prop` conjecture and resolving
`openClaim_continuousMultiIndex_jointMultiStepSGD C α_exp` for some `(C > 0, α_exp)`. -/
theorem openFrontier_continuousMultiIndex_iff_exists_holds :
    OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD ↔
      ∃ (C : ℝ) (α_exp : ℕ), 0 < C ∧
        Holds (openClaim_continuousMultiIndex_jointMultiStepSGD C α_exp).region
          (openClaim_continuousMultiIndex_jointMultiStepSGD C α_exp).conclusion := by
  constructor
  · rintro ⟨C, α_exp, hC, h⟩
    exact ⟨C, α_exp, hC, fun cfg hcfg => h cfg.d cfg.m cfg.r hcfg.1 hcfg.2.1 hcfg.2.2⟩
  · rintro ⟨C, α_exp, hC, h⟩
    exact ⟨C, α_exp, hC, fun d m r hr hrd hm => h ⟨d, m, r⟩ ⟨hr, hrd, hm⟩⟩

/-- **Kernel-checked monotonicity dominance**: smaller constant `C₁ ≤ C₂` and smaller exponent
`α₁ ≤ α₂` dominate in `openClaim_continuousMultiIndex_jointMultiStepSGD`. -/
theorem openClaim_continuousMultiIndex_monotone {C₁ C₂ : ℝ} {α₁ α₂ : ℕ}
    (hC0 : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hα : α₁ ≤ α₂) :
    Dominates
      (openClaim_continuousMultiIndex_jointMultiStepSGD C₁ α₁).toClaimSpec
      (openClaim_continuousMultiIndex_jointMultiStepSGD C₂ α₂).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun cfg hcfg h1 ε δ hε hδ n hn => h1 hε hδ n ?_⟩
  have hrm1 : (1 : ℝ) ≤ ((cfg.r * cfg.m : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by have := hcfg.1; omega))
      (Nat.pos_of_ne_zero (by have := hcfg.2.2; omega))
  have hpow : ((cfg.r * cfg.m : ℕ) : ℝ) ^ α₁ ≤ ((cfg.r * cfg.m : ℕ) : ℝ) ^ α₂ :=
    pow_le_pow_right₀ hrm1 hα
  have hnum : C₁ * (cfg.d : ℝ) * (((cfg.r * cfg.m : ℕ) : ℝ) ^ α₁) ≤
      C₂ * (cfg.d : ℝ) * (((cfg.r * cfg.m : ℕ) : ℝ) ^ α₂) := by
    have h1' : C₁ * (cfg.d : ℝ) ≤ C₂ * (cfg.d : ℝ) :=
      mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
    exact mul_le_mul h1' hpow (by positivity) (mul_nonneg (hC0.trans hC) (Nat.cast_nonneg _))
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hn

/-! ### 1.3 Wasserstein-1 Stability Transfer: Kernel-Proved Unconstrained Tightness & Regularized-ERM Minimax Open Claim -/

private lemma abs_min_sub_min_le_right (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_le]
  constructor
  · have h1 : min c b - |a - b| ≤ min c a := by
      refine le_min ?_ ?_
      · linarith [min_le_left c b, abs_nonneg (a - b)]
      · linarith [min_le_right c b, neg_abs_le (a - b)]
    linarith
  · have h2 : min c a - |a - b| ≤ min c b := by
      refine le_min ?_ ?_
      · linarith [min_le_left c a, abs_nonneg (a - b)]
      · linarith [min_le_right c a, le_abs_self (a - b)]
    linarith

private lemma abs_max_sub_max_le_right (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [abs_le]
  constructor
  · have h1 : max c b ≤ max c a + |a - b| := by
      refine max_le ?_ ?_
      · linarith [le_max_left c a, abs_nonneg (a - b)]
      · linarith [le_max_right c a, neg_abs_le (a - b)]
    linarith
  · have h2 : max c a ≤ max c b + |a - b| := by
      refine max_le ?_ ?_
      · linarith [le_max_left c b, abs_nonneg (a - b)]
      · linarith [le_max_right c b, le_abs_self (a - b)]
    linarith

private lemma sampleLaw_dirac {Z : Type*} [MeasurableSpace Z] (a : Z) (n : ℕ) :
    StatLean.StatisticalLearning.sampleLaw (Measure.dirac a) n =
      Measure.dirac (fun _ : Fin n => a) := by
  unfold StatLean.StatisticalLearning.sampleLaw
  exact (Measure.pi_eq (μ := fun _ : Fin n => Measure.dirac a) fun s hs => by
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases h : (fun _ : Fin n => a) ∈ Set.univ.pi s
    · have hall : ∀ i : Fin n, a ∈ s i := fun i => h i (Set.mem_univ i)
      rw [Set.indicator_of_mem h]
      simp only [Pi.one_apply]
      symm
      exact Finset.prod_eq_one fun i _ => by
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hall i), Pi.one_apply]
    · rw [Set.indicator_of_notMem h]
      have hex : ∃ i : Fin n, a ∉ s i := by
        by_contra hall
        push Not at hall
        exact h fun i _ => hall i
      obtain ⟨i, hi⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]))

private lemma wasserstein1_dirac_le (a b : ℝ) :
    Objects.Metrics.wasserstein1 (Measure.dirac a) (Measure.dirac b) ≤
      ENNReal.ofReal |a - b| := by
  have hc : Probability.IsCoupling (Measure.dirac a) (Measure.dirac b)
      ((Measure.dirac a).prod (Measure.dirac b)) :=
    Probability.isCoupling_prod (Measure.dirac a) (Measure.dirac b)
  calc Objects.Metrics.wasserstein1 (Measure.dirac a) (Measure.dirac b)
      ≤ ∫⁻ p, edist p.1 p.2 ∂((Measure.dirac a).prod (Measure.dirac b)) :=
        Probability.wasserstein1_le_of_coupling hc
    _ = ∫⁻ p, edist p.1 p.2 ∂(Measure.dirac (a, b)) := by
        rw [Measure.dirac_prod_dirac]
    _ = edist a b := by
        rw [lintegral_dirac' _ (measurable_edist)]
    _ = ENNReal.ofReal |a - b| := by
        rw [edist_dist, Real.dist_eq]

/-- Regime tuple `(n, L_z, C, wd, ε)` for Wasserstein-1 trained-learner stability transfer
tightness bounds. -/
structure Wasserstein1TransferRegime where
  n : ℕ
  L_z : NNReal
  C : ℝ
  wd : ℝ
  ε : ℝ

/-- Positive parameter regime `1 ≤ n, 0 < L_z, 0 < C, 0 < wd, 0 < ε`. -/
def wasserstein1TransferPosRegion : Set Wasserstein1TransferRegime :=
  {cfg | 1 ≤ cfg.n ∧ 0 < (cfg.L_z : ℝ) ∧ 0 < cfg.C ∧ 0 < cfg.wd ∧ 0 < cfg.ε}

/-- **Kernel-Proved Exact Constant `c = 1` Unconstrained Tightness of `trained_learner_wasserstein1_near_transfer`**:
For EVERY `(n ≥ 1, L_z > 0, C > 0, wd > 0, ε > 0)`, there exist probability measures `ρ, ρ'` on `ℝ`
(`δ_0, δ_ε`), a jointly measurable `[0, M]`-bounded globally `L_z`-Lipschitz loss `loss`, and a
`MetricLipschitzStable A loss (C / (n * wd))` learner `A` with
`Objects.Metrics.wasserstein1 ρ ρ' ≤ ENNReal.ofReal ε` (hence finite!) achieving the exact
transfer gap `((L_z : ℝ) + C / wd) * ε` — completely resolving the unconstrained existential
tightness bound from legacy `PredictiveTheoryMaster.lean` with zero `sorry` and constant `c = 1`! -/
theorem wasserstein1_metricLipschitzStable_tight (cfg : Wasserstein1TransferRegime)
    (hcfg : cfg ∈ wasserstein1TransferPosRegion) :
    ∃ (ρ ρ' : Measure ℝ) (_ : IsProbabilityMeasure ρ) (_ : IsProbabilityMeasure ρ')
      (A : (Fin cfg.n → ℝ) → ℝ) (loss : ℝ → ℝ → ℝ) (B : ℝ),
      0 < B ∧
      Measurable (fun p : (Fin cfg.n → ℝ) × ℝ => loss (A p.1) p.2) ∧
      (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) ∧
      (∀ θ, LipschitzWith cfg.L_z (loss θ)) ∧
      MetricLipschitzStable A loss (cfg.C / ((cfg.n : ℝ) * cfg.wd)) ∧
      Objects.Metrics.wasserstein1 ρ ρ' ≤ ENNReal.ofReal cfg.ε ∧
      ((cfg.L_z : ℝ) + cfg.C / cfg.wd) * cfg.ε ≤
        |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' cfg.n) -
          ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw ρ cfg.n)| := by
  obtain ⟨hn, hLz, hC, hwd, hε⟩ := hcfg
  have hnR : (0 : ℝ) < (cfg.n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  let M : ℝ := ((cfg.L_z : ℝ) + cfg.C / cfg.wd) * cfg.ε
  have hM : 0 < M := by dsimp only [M]; positivity
  let A : (Fin cfg.n → ℝ) → ℝ := fun S => (cfg.C / ((cfg.n : ℝ) * cfg.wd)) * ∑ i : Fin cfg.n, S i
  let loss : ℝ → ℝ → ℝ := fun θ z => max 0 (min M ((cfg.L_z : ℝ) * z + θ))
  refine ⟨Measure.dirac 0, Measure.dirac cfg.ε, inferInstance, inferInstance, A, loss, M, hM,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hA_meas : Measurable A :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    have hlin : Measurable (fun p : (Fin cfg.n → ℝ) × ℝ => (cfg.L_z : ℝ) * p.2 + A p.1) :=
      (measurable_const.mul measurable_snd).add (hA_meas.comp measurable_fst)
    exact measurable_const.max (measurable_const.min hlin)
  · intro θ z
    exact ⟨le_max_left _ _, max_le hM.le (min_le_left _ _)⟩
  · intro θ
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [Real.dist_eq, Real.dist_eq]
    calc |loss θ z₁ - loss θ z₂|
        ≤ |min M ((cfg.L_z : ℝ) * z₁ + θ) - min M ((cfg.L_z : ℝ) * z₂ + θ)| :=
          abs_max_sub_max_le_right 0 _ _
      _ ≤ |((cfg.L_z : ℝ) * z₁ + θ) - ((cfg.L_z : ℝ) * z₂ + θ)| :=
          abs_min_sub_min_le_right M _ _
      _ = (cfg.L_z : ℝ) * |z₁ - z₂| := by
          have : ((cfg.L_z : ℝ) * z₁ + θ) - ((cfg.L_z : ℝ) * z₂ + θ) =
              (cfg.L_z : ℝ) * (z₁ - z₂) := by ring
          rw [this, abs_mul, abs_of_pos hLz]
  · intro S i z' z
    have hsum_diff : (∑ j : Fin cfg.n, S j) - (∑ j : Fin cfg.n, ReplaceOneDataset S i z' j) =
        S i - z' := by
      have hupd : ∑ j : Fin cfg.n, ReplaceOneDataset S i z' j =
          z' + ∑ j ∈ Finset.univ.erase i, S j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ReplaceOneDataset, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      have horig : ∑ j : Fin cfg.n, S j = S i + ∑ j ∈ Finset.univ.erase i, S j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      linarith
    have hAdiff : A S - A (ReplaceOneDataset S i z') =
        (cfg.C / ((cfg.n : ℝ) * cfg.wd)) * (S i - z') := by
      dsimp only [A]
      rw [← mul_sub, hsum_diff]
    calc |loss (A S) z - loss (A (ReplaceOneDataset S i z')) z|
        ≤ |min M ((cfg.L_z : ℝ) * z + A S) -
            min M ((cfg.L_z : ℝ) * z + A (ReplaceOneDataset S i z'))| :=
          abs_max_sub_max_le_right 0 _ _
      _ ≤ |((cfg.L_z : ℝ) * z + A S) -
            ((cfg.L_z : ℝ) * z + A (ReplaceOneDataset S i z'))| :=
          abs_min_sub_min_le_right M _ _
      _ = |A S - A (ReplaceOneDataset S i z')| := by ring_nf
      _ = (cfg.C / ((cfg.n : ℝ) * cfg.wd)) * dist (S i) z' := by
          rw [hAdiff, abs_mul, abs_of_pos (by positivity), Real.dist_eq]
  · calc Objects.Metrics.wasserstein1 (Measure.dirac (0 : ℝ)) (Measure.dirac cfg.ε)
        ≤ ENNReal.ofReal |(0 : ℝ) - cfg.ε| := wasserstein1_dirac_le 0 cfg.ε
      _ = ENNReal.ofReal cfg.ε := by rw [zero_sub, abs_neg, abs_of_pos hε]
  · rw [sampleLaw_dirac, sampleLaw_dirac, integral_dirac, integral_dirac]
    unfold StatLean.StatisticalLearning.risk
    rw [integral_dirac, integral_dirac]
    have hA0 : A (fun _ : Fin cfg.n => (0 : ℝ)) = 0 := by simp [A]
    have hAε : A (fun _ : Fin cfg.n => cfg.ε) = (cfg.C / cfg.wd) * cfg.ε := by
      dsimp only [A]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR.ne', hwd.ne']
    have hloss0 : loss (A (fun _ : Fin cfg.n => (0 : ℝ))) 0 = 0 := by
      rw [hA0]
      simp only [loss, mul_zero, add_zero]
      rw [min_eq_right hM.le, max_self]
    have hlossε : loss (A (fun _ : Fin cfg.n => cfg.ε)) cfg.ε = M := by
      rw [hAε]
      have hlin : (cfg.L_z : ℝ) * cfg.ε + (cfg.C / cfg.wd) * cfg.ε = M := by
        dsimp only [M]; ring
      simp only [loss, hlin, min_self, max_eq_right hM.le]
    rw [hloss0, hlossε, sub_zero, abs_of_pos hM]

/-- **`Problems.TheoremFamily` (Unconstrained Wasserstein-1 Transfer Tightness)**:
exact constant `c = 1` matching lower bound for `StabilityTransfer.trained_learner_wasserstein1_near_transfer`
over arbitrary `MetricLipschitzStable` learners. -/
def wasserstein1_unconstrained_tightness_theoremFamily :
    TheoremFamily Wasserstein1TransferRegime where
  region := wasserstein1TransferPosRegion
  conclusion := fun cfg =>
    ∃ (ρ ρ' : Measure ℝ) (_ : IsProbabilityMeasure ρ) (_ : IsProbabilityMeasure ρ')
      (A : (Fin cfg.n → ℝ) → ℝ) (loss : ℝ → ℝ → ℝ) (B : ℝ),
      0 < B ∧
      Measurable (fun p : (Fin cfg.n → ℝ) × ℝ => loss (A p.1) p.2) ∧
      (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) ∧
      (∀ θ, LipschitzWith cfg.L_z (loss θ)) ∧
      MetricLipschitzStable A loss (cfg.C / ((cfg.n : ℝ) * cfg.wd)) ∧
      Objects.Metrics.wasserstein1 ρ ρ' ≤ ENNReal.ofReal cfg.ε ∧
      ((cfg.L_z : ℝ) + cfg.C / cfg.wd) * cfg.ε ≤
        |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' cfg.n) -
          ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw ρ cfg.n)|
  family := .limits
  signature :=
    { observable := .stabilityOrPrivacy
      operator := .valueBound
      quantifier := .minimax
      modality := .lower }
  proved := fun cfg hcfg => wasserstein1_metricLipschitzStable_tight cfg hcfg

/-- Operational `wd`-regularized empirical risk minimizer predicate on 1D parameter space `ℝ`. -/
def IsRegularizedERM {n : ℕ} (wd : ℝ) (loss : ℝ → ℝ → ℝ) (A : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (S : Fin n → ℝ) (θ : ℝ),
    (1 / (n : ℝ)) * (∑ i : Fin n, loss (A S) (S i)) + (wd / 2) * (A S) ^ 2 ≤
      (1 / (n : ℝ)) * (∑ i : Fin n, loss θ (S i)) + (wd / 2) * θ ^ 2

/-- Admissible normalized regime for the genuinely open **non-atomic `wd`-regularized-ERM**
Wasserstein-1 transfer minimax lower bound (`((L_z : ℝ) + C / wd) * ε ≤ 1` ensures compatibility
with `[0, 1]`-bounded losses). -/
def wasserstein1MinimaxRegion : Set Wasserstein1TransferRegime :=
  {cfg | 1 ≤ cfg.n ∧ 0 < (cfg.L_z : ℝ) ∧ 0 < cfg.C ∧ 0 < cfg.wd ∧ 0 < cfg.ε ∧
    ((cfg.L_z : ℝ) + cfg.C / cfg.wd) * cfg.ε ≤ 1}

/-- **Tier-A kernel-proved non-vacuity witness** for `wasserstein1MinimaxRegion`:
realized at `(n = 1, L_z = 1, C = 1, wd = 1, ε = 1 / 4)`. -/
theorem wasserstein1MinimaxRegion_witnessed : Witnessed wasserstein1MinimaxRegion :=
  ⟨⟨1, 1, 1, 1, 1 / 4⟩, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Non-atomic `wd`-regularized-ERM minimax lower-bound conclusion at universal constant `c`. -/
def wasserstein1MinimaxConclusion (c : ℝ) (cfg : Wasserstein1TransferRegime) : Prop :=
  ∃ (ρ ρ' : Measure ℝ) (_ : IsProbabilityMeasure ρ) (_ : IsProbabilityMeasure ρ')
    (_ : NullSingletonClass ρ) (_ : NullSingletonClass ρ')
    (A : (Fin cfg.n → ℝ) → ℝ) (loss : ℝ → ℝ → ℝ),
    Measurable (fun p : (Fin cfg.n → ℝ) × ℝ => loss (A p.1) p.2) ∧
    (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ 1) ∧
    (∀ θ, LipschitzWith cfg.L_z (loss θ)) ∧
    IsRegularizedERM cfg.wd loss A ∧
    MetricLipschitzStable A loss (cfg.C / ((cfg.n : ℝ) * cfg.wd)) ∧
    Objects.Metrics.wasserstein1 ρ ρ' ≤ ENNReal.ofReal cfg.ε ∧
    c * ((cfg.L_z : ℝ) + cfg.C / cfg.wd) * cfg.ε ≤
      |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' cfg.n) -
        ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ cfg.n)|

/-- **First-Class Zero-`sorry` `Problems.OpenClaim` 3** (sharpened & honestly re-grounded from
legacy `OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower` after resolving the atomic
unconstrained version in `wasserstein1_metricLipschitzStable_tight`): whether **non-atomic**
distributions `(ρ, ρ')` and genuine **`wd`-regularized ERMs** (`IsRegularizedERM`) saturate the
`((L_z : ℝ) + C / wd) * W₁(ρ, ρ')` transfer bound on `[0, 1]`-bounded `L_z`-Lipschitz losses. -/
def openClaim_wasserstein1_stabilityTransfer_minimaxLower (c : ℝ) :
    OpenClaim Wasserstein1TransferRegime where
  id := "OpenFrontier.GeneralDL.Wasserstein1RegularizedERMTransferMinimaxLower"
  region := wasserstein1MinimaxRegion
  conclusion := wasserstein1MinimaxConclusion c
  family := .limits
  signature :=
    { observable := .stabilityOrPrivacy
      operator := .valueBound
      quantifier := .minimax
      modality := .lower }
  nonvacuous := wasserstein1MinimaxRegion_witnessed
  description :=
    "Non-atomic wd-regularized-ERM minimax lower bound matching " ++
    "StabilityTransfer.trained_learner_wasserstein1_near_transfer: whether continuous (NullSingletonClass) " ++
    "distributions ρ, ρ' with Objects.Metrics.wasserstein1 ρ ρ' ≤ ε and a genuine wd-regularized " ++
    "ERM on a [0, 1]-bounded L_z-Lipschitz loss achieve transfer gap ≥ c * (L_z + C / wd) * ε."

/-- Exact uniform open-frontier `Prop` for non-atomic `wd`-regularized-ERM `W₁` transfer minimax
tightness. -/
def OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (cfg : Wasserstein1TransferRegime), cfg ∈ wasserstein1MinimaxRegion →
      wasserstein1MinimaxConclusion c cfg

/-- Exact equivalence between the uniform `Prop` conjecture and resolving
`openClaim_wasserstein1_stabilityTransfer_minimaxLower c` for some `c > 0`. -/
theorem openFrontier_wasserstein1Minimax_iff_exists_c_holds :
    OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower ↔
      ∃ c : ℝ, 0 < c ∧
        Holds (openClaim_wasserstein1_stabilityTransfer_minimaxLower c).region
          (openClaim_wasserstein1_stabilityTransfer_minimaxLower c).conclusion :=
  Iff.rfl

/-- **Kernel-checked monotonicity dominance**: a larger lower-bound constant `c₂ ≤ c₁` dominates
in `openClaim_wasserstein1_stabilityTransfer_minimaxLower`. -/
theorem openClaim_wasserstein1Minimax_monotone_c {c₁ c₂ : ℝ} (hc : c₂ ≤ c₁) :
    Dominates
      (openClaim_wasserstein1_stabilityTransfer_minimaxLower c₁).toClaimSpec
      (openClaim_wasserstein1_stabilityTransfer_minimaxLower c₂).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun cfg hcfg h1 => ?_⟩
  rcases h1 with ⟨ρ, ρ', hρ, hρ', hna, hna', A, loss, hm, hb, hlip, herm, hstab, hw1, hgap⟩
  refine ⟨ρ, ρ', hρ, hρ', hna, hna', A, loss, hm, hb, hlip, herm, hstab, hw1, ?_⟩
  have hfac : 0 ≤ ((cfg.L_z : ℝ) + cfg.C / cfg.wd) * cfg.ε := by
    obtain ⟨_, hLz, hC, hwd, hε, _⟩ := hcfg
    positivity
  have hle : c₂ * ((cfg.L_z : ℝ) + cfg.C / cfg.wd) * cfg.ε ≤
      c₁ * ((cfg.L_z : ℝ) + cfg.C / cfg.wd) * cfg.ε := by
    have := mul_le_mul_of_nonneg_right hc hfac
    simpa only [mul_assoc] using this
  exact hle.trans hgap

/-! ## Section 2: Unified 11-Target Zero-`sorry` `Problems.OpenClaim` Frontier Catalog -/

/-- Open Claim 1 / 11 (General DL — `generalization`): non-contractive deep ReLU MLP
random-design generalization. -/
abbrev openClaim_01_nonContractiveDeepMLP :=
  @openClaim_nonContractive_deepMLP_randomDesign_generalization

/-- Open Claim 2 / 11 (General DL — `representation`): continuous multi-index recovery on
isotropic `ℝ^d` by `SmoothTwoLayerMLP`. -/
abbrev openClaim_02_continuousMultiIndex :=
  @openClaim_continuousMultiIndex_jointMultiStepSGD

/-- Open Claim 3 / 11 (General DL — `limits`): non-atomic `wd`-regularized-ERM Wasserstein-1
stability-transfer minimax lower bound. -/
abbrev openClaim_03_wasserstein1Minimax :=
  @openClaim_wasserstein1_stabilityTransfer_minimaxLower

/-- Open Claim 4 / 11 (Singular Learning Theory — `landscape`): Aoyagi–Watanabe (2005)
overparameterized RRR RLCT lower bound (`λ ≥ r(M + N - r)/2 + 1/2`). -/
abbrev openClaim_04_aoyagiWatanabeRRRRLCT :=
  Theorems.Generalization.PlateauEndToEnd.openClaim_aoyagiWatanabe_rrrRLCT

/-- Open Claim 5 / 11 (Singular Learning Theory — `generalization`): Watanabe (2009) asymptotic
Bayes predictive-mean KL risk separation over the GD plateau. -/
abbrev openClaim_05_watanabeRRRBayesSeparation :=
  Theorems.Generalization.PlateauEndToEnd.openClaim_watanabe_rrrBayesSeparation

/-- Open Claim 6 / 11 (Sparse Parity — `representation`): unrestricted random-init joint GD on
pure `k`-sparse parity (`k ≥ 2`) beating the `Ω(d^k)` CSQ barrier. -/
abbrev openClaim_06_pureSparseParitySGD :=
  @Theorems.Instances.SparseParity.FeatureLearning.openClaim_unrestrictedRandomInitSGD_pureSparseParity

/-- Open Claim 7 / 11 (ModArith — `optimization`): Task 1 deep nonlinear smooth SiLU MLP AdamW
two-phase grokking transition. -/
abbrev openClaim_07_modArithTask1Grokking :=
  Theorems.Instances.ModArith.Master.openClaim_task1_deepNonlinearAdamWGrokking

/-- Open Claim 8 / 11 (ModArith — `representation`): Task 2 deep nonlinear smooth SiLU MLP
compositional grokking and emergent latent sum representation. -/
abbrev openClaim_08_modArithTask2CompositionalGrokking :=
  Theorems.Instances.ModArith.Master.openClaim_task2_deepNonlinearCompositionalGrokking

/-- Open Claim 9 / 11 (ModArith — `bridge`): dimension-independent `O(1)` (`c = 64`)
`LocalToGlobal` stability constant for the relabelled abelian group-law tester. -/
abbrev openClaim_09_modArithSharpGroupLawLocalToGlobal :=
  Theorems.Instances.ModArith.Master.openClaim_task1_sharpConstGroupLawLocalToGlobal

/-- Open Claim 10 / 11 (ModArith — `optimization`): finite-temperature RoPE `SoftmaxTransformer`
joint 9-matrix attention GD without freezing attention weights. -/
abbrev openClaim_10_modArithSoftmaxTransformerJointGD :=
  Theorems.Instances.ModArith.ExpandedMaster.openClaim_softmaxTransformer_jointAttentionGD

/-- Open Claim 11 / 11 (ModArith — `generalization`): tight `O((p²/q) log(p/(q δ)))`
`WithoutReplacement` exact-recovery upper bound for folded modular addition. -/
abbrev openClaim_11_modArithTask2TightWoR :=
  @Theorems.Instances.ModArith.ExpandedMaster.openClaim_task2_tightWorExactRecoveryUpper

/-- Enumeration of all 11 canonical zero-`sorry` `Problems.OpenClaim` targets on the OpenTheory
research frontier (3 General DL + 2 Singular Learning Theory + 1 Sparse Parity + 5 ModArith). -/
inductive OpenClaimId : Type
  | nonContractiveDeepMLP
  | continuousMultiIndex
  | wasserstein1Minimax
  | aoyagiWatanabeRRRRLCT
  | watanabeRRRBayesSeparation
  | pureSparseParitySGD
  | modArithTask1Grokking
  | modArithTask2CompositionalGrokking
  | modArithSharpGroupLawLocalToGlobal
  | modArithSoftmaxTransformerJointGD
  | modArithTask2TightWoR
  deriving DecidableEq, Repr

/-- Exact cardinality of the unified `OpenClaim` frontier registry (`11` targets). -/
def allOpenClaimIds : List OpenClaimId :=
  [ .nonContractiveDeepMLP,
    .continuousMultiIndex,
    .wasserstein1Minimax,
    .aoyagiWatanabeRRRRLCT,
    .watanabeRRRBayesSeparation,
    .pureSparseParitySGD,
    .modArithTask1Grokking,
    .modArithTask2CompositionalGrokking,
    .modArithSharpGroupLawLocalToGlobal,
    .modArithSoftmaxTransformerJointGD,
    .modArithTask2TightWoR ]

/-- Carrier type for each of the 11 open-frontier targets. -/
def openClaimCarrier : OpenClaimId → Type
  | .nonContractiveDeepMLP => NonContractiveDeepMLPRegime
  | .continuousMultiIndex => ContinuousMultiIndexRegime
  | .wasserstein1Minimax => Wasserstein1TransferRegime
  | .aoyagiWatanabeRRRRLCT => RRRRLCTInstance
  | .watanabeRRRBayesSeparation => RRRRLCTInstance
  | .pureSparseParitySGD =>
      Theorems.Instances.SparseParity.FeatureLearning.PureSparseParityRegime
  | .modArithTask1Grokking =>
      Theorems.Instances.ModArith.Master.Task1GrokkingRegime
  | .modArithTask2CompositionalGrokking =>
      Theorems.Instances.ModArith.Master.Task2GrokkingRegime
  | .modArithSharpGroupLawLocalToGlobal => ℕ
  | .modArithSoftmaxTransformerJointGD =>
      Theorems.Instances.ModArith.ExpandedMaster.SmtJointGDRegime
  | .modArithTask2TightWoR =>
      Theorems.Instances.ModArith.ExpandedMaster.Task2TightWorRegime

/-- Dependent lookup returning the exact first-class zero-`sorry` `Problems.OpenClaim` for any
index `idx : OpenClaimId`. -/
def openClaimAt (C_mlp C_mi c_w1 C_wor : ℝ) (α_mi C_w C_T C_n p_w : ℕ) :
    (idx : OpenClaimId) → OpenClaim (openClaimCarrier idx)
  | .nonContractiveDeepMLP => openClaim_01_nonContractiveDeepMLP C_mlp
  | .continuousMultiIndex => openClaim_02_continuousMultiIndex C_mi α_mi
  | .wasserstein1Minimax => openClaim_03_wasserstein1Minimax c_w1
  | .aoyagiWatanabeRRRRLCT => openClaim_04_aoyagiWatanabeRRRRLCT
  | .watanabeRRRBayesSeparation => openClaim_05_watanabeRRRBayesSeparation
  | .pureSparseParitySGD => openClaim_06_pureSparseParitySGD C_w C_T C_n p_w
  | .modArithTask1Grokking => openClaim_07_modArithTask1Grokking
  | .modArithTask2CompositionalGrokking => openClaim_08_modArithTask2CompositionalGrokking
  | .modArithSharpGroupLawLocalToGlobal => openClaim_09_modArithSharpGroupLawLocalToGlobal
  | .modArithSoftmaxTransformerJointGD => openClaim_10_modArithSoftmaxTransformerJointGD
  | .modArithTask2TightWoR => openClaim_11_modArithTask2TightWoR C_wor

/-- **Unified Tier-A Non-Vacuity Theorem across ALL 11 Zero-`sorry` `Problems.OpenClaim`s**:
every open target `idx : OpenClaimId` on the OpenTheory research frontier has a kernel-proved
nonempty admissible region (`Assumptions.Lattice.Witnessed`). -/
theorem all_11_openClaims_nonvacuous
    (C_mlp C_mi c_w1 C_wor : ℝ) (α_mi C_w C_T C_n p_w : ℕ) (idx : OpenClaimId) :
    Witnessed (openClaimAt C_mlp C_mi c_w1 C_wor α_mi C_w C_T C_n p_w idx).region :=
  (openClaimAt C_mlp C_mi c_w1 C_wor α_mi C_w C_T C_n p_w idx).nonvacuous

/-- Every `OpenClaimId` appears in `allOpenClaimIds`, and `allOpenClaimIds` has exact length 11
with no duplicates. -/
theorem allOpenClaimIds_complete :
    allOpenClaimIds.length = 11 ∧ allOpenClaimIds.Nodup ∧ ∀ idx : OpenClaimId, idx ∈ allOpenClaimIds := by
  refine ⟨rfl, by decide, fun idx => ?_⟩
  cases idx <;> simp [allOpenClaimIds]

/-- Re-exported kernel-checked dominance edge: Open Claim 9 (`O(1)` sharp group-law
`LocalToGlobal`) dominates the proved polynomial `p³` local-to-global bound. -/
theorem openClaim_09_dominates_provedPoly :
    Dominates
      openClaim_09_modArithSharpGroupLawLocalToGlobal.toClaimSpec
      Theorems.Instances.ModArith.Master.provedGroupLawPolyLocalToGlobalFamily.toClaimSpec :=
  Theorems.Instances.ModArith.Master.openClaim_sharpConstGroupLaw_dominates_provedPoly

/-- Re-exported kernel-checked monotonicity dominance for Open Claim 11 (`C₁ ≤ C₂`). -/
theorem openClaim_11_monotone_C {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    Dominates
      (openClaim_11_modArithTask2TightWoR C₁).toClaimSpec
      (openClaim_11_modArithTask2TightWoR C₂).toClaimSpec :=
  Theorems.Instances.ModArith.ExpandedMaster.openClaim_task2_tightWor_monotone_C hC

end OpenTheory.Theorems.Frontiers.OpenClaims
