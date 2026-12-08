import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Foundations.Probability.Wasserstein
import Objects.Setup
import Objects.Protocol
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Sampling
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Generative Modeling, Diffusion Reverse-Chain, and Multi-Distribution Group-DRO Theory

Layer 5 (`Theorems.Generalization.GenerativeModeling`) grounds generative-modeling, reverse-chain
diffusion, and multi-distribution Group-DRO theory directly onto Layer 1–4 primitives
(`Foundations.Probability.{TotalVariation,Pinsker,Wasserstein}`, `Objects.{Setup,GenerativeSetup,
BatchSetup,FamilySetup,World.Latent,World.MetricGen,World.DiffGen,Derived,Metrics}`,
`Assumptions.World.Sampling`, `Problems.{Taxonomy,Guarantees,Dominance}`, and `StatLean`):

1. **Section 1 — Latent-Variable Generative Models & Variational ELBO** (grounded on
   `Objects.World.Latent` & `Objects.GenerativeSetup`):
   * `LatentGenModel` extending `Objects.World.Latent X Z`, with `marginalGen`, `jointEnc`, `jointGen`;
   * `genLatent_kl_le_joint_kl`, `genLatent_joint_kl_eq_marginal_add_posterior_kl`,
     `genLatent_joint_kl_eq_marginal_add_condKernel_kl`;
   * Finite-space KL formula (`klDiv_fintype_eq`) and exact discrete ELBO decomposition
     (`discreteELBO_eq_recon_sub_priorKL`, `elbo_exact_decomposition`);
   * Pinsker + `[0, B]`-bounded functional risk transfer on `Objects.GenerativeSetup`
     (`genSetup_tv_and_expectation_bound`) and `LatentGenModel` (`genLatent_tv_and_expectation_bound`),
     directly reusing `Foundations.Probability.abs_integral_sub_le_bound_mul_tvDist`.
2. **Section 2 — Metric Generators, Wasserstein-1 Stability & Discrete-Time Reverse-Chain Diffusion**
   (grounded on `Objects.World.MetricGen` & `Objects.World.DiffGen`):
   * Reuses `Foundations.Probability.{wasserstein1_pushforward_lipschitz_le,
     wasserstein1_decoder_error_and_prior_shift}` to prove `metricGen_lipschitz_eval_transfer`
     and `metricGen_kl_to_wasserstein1_bound` on `Objects.World.MetricGen`;
   * Discrete-time reverse-step KL telescoping (`klDiv_comp_le_add_cond`, `reverseChain_klDiv_le_sum`,
     `reverseChain_tvDist_le_sqrt_sum`) and end-to-end score-matching bound
     (`diffGen_scoreError_tv_and_expectation_bound`) on `Objects.World.DiffGen`.
3. **Section 3 — Multi-Distribution / Group-DRO Duality, Amplification & Finite-Sample PAC Bounds**
   (grounded on `G → BatchSetup X Y O Θ U n` with `toFamilySetup : FamilySetup G` and
   `Objects.Derived.{ennRisk, realRisk, realEmpRisk, pointLossReal}`):
   * Exact simplex mixture duality (`familySetup_mixture_duality`, `familySetup_mixture_duality_real`),
   * Factor-`K` worst-group amplification envelope (`familySetup_worstGroup_le_card_mul_avg`) and
     sharp ERM-vs-DRO separation (`factorKSepFamily`, `familySetup_erm_vs_dro_factorK_separation`),
   * Simultaneous multi-group uniform deviation and Group-DRO PAC bound
     (`familySetup_uniformDeviation_le`, `familySetup_worstGroup_uniformDeviation_le`,
     `familySetup_worstGroup_pac_bound`).
4. **Section 4 — Concrete Non-Vacuous Witnesses** on `ZMod 2`, `ℝ`, and `Fin 2`.
5. **Section 5 — First-Class `TheoremFamily` & Kernel-Checked `DominatesVia` Hierarchy**:
   * `genSetupPinsker_dominates_latentELBO` (`GenerativeSetup` Pinsker ⪰ `LatentGenModel` ELBO),
   * `genSetupPinsker_dominates_diffGenScore` (`GenerativeSetup` Pinsker ⪰ `DiffGen` score-matching),
   * `groupDROPAC_dominates_singleGroup` (multi-group Group-DRO PAC ⪰ single-group Hoeffding PAC).
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Finset
open OpenTheory.Probability OpenTheory.Foundations.Probability
open OpenTheory.Objects OpenTheory.Objects.Optimizer OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open OpenTheory.Problems
open scoped Classical ENNReal NNReal

namespace OpenTheory.Theorems.Generalization.GenerativeModeling

/-! ## Section 1: Latent-Variable Generative Models & Variational ELBO -/

section LatentGenerativeELBO

variable {X Z Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Latent-variable generative model bundling `Objects.World.Latent X Z` with parameterized
decoder `Θ → Kernel Z X` and amortized recognition encoder `Φ → Kernel X Z`. -/
structure LatentGenModel (X Z Θ Φ : Type*) [MeasurableSpace X] [MeasurableSpace Z]
    extends World.Latent X Z where
  decoder : Θ → Kernel Z X
  encoder : Φ → Kernel X Z

/-- Marginal generated distribution `p_θ = p_θ(·|z) ∘ₘ p(z)` of a `LatentGenModel`. -/
def LatentGenModel.marginalGen (m : LatentGenModel X Z Θ Φ) (θ : Θ) : Measure X :=
  m.decoder θ ∘ₘ m.latentPrior

instance LatentGenModel.isProbabilityMeasure_marginalGen (m : LatentGenModel X Z Θ Φ) (θ : Θ)
    [IsProbabilityMeasure m.latentPrior] [IsMarkovKernel (m.decoder θ)] :
    IsProbabilityMeasure (m.marginalGen θ) := by
  unfold LatentGenModel.marginalGen
  infer_instance

/-- Joint variational (recognition) distribution `q_φ(x, z) = p_data(x) q_φ(z | x)` on `X × Z`. -/
def jointEnc (m : LatentGenModel X Z Θ Φ) (φ : Φ) : Measure (X × Z) :=
  m.dataLaw ⊗ₘ m.encoder φ

/-- Joint generative distribution `p_θ(x, z) = p(z) p_θ(x | z)` pushed onto `X × Z`. -/
def jointGen (m : LatentGenModel X Z Θ Φ) (θ : Θ) : Measure (X × Z) :=
  (m.latentPrior ⊗ₘ m.decoder θ).map Prod.swap

/-- The `X`-marginal of the joint variational distribution `jointEnc m φ` is `m.dataLaw`. -/
theorem jointEnc_map_fst (m : LatentGenModel X Z Θ Φ) (φ : Φ)
    [SFinite m.dataLaw] [IsMarkovKernel (m.encoder φ)] :
    (jointEnc m φ).map Prod.fst = m.dataLaw := by
  unfold jointEnc
  exact Measure.fst_compProd m.dataLaw (m.encoder φ)

/-- The `X`-marginal of the joint generative distribution `jointGen m θ` is `m.marginalGen θ`. -/
theorem jointGen_map_fst (m : LatentGenModel X Z Θ Φ) (θ : Θ)
    [SFinite m.latentPrior] [IsSFiniteKernel (m.decoder θ)] :
    (jointGen m θ).map Prod.fst = m.marginalGen θ := by
  unfold jointGen LatentGenModel.marginalGen
  rw [Measure.map_map measurable_fst measurable_swap]
  have hcomp : (Prod.fst ∘ Prod.swap : Z × X → X) = Prod.snd := rfl
  rw [hcomp]
  exact Measure.snd_compProd m.latentPrior (m.decoder θ)

instance instIsFiniteMeasureJointEnc (m : LatentGenModel X Z Θ Φ) (φ : Φ)
    [IsFiniteMeasure m.dataLaw] [IsMarkovKernel (m.encoder φ)] :
    IsFiniteMeasure (jointEnc m φ) := by
  unfold jointEnc
  infer_instance

instance instIsFiniteMeasureJointGen (m : LatentGenModel X Z Θ Φ) (θ : Θ)
    [IsFiniteMeasure m.latentPrior] [IsMarkovKernel (m.decoder θ)] :
    IsFiniteMeasure (jointGen m θ) := by
  unfold jointGen
  exact (Measure.isFiniteMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

instance instIsProbabilityMeasureJointEnc (m : LatentGenModel X Z Θ Φ) (φ : Φ)
    [IsProbabilityMeasure m.dataLaw] [IsMarkovKernel (m.encoder φ)] :
    IsProbabilityMeasure (jointEnc m φ) := by
  unfold jointEnc
  infer_instance

instance instIsProbabilityMeasureJointGen (m : LatentGenModel X Z Θ Φ) (θ : Θ)
    [IsProbabilityMeasure m.latentPrior] [IsMarkovKernel (m.decoder θ)] :
    IsProbabilityMeasure (jointGen m θ) := by
  unfold jointGen
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

/-- **Exact Joint-to-Marginal Data-Processing / Variational ELBO Inequality:**
`klDiv p_data (marginalGen θ) ≤ klDiv (p_data ⊗ₘ q_φ) ((p_z ⊗ₘ p_θ).map Prod.swap)`. -/
theorem genLatent_kl_le_joint_kl (m : LatentGenModel X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsFiniteMeasure m.dataLaw] [IsFiniteMeasure m.latentPrior]
    [IsMarkovKernel (m.decoder θ)] [IsMarkovKernel (m.encoder φ)] :
    klDiv m.dataLaw (m.marginalGen θ) ≤ klDiv (jointEnc m φ) (jointGen m θ) := by
  calc klDiv m.dataLaw (m.marginalGen θ)
      = klDiv ((jointEnc m φ).map Prod.fst) ((jointGen m θ).map Prod.fst) := by
          rw [jointEnc_map_fst m φ, jointGen_map_fst m θ]
    _ ≤ klDiv (jointEnc m φ) (jointGen m θ) :=
          klDiv_map_le (jointEnc m φ) (jointGen m θ) measurable_fst

/-- **Exact General Posterior-Chain-Rule Variational Identity:**
`KL(p_data ⊗ₘ q_φ ‖ p_θ(x, z)) = KL(p_data ‖ p_θ) + KL(p_data ⊗ₘ q_φ ‖ p_data ⊗ₘ posterior)`. -/
theorem genLatent_joint_kl_eq_marginal_add_posterior_kl
    (m : LatentGenModel X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsFiniteMeasure m.dataLaw] [IsFiniteMeasure m.latentPrior]
    [IsMarkovKernel (m.decoder θ)] [IsMarkovKernel (m.encoder φ)]
    (posterior : Kernel X Z) [IsMarkovKernel posterior]
    (hdis : m.marginalGen θ ⊗ₘ posterior = jointGen m θ) :
    klDiv (jointEnc m φ) (jointGen m θ) =
      klDiv m.dataLaw (m.marginalGen θ) +
        klDiv (m.dataLaw ⊗ₘ m.encoder φ) (m.dataLaw ⊗ₘ posterior) := by
  have : IsFiniteMeasure (m.marginalGen θ) := by
    unfold LatentGenModel.marginalGen
    infer_instance
  rw [← hdis, jointEnc]
  exact klDiv_compProd_eq_add m.dataLaw (m.marginalGen θ) (m.encoder φ) posterior

/-- **Standard-Borel Disintegration Corollary:** on any nonempty standard Borel latent space `Z`,
Mathlib's `(jointGen m θ).condKernel` furnishes the exact posterior kernel automatically. -/
theorem genLatent_joint_kl_eq_marginal_add_condKernel_kl
    [StandardBorelSpace Z] [Nonempty Z]
    (m : LatentGenModel X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsFiniteMeasure m.dataLaw] [IsFiniteMeasure m.latentPrior]
    [IsMarkovKernel (m.decoder θ)] [IsMarkovKernel (m.encoder φ)] :
    klDiv (jointEnc m φ) (jointGen m θ) =
      klDiv m.dataLaw (m.marginalGen θ) +
        klDiv (m.dataLaw ⊗ₘ m.encoder φ)
          (m.dataLaw ⊗ₘ (jointGen m θ).condKernel) := by
  have hdis : m.marginalGen θ ⊗ₘ (jointGen m θ).condKernel = jointGen m θ := by
    have h := (jointGen m θ).disintegrate (jointGen m θ).condKernel
    have hfst : (jointGen m θ).fst = m.marginalGen θ := jointGen_map_fst m θ
    rwa [hfst] at h
  exact genLatent_joint_kl_eq_marginal_add_posterior_kl m θ φ (jointGen m θ).condKernel hdis

/-! ### Finite / Discrete Exact KL & ELBO Decomposition Identity -/

theorem absolutelyContinuous_fintype_iff {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) :
    μ ≪ ν ↔ ∀ x : α, ν {x} = 0 → μ {x} = 0 := by
  constructor
  · intro h x hx
    exact h hx
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun s _ hνs => ?_
    have hunion : s = ⋃ x ∈ Finset.univ.filter (fun x : α => x ∈ s), ({x} : Set α) := by
      ext y; simp
    rw [hunion]
    have hle : μ (⋃ x ∈ Finset.univ.filter (fun x : α => x ∈ s), ({x} : Set α)) ≤
        ∑ x ∈ Finset.univ.filter (fun x : α => x ∈ s), μ {x} :=
      measure_biUnion_finset_le _ _
    refine le_antisymm (hle.trans ?_) zero_le
    have hzero : ∀ x ∈ Finset.univ.filter (fun x : α => x ∈ s), μ {x} = 0 := by
      intro x hx
      have hxs : x ∈ s := (Finset.mem_filter.mp hx).2
      have hνx : ν {x} = 0 :=
        le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hxs)).trans hνs.le) zero_le
      exact h x hνx
    rw [Finset.sum_eq_zero hzero]

theorem rnDeriv_fintype_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {x : α} (hνx : ν {x} ≠ 0) :
    μ.rnDeriv ν x = μ {x} / ν {x} := by
  have hset : ∫⁻ y in ({x} : Set α), μ.rnDeriv ν y ∂ν = μ {x} :=
    Measure.setLIntegral_rnDeriv hμν {x}
  rw [lintegral_singleton] at hset
  have hνtop : ν {x} ≠ ⊤ := measure_ne_top ν {x}
  calc μ.rnDeriv ν x
      = (μ.rnDeriv ν x * ν {x}) / ν {x} := by
          rw [ENNReal.mul_div_cancel_right hνx hνtop]
    _ = μ {x} / ν {x} := by rw [hset]

/-- **Exact Finite-Space KL Formula:** for probability measures `μ, ν` on a finite space with
`μ ≪ ν`, `klDiv μ ν = ENNReal.ofReal (∑ x, (μ {x}).toReal * log ((μ {x}).toReal / (ν {x}).toReal))`. -/
theorem klDiv_fintype_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hsupp : ∀ x : α, μ {x} ≠ 0 → ν {x} ≠ 0) :
    klDiv μ ν =
      ENNReal.ofReal (∑ x : α, (μ {x}).toReal * Real.log ((μ {x}).toReal / (ν {x}).toReal)) ∧
    (klDiv μ ν).toReal =
      ∑ x : α, (μ {x}).toReal * Real.log ((μ {x}).toReal / (ν {x}).toReal) := by
  have hμν : μ ≪ ν := (absolutelyContinuous_fintype_iff μ ν).mpr fun x hν0 => by
    by_contra hμ0
    exact hsupp x hμ0 hν0
  have hint : Integrable (llr μ ν) μ := Integrable.of_finite
  have hsum_eq : ∫ x, llr μ ν x ∂μ =
      ∑ x : α, (μ {x}).toReal * Real.log ((μ {x}).toReal / (ν {x}).toReal) := by
    rw [integral_fintype hint]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul, Measure.real]
    by_cases hμ0 : μ {x} = 0
    · simp [hμ0]
    · have hν0 : ν {x} ≠ 0 := hsupp x hμ0
      have hrn : μ.rnDeriv ν x = μ {x} / ν {x} := rnDeriv_fintype_apply μ ν hμν hν0
      unfold llr
      rw [hrn, ENNReal.toReal_div]
  have hnonneg : 0 ≤ ∑ x : α, (μ {x}).toReal * Real.log ((μ {x}).toReal / (ν {x}).toReal) := by
    have h0 := integral_llr_add_sub_measure_univ_nonneg hμν hint
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right] at h0
    rwa [← hsum_eq]
  have hkl : klDiv μ ν =
      ENNReal.ofReal (∑ x : α, (μ {x}).toReal * Real.log ((μ {x}).toReal / (ν {x}).toReal)) := by
    rw [klDiv_of_ac_of_integrable hμν hint, hsum_eq]
    simp [Measure.real, measure_univ]
  exact ⟨hkl, by rw [hkl, ENNReal.toReal_ofReal hnonneg]⟩

section DiscreteELBO

variable [Fintype X] [Fintype Z] [MeasurableSingletonClass X] [MeasurableSingletonClass Z]

def dataProb (m : LatentGenModel X Z Θ Φ) (x : X) : ℝ :=
  (m.dataLaw {x}).toReal

def priorProb (m : LatentGenModel X Z Θ Φ) (z : Z) : ℝ :=
  (m.latentPrior {z}).toReal

def decoderProb (m : LatentGenModel X Z Θ Φ) (θ : Θ) (z : Z) (x : X) : ℝ :=
  (m.decoder θ z {x}).toReal

def encoderProb (m : LatentGenModel X Z Θ Φ) (φ : Φ) (x : X) (z : Z) : ℝ :=
  (m.encoder φ x {z}).toReal

def marginalGenProb (m : LatentGenModel X Z Θ Φ) (θ : Θ) (x : X) : ℝ :=
  (m.marginalGen θ {x}).toReal

def bayesPosteriorProb (m : LatentGenModel X Z Θ Φ) (θ : Θ) (x : X) (z : Z) : ℝ :=
  (priorProb m z * decoderProb m θ z x) / marginalGenProb m θ x

def discreteEntropy (m : LatentGenModel X Z Θ Φ) : ℝ :=
  -∑ x : X, dataProb m x * Real.log (dataProb m x)

def discreteELBO (m : LatentGenModel X Z Θ Φ) (θ : Θ) (φ : Φ) : ℝ :=
  ∑ x : X, dataProb m x *
    ∑ z : Z, encoderProb m φ x z *
      Real.log (priorProb m z * decoderProb m θ z x / encoderProb m φ x z)

def discreteReconTerm (m : LatentGenModel X Z Θ Φ) (θ : Θ) (φ : Φ) : ℝ :=
  ∑ x : X, dataProb m x *
    ∑ z : Z, encoderProb m φ x z * Real.log (decoderProb m θ z x)

def discretePriorKL (m : LatentGenModel X Z Θ Φ) (φ : Φ) : ℝ :=
  ∑ x : X, dataProb m x *
    ∑ z : Z, encoderProb m φ x z * Real.log (encoderProb m φ x z / priorProb m z)

def discretePosteriorKL (m : LatentGenModel X Z Θ Φ) (θ : Θ) (φ : Φ) : ℝ :=
  ∑ x : X, dataProb m x *
    ∑ z : Z, encoderProb m φ x z *
      Real.log (encoderProb m φ x z / bayesPosteriorProb m θ x z)

def discreteMarginalKL (m : LatentGenModel X Z Θ Φ) (θ : Θ) : ℝ :=
  ∑ x : X, dataProb m x * Real.log (dataProb m x / marginalGenProb m θ x)

def discreteExpectedLogLik (m : LatentGenModel X Z Θ Φ) (θ : Θ) : ℝ :=
  ∑ x : X, dataProb m x * Real.log (marginalGenProb m θ x)

omit [Fintype X] [Fintype Z] in
theorem jointEnc_singleton (m : LatentGenModel X Z Θ Φ) (φ : Φ)
    [IsFiniteMeasure m.dataLaw] [IsMarkovKernel (m.encoder φ)] (x : X) (z : Z) :
    jointEnc m φ {(x, z)} = m.dataLaw {x} * m.encoder φ x {z} := by
  have hprod : ({(x, z)} : Set (X × Z)) = ({x} : Set X) ×ˢ ({z} : Set Z) := by
    ext p; simp [Prod.ext_iff]
  unfold jointEnc
  rw [hprod, Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton z),
    lintegral_singleton, mul_comm]

omit [Fintype X] [Fintype Z] in
theorem jointGen_singleton (m : LatentGenModel X Z Θ Φ) (θ : Θ)
    [IsFiniteMeasure m.latentPrior] [IsMarkovKernel (m.decoder θ)] (x : X) (z : Z) :
    jointGen m θ {(x, z)} = m.latentPrior {z} * m.decoder θ z {x} := by
  unfold jointGen
  rw [Measure.map_apply measurable_swap (measurableSet_singleton (x, z))]
  have hpre : Prod.swap ⁻¹' ({(x, z)} : Set (X × Z)) = ({z} : Set Z) ×ˢ ({x} : Set X) := by
    ext p; simp [Prod.ext_iff, and_comm]
  rw [hpre, Measure.compProd_apply_prod (measurableSet_singleton z) (measurableSet_singleton x),
    lintegral_singleton, mul_comm]

omit [Fintype X] in
theorem marginalGenProb_eq_sum (m : LatentGenModel X Z Θ Φ) (θ : Θ)
    [IsProbabilityMeasure m.latentPrior] [IsMarkovKernel (m.decoder θ)] (x : X) :
    marginalGenProb m θ x = ∑ z : Z, priorProb m z * decoderProb m θ z x := by
  unfold marginalGenProb LatentGenModel.marginalGen priorProb decoderProb
  rw [Measure.bind_apply (measurableSet_singleton x) (m.decoder θ).aemeasurable,
    lintegral_fintype]
  have hne : ∀ z : Z, m.decoder θ z {x} * m.latentPrior {z} ≠ ⊤ := fun z =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [ENNReal.toReal_sum (fun z _ => hne z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ENNReal.toReal_mul, mul_comm]

omit [Fintype X] [MeasurableSingletonClass X] in
theorem sum_encoderProb (m : LatentGenModel X Z Θ Φ) (φ : Φ)
    [IsMarkovKernel (m.encoder φ)] (x : X) :
    ∑ z : Z, encoderProb m φ x z = 1 := by
  unfold encoderProb
  have hsum : ∑ z : Z, m.encoder φ x {z} = (1 : ℝ≥0∞) := by
    have hu : (Set.univ : Set Z) = ⋃ z ∈ (Finset.univ : Finset Z), ({z} : Set Z) := by
      ext z; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Z) : Set Z) (fun z : Z => ({z} : Set Z)) := by
      intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    rw [← measure_univ (μ := m.encoder φ x), hu,
      measure_biUnion_finset hdisj (fun z _ => measurableSet_singleton z)]
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun z _ => measure_ne_top _ _), ENNReal.toReal_one] at hreal
  exact hreal

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Z] in
/-- **VAE Reconstruction-minus-Prior-KL Form of the ELBO:**
`discreteELBO m θ φ = discreteReconTerm m θ φ - discretePriorKL m φ`. -/
theorem discreteELBO_eq_recon_sub_priorKL (m : LatentGenModel X Z Θ Φ) (θ : Θ) (φ : Φ)
    (hpos : ∀ x z, 0 < dataProb m x → 0 < encoderProb m φ x z →
      0 < priorProb m z ∧ 0 < decoderProb m θ z x) :
    discreteELBO m θ φ = discreteReconTerm m θ φ - discretePriorKL m φ := by
  unfold discreteELBO discreteReconTerm discretePriorKL
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : dataProb m x = 0
  · simp [hx]
  · have hx_pos : 0 < dataProb m x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hq : encoderProb m φ x z = 0
    · simp [hq]
    · have hq_pos : 0 < encoderProb m φ x z := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
      obtain ⟨hpz, hpxz⟩ := hpos x z hx_pos hq_pos
      rw [← mul_sub]
      congr 1
      have hne_z : priorProb m z ≠ 0 := ne_of_gt hpz
      have hne_d : decoderProb m θ z x ≠ 0 := ne_of_gt hpxz
      have hne_q : encoderProb m φ x z ≠ 0 := ne_of_gt hq_pos
      rw [Real.log_div (mul_ne_zero hne_z hne_d) hne_q, Real.log_mul hne_z hne_d,
        Real.log_div hne_q hne_z]
      ring

/-- **Finite / Discrete Exact ELBO Decomposition Identity:**
separates the marginal generative KL gap from the amortization / posterior mismatch KL gap
and matches Mathlib's `InformationTheory.klDiv` verbatim. -/
theorem elbo_exact_decomposition (m : LatentGenModel X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsProbabilityMeasure m.dataLaw] [IsProbabilityMeasure m.latentPrior]
    [IsMarkovKernel (m.decoder θ)] [IsMarkovKernel (m.encoder φ)]
    (hpos : ∀ x z, 0 < dataProb m x → 0 < encoderProb m φ x z →
      0 < priorProb m z ∧ 0 < decoderProb m θ z x) :
    discreteExpectedLogLik m θ =
      discreteELBO m θ φ + discretePosteriorKL m θ φ ∧
    discreteMarginalKL m θ + discretePosteriorKL m θ φ =
      -discreteEntropy m - discreteELBO m θ φ ∧
    (klDiv m.dataLaw (m.marginalGen θ)).toReal = discreteMarginalKL m θ ∧
    (klDiv (jointEnc m φ) (jointGen m θ)).toReal =
      -discreteEntropy m - discreteELBO m θ φ := by
  have hmarg_pos : ∀ x, 0 < dataProb m x → 0 < marginalGenProb m θ x := by
    intro x hx
    have hsum1 : ∑ z : Z, encoderProb m φ x z = 1 := sum_encoderProb m φ x
    have hex : ∃ z : Z, 0 < encoderProb m φ x z := by
      by_contra hall
      push Not at hall
      have h0 : ∑ z : Z, encoderProb m φ x z = 0 :=
        Finset.sum_eq_zero fun z _ => le_antisymm (hall z) ENNReal.toReal_nonneg
      linarith
    obtain ⟨z₀, hz₀⟩ := hex
    obtain ⟨hpz, hpxz⟩ := hpos x z₀ hx hz₀
    rw [marginalGenProb_eq_sum m θ x]
    have hterm : 0 < priorProb m z₀ * decoderProb m θ z₀ x := mul_pos hpz hpxz
    have hle : priorProb m z₀ * decoderProb m θ z₀ x ≤
        ∑ z : Z, priorProb m z * decoderProb m θ z x :=
      Finset.single_le_sum (f := fun z => priorProb m z * decoderProb m θ z x)
        (fun z _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ z₀)
    linarith
  have hloglik : discreteExpectedLogLik m θ =
      discreteELBO m θ φ + discretePosteriorKL m θ φ := by
    unfold discreteExpectedLogLik discreteELBO discretePosteriorKL
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : dataProb m x = 0
    · simp [hx]
    · have hx_pos : 0 < dataProb m x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      have hm_pos : 0 < marginalGenProb m θ x := hmarg_pos x hx_pos
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      have hinner : ∑ z : Z,
          (encoderProb m φ x z *
              Real.log (priorProb m z * decoderProb m θ z x / encoderProb m φ x z) +
            encoderProb m φ x z *
              Real.log (encoderProb m φ x z / bayesPosteriorProb m θ x z)) =
          ∑ z : Z, encoderProb m φ x z * Real.log (marginalGenProb m θ x) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hq : encoderProb m φ x z = 0
        · simp [hq]
        · have hq_pos : 0 < encoderProb m φ x z :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
          obtain ⟨hpz, hpxz⟩ := hpos x z hx_pos hq_pos
          have hne_joint : priorProb m z * decoderProb m θ z x ≠ 0 :=
            mul_ne_zero (ne_of_gt hpz) (ne_of_gt hpxz)
          have hne_m : marginalGenProb m θ x ≠ 0 := ne_of_gt hm_pos
          have hne_q : encoderProb m φ x z ≠ 0 := ne_of_gt hq_pos
          have hne_post : bayesPosteriorProb m θ x z ≠ 0 := by
            unfold bayesPosteriorProb
            exact div_ne_zero hne_joint hne_m
          rw [← mul_add]
          congr 1
          rw [Real.log_div hne_joint hne_q, Real.log_div hne_q hne_post]
          unfold bayesPosteriorProb
          rw [Real.log_div hne_joint hne_m]
          ring
      rw [hinner, ← Finset.sum_mul, sum_encoderProb m φ x, one_mul]
  have hmarg_kl_eq : discreteMarginalKL m θ = -discreteEntropy m - discreteExpectedLogLik m θ := by
    unfold discreteMarginalKL discreteEntropy discreteExpectedLogLik
    rw [neg_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : dataProb m x = 0
    · simp [hx]
    · have hx_pos : 0 < dataProb m x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      have hm_pos : 0 < marginalGenProb m θ x := hmarg_pos x hx_pos
      rw [← mul_sub, Real.log_div (ne_of_gt hx_pos) (ne_of_gt hm_pos)]
  have hdecomp : discreteMarginalKL m θ + discretePosteriorKL m θ φ =
      -discreteEntropy m - discreteELBO m θ φ := by
    linarith
  have hsupp_marg : ∀ x : X, m.dataLaw {x} ≠ 0 → m.marginalGen θ {x} ≠ 0 := by
    intro x hx
    have hx_pos : 0 < dataProb m x := ENNReal.toReal_pos hx (measure_ne_top m.dataLaw {x})
    have hm_pos : 0 < marginalGenProb m θ x := hmarg_pos x hx_pos
    intro hm0
    have hm0' : marginalGenProb m θ x = 0 := by simp [marginalGenProb, hm0]
    linarith
  have hkl_marg : (klDiv m.dataLaw (m.marginalGen θ)).toReal = discreteMarginalKL m θ :=
    (klDiv_fintype_eq m.dataLaw (m.marginalGen θ) hsupp_marg).2
  have hsupp_joint : ∀ p : X × Z, jointEnc m φ {p} ≠ 0 → jointGen m θ {p} ≠ 0 := by
    rintro ⟨x, z⟩ hp
    rw [jointEnc_singleton m φ x z] at hp
    have hx0 : m.dataLaw {x} ≠ 0 := left_ne_zero_of_mul hp
    have hq0 : m.encoder φ x {z} ≠ 0 := right_ne_zero_of_mul hp
    have hx_pos : 0 < dataProb m x := ENNReal.toReal_pos hx0 (measure_ne_top _ _)
    have hq_pos : 0 < encoderProb m φ x z := ENNReal.toReal_pos hq0 (measure_ne_top _ _)
    obtain ⟨hpz, hpxz⟩ := hpos x z hx_pos hq_pos
    rw [jointGen_singleton m θ x z]
    refine mul_ne_zero ?_ ?_
    · intro h0
      have : priorProb m z = 0 := by simp [priorProb, h0]
      linarith
    · intro h0
      have : decoderProb m θ z x = 0 := by simp [decoderProb, h0]
      linarith
  have hkl_joint : (klDiv (jointEnc m φ) (jointGen m θ)).toReal =
      -discreteEntropy m - discreteELBO m θ φ := by
    have h := (klDiv_fintype_eq (jointEnc m φ) (jointGen m θ) hsupp_joint).2
    rw [h, Fintype.sum_prod_type]
    unfold discreteEntropy discreteELBO
    rw [neg_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : dataProb m x = 0
    · have hx0 : m.dataLaw {x} = 0 := by
        by_contra hne
        have hpos_x : 0 < dataProb m x := ENNReal.toReal_pos hne (measure_ne_top _ _)
        linarith
      have hterm0 : ∀ z : Z,
          (jointEnc m φ {(x, z)}).toReal *
            Real.log ((jointEnc m φ {(x, z)}).toReal / (jointGen m θ {(x, z)}).toReal) = 0 := by
        intro z
        rw [jointEnc_singleton m φ x z, hx0, zero_mul, ENNReal.toReal_zero, zero_mul]
      rw [Finset.sum_eq_zero (fun z _ => hterm0 z)]
      simp [hx]
    · have hx_pos : 0 < dataProb m x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      have hpt : ∀ z : Z,
          (jointEnc m φ {(x, z)}).toReal *
            Real.log ((jointEnc m φ {(x, z)}).toReal / (jointGen m θ {(x, z)}).toReal) =
          dataProb m x * (encoderProb m φ x z * Real.log (dataProb m x) -
            encoderProb m φ x z *
              Real.log (priorProb m z * decoderProb m θ z x / encoderProb m φ x z)) := by
        intro z
        rw [jointEnc_singleton m φ x z, jointGen_singleton m θ x z,
          ENNReal.toReal_mul, ENNReal.toReal_mul]
        change (dataProb m x * encoderProb m φ x z) *
            Real.log ((dataProb m x * encoderProb m φ x z) /
              (priorProb m z * decoderProb m θ z x)) = _
        by_cases hq : encoderProb m φ x z = 0
        · simp [hq]
        · have hq_pos : 0 < encoderProb m φ x z :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
          obtain ⟨hpz, hpxz⟩ := hpos x z hx_pos hq_pos
          have hne_x : dataProb m x ≠ 0 := ne_of_gt hx_pos
          have hne_q : encoderProb m φ x z ≠ 0 := ne_of_gt hq_pos
          have hne_g : priorProb m z * decoderProb m θ z x ≠ 0 :=
            mul_ne_zero (ne_of_gt hpz) (ne_of_gt hpxz)
          rw [Real.log_div (mul_ne_zero hne_x hne_q) hne_g, Real.log_mul hne_x hne_q,
            Real.log_div hne_g hne_q]
          ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_encoderProb m φ x, one_mul, mul_sub]
  exact ⟨hloglik, hdecomp, hkl_marg, hkl_joint⟩

end DiscreteELBO

/-! ### End-to-End Pinsker + Bounded-Test-Function Generative Risk Transfer -/

/-- **General KL → TV + Bounded-Functional Generative Risk Transfer:**
for any probability measures `p_data, p_gen` on `X`, `klDiv p_data p_gen ≤ ENNReal.ofReal ε`
implies `TV(p_data, p_gen) ≤ √(ε / 2)` and controls every measurable `[0, B]`-bounded functional
by `B * √(ε / 2)` (reusing `Foundations.Probability.abs_integral_sub_le_bound_mul_tvDist`). -/
theorem genLaw_tv_and_expectation_bound (p_data p_gen : Measure X)
    [IsProbabilityMeasure p_data] [IsProbabilityMeasure p_gen]
    {ε : ℝ} (hε : 0 ≤ ε) (hkl : klDiv p_data p_gen ≤ ENNReal.ofReal ε) :
    (Metrics.tvDist p_data p_gen).toReal ≤ Real.sqrt (ε / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : X → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂p_data - ∫ x, f x ∂p_gen| ≤ B * Real.sqrt (ε / 2) := by
  have hne : klDiv p_data p_gen ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hkl_real : (klDiv p_data p_gen).toReal ≤ ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal hε] at h
  have htv : (Metrics.tvDist p_data p_gen).toReal ≤ Real.sqrt (ε / 2) :=
    (tvDist_toReal_le_sqrt_half_klDiv p_data p_gen hne).trans
      (Real.sqrt_le_sqrt (by linarith))
  refine ⟨htv, fun {B} hB {f} hf hf0 hfB => ?_⟩
  exact (abs_integral_sub_le_bound_mul_tvDist p_data p_gen hB hf hf0 hfB).trans
    (mul_le_mul_of_nonneg_left htv hB)

/-- **`Objects.GenerativeSetup` Pinsker + Functional Transfer:**
grounded directly on `s : Objects.GenerativeSetup X Θ U T D`, comparing the target law
`s.world.dataLaw.snd` against the generated law `s.model θ ()`. -/
theorem genSetup_tv_and_expectation_bound {U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D]
    (s : GenerativeSetup X Θ U T D) (θ : Θ)
    [IsProbabilityMeasure s.world.dataLaw.snd] [IsProbabilityMeasure (s.model θ ())]
    {ε : ℝ} (hε : 0 ≤ ε)
    (hkl : klDiv s.world.dataLaw.snd (s.model θ ()) ≤ ENNReal.ofReal ε) :
    (Metrics.tvDist s.world.dataLaw.snd (s.model θ ())).toReal ≤ Real.sqrt (ε / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : X → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂s.world.dataLaw.snd - ∫ x, f x ∂(s.model θ ())| ≤ B * Real.sqrt (ε / 2) :=
  genLaw_tv_and_expectation_bound s.world.dataLaw.snd (s.model θ ()) hε hkl

/-- **End-to-End Latent ELBO + Pinsker + Bounded-Test-Function Risk Transfer** on `LatentGenModel`. -/
theorem genLatent_tv_and_expectation_bound (m : LatentGenModel X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsProbabilityMeasure m.dataLaw] [IsProbabilityMeasure m.latentPrior]
    [IsMarkovKernel (m.decoder θ)] [IsMarkovKernel (m.encoder φ)]
    {ε : ℝ} (hε : 0 ≤ ε)
    (helbo : klDiv (jointEnc m φ) (jointGen m θ) ≤ ENNReal.ofReal ε) :
    klDiv m.dataLaw (m.marginalGen θ) ≤ ENNReal.ofReal ε ∧
    (Metrics.tvDist m.dataLaw (m.marginalGen θ)).toReal ≤ Real.sqrt (ε / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : X → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂m.dataLaw - ∫ x, f x ∂(m.marginalGen θ)| ≤ B * Real.sqrt (ε / 2) := by
  have hmarg : klDiv m.dataLaw (m.marginalGen θ) ≤ ENNReal.ofReal ε :=
    (genLatent_kl_le_joint_kl m θ φ).trans helbo
  have hmeas := genLaw_tv_and_expectation_bound m.dataLaw (m.marginalGen θ) hε hmarg
  exact ⟨hmarg, hmeas.1, hmeas.2⟩

end LatentGenerativeELBO

/-! ## Section 2: Metric Generators, `W₁` Stability & Discrete-Time Reverse-Chain Diffusion -/

section MetricAndDiffusion

/-- **`Objects.World.MetricGen` Kantorovich–Rubinstein Functional Transfer:**
reuses `Foundations.Probability.wasserstein1_decoder_error_and_prior_shift` and
`abs_integral_sub_le_lipschitz_mul_wasserstein1_of_bounded` directly. -/
theorem metricGen_lipschitz_eval_transfer {Z X Θ : Type*}
    [PseudoEMetricSpace Z] [MeasurableSpace Z]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (w : World.MetricGen X Θ) (θ : Θ)
    (p_z q_z : Measure Z) [IsProbabilityMeasure p_z] [IsProbabilityMeasure q_z]
    {L : ℝ≥0} {g₁ g₂ : Z → X} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hlip : LipschitzWith L g₁) {δ : ℝ≥0∞} (hδ : ∀ z : Z, edist (g₁ z) (g₂ z) ≤ δ)
    (hdata : w.dataLaw = p_z.map g₁) (hgen : w.genLaw θ = q_z.map g₂) :
    Probability.wasserstein1 w.dataLaw (w.genLaw θ) ≤
      (L : ℝ≥0∞) * Probability.wasserstein1 p_z q_z + δ ∧
    ∀ {M : ℝ≥0} {B : ℝ} {f : X → ℝ}, LipschitzWith M f → (∀ x, |f x| ≤ B) →
      ENNReal.ofReal |∫ x, f x ∂w.dataLaw - ∫ x, f x ∂(w.genLaw θ)| ≤
        (M : ℝ≥0∞) * ((L : ℝ≥0∞) * Probability.wasserstein1 p_z q_z + δ) := by
  have : IsProbabilityMeasure w.dataLaw := by
    rw [hdata]
    exact (Measure.isProbabilityMeasure_map_iff hg₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (w.genLaw θ) := by
    rw [hgen]
    exact (Measure.isProbabilityMeasure_map_iff hg₂.aemeasurable).mpr inferInstance
  have hw : Probability.wasserstein1 w.dataLaw (w.genLaw θ) ≤
      (L : ℝ≥0∞) * Probability.wasserstein1 p_z q_z + δ := by
    rw [hdata, hgen]
    exact wasserstein1_decoder_error_and_prior_shift p_z q_z hg₁ hg₂ hlip hδ
  refine ⟨hw, fun {M} {B} {f} hf_lip hf_bdd => ?_⟩
  calc ENNReal.ofReal |∫ x, f x ∂w.dataLaw - ∫ x, f x ∂(w.genLaw θ)|
      ≤ (M : ℝ≥0∞) * Probability.wasserstein1 w.dataLaw (w.genLaw θ) :=
        abs_integral_sub_le_lipschitz_mul_wasserstein1_of_bounded
          w.dataLaw (w.genLaw θ) hf_lip hf_bdd
    _ ≤ (M : ℝ≥0∞) * ((L : ℝ≥0∞) * Probability.wasserstein1 p_z q_z + δ) := by gcongr

/-! ### Discrete-Time Reverse-Step KL Telescoping & Score-Matching Diffusion Bounds -/

/-- `t`-step marginal distribution of a discrete-time time-inhomogeneous Markov chain starting
from `μ₀` with transition kernels `κ 0, κ 1, ..., κ (t - 1)`. -/
def markovChainMarginal {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) (κ : ℕ → Kernel X X) : ℕ → Measure X
  | 0 => μ₀
  | t + 1 => κ t ∘ₘ markovChainMarginal μ₀ κ t

instance instIsProbabilityMeasureMarkovChainMarginal {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ t, IsMarkovKernel (κ t)] :
    ∀ t : ℕ, IsProbabilityMeasure (markovChainMarginal μ₀ κ t)
  | 0 => by change IsProbabilityMeasure μ₀; infer_instance
  | t + 1 => by
      have := instIsProbabilityMeasureMarkovChainMarginal μ₀ κ t
      change IsProbabilityMeasure (κ t ∘ₘ markovChainMarginal μ₀ κ t)
      infer_instance

/-- **One-Step KL Contraction–Chain-Rule Inequality:**
`klDiv (κ ∘ₘ μ) (η ∘ₘ ν) ≤ klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`. -/
theorem klDiv_comp_le_add_cond {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (κ ∘ₘ μ) (η ∘ₘ ν) ≤ klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  calc klDiv (κ ∘ₘ μ) (η ∘ₘ ν)
      ≤ klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
          rw [← Measure.snd_compProd, ← Measure.snd_compProd]
          exact klDiv_map_le (μ ⊗ₘ κ) (ν ⊗ₘ η) measurable_snd
    _ = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := klDiv_compProd_eq_add μ ν κ η

/-- **Discrete-Time Reverse-Step KL Telescoping Bound:**
`KL(p_T ‖ q_T) ≤ KL(p₀ ‖ q₀) + ∑_{t < T} KL(μ_t ⊗ₘ pStep t ‖ μ_t ⊗ₘ qStep t)`. -/
theorem reverseChain_klDiv_le_sum {X : Type*} [MeasurableSpace X]
    (p₀ q₀ : Measure X) [IsProbabilityMeasure p₀] [IsProbabilityMeasure q₀]
    (pStep qStep : ℕ → Kernel X X)
    [∀ t, IsMarkovKernel (pStep t)] [∀ t, IsMarkovKernel (qStep t)] (T : ℕ) :
    klDiv (markovChainMarginal p₀ pStep T) (markovChainMarginal q₀ qStep T) ≤
      klDiv p₀ q₀ +
        ∑ t ∈ Finset.range T,
          klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
            (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) := by
  induction T with
  | zero => simp [markovChainMarginal]
  | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      calc klDiv (markovChainMarginal p₀ pStep (k + 1)) (markovChainMarginal q₀ qStep (k + 1))
          = klDiv (pStep k ∘ₘ markovChainMarginal p₀ pStep k)
              (qStep k ∘ₘ markovChainMarginal q₀ qStep k) := rfl
        _ ≤ klDiv (markovChainMarginal p₀ pStep k) (markovChainMarginal q₀ qStep k) +
              klDiv (markovChainMarginal p₀ pStep k ⊗ₘ pStep k)
                (markovChainMarginal p₀ pStep k ⊗ₘ qStep k) :=
            klDiv_comp_le_add_cond _ _ (pStep k) (qStep k)
        _ ≤ (klDiv p₀ q₀ +
              ∑ t ∈ Finset.range k,
                klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
                  (markovChainMarginal p₀ pStep t ⊗ₘ qStep t)) +
            klDiv (markovChainMarginal p₀ pStep k ⊗ₘ pStep k)
              (markovChainMarginal p₀ pStep k ⊗ₘ qStep k) :=
            add_le_add ih le_rfl

/-- **Discrete-Time Reverse-Step TV Error Bound via Chain Rule + Pinsker.** -/
theorem reverseChain_tvDist_le_sqrt_sum {X : Type*} [MeasurableSpace X]
    (p₀ q₀ : Measure X) [IsProbabilityMeasure p₀] [IsProbabilityMeasure q₀]
    (pStep qStep : ℕ → Kernel X X)
    [∀ t, IsMarkovKernel (pStep t)] [∀ t, IsMarkovKernel (qStep t)] (T : ℕ)
    {ε_prior : ℝ} (hεp : 0 ≤ ε_prior) (hprior : klDiv p₀ q₀ ≤ ENNReal.ofReal ε_prior)
    {ε_step : ℕ → ℝ} (hεs : ∀ t < T, 0 ≤ ε_step t)
    (hstep : ∀ t < T,
      klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
        (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) ≤ ENNReal.ofReal (ε_step t)) :
    klDiv (markovChainMarginal p₀ pStep T) (markovChainMarginal q₀ qStep T) ≤
      ENNReal.ofReal (ε_prior + ∑ t ∈ Finset.range T, ε_step t) ∧
    (Metrics.tvDist (markovChainMarginal p₀ pStep T) (markovChainMarginal q₀ qStep T)).toReal ≤
      Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2) := by
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, ε_step t :=
    Finset.sum_nonneg fun t ht => hεs t (Finset.mem_range.mp ht)
  have hsum_kl :
      ∑ t ∈ Finset.range T,
          klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
            (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) ≤
        ENNReal.ofReal (∑ t ∈ Finset.range T, ε_step t) := by
    calc ∑ t ∈ Finset.range T,
            klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
              (markovChainMarginal p₀ pStep t ⊗ₘ qStep t)
        ≤ ∑ t ∈ Finset.range T, ENNReal.ofReal (ε_step t) :=
          Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
      _ = ENNReal.ofReal (∑ t ∈ Finset.range T, ε_step t) :=
          (ENNReal.ofReal_sum_of_nonneg fun t ht => hεs t (Finset.mem_range.mp ht)).symm
  have hkl : klDiv (markovChainMarginal p₀ pStep T) (markovChainMarginal q₀ qStep T) ≤
      ENNReal.ofReal (ε_prior + ∑ t ∈ Finset.range T, ε_step t) := by
    calc klDiv (markovChainMarginal p₀ pStep T) (markovChainMarginal q₀ qStep T)
        ≤ klDiv p₀ q₀ +
            ∑ t ∈ Finset.range T,
              klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
                (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) :=
          reverseChain_klDiv_le_sum p₀ q₀ pStep qStep T
      _ ≤ ENNReal.ofReal ε_prior + ENNReal.ofReal (∑ t ∈ Finset.range T, ε_step t) :=
          add_le_add hprior hsum_kl
      _ = ENNReal.ofReal (ε_prior + ∑ t ∈ Finset.range T, ε_step t) :=
          (ENNReal.ofReal_add hεp hsum_nn).symm
  have hne : klDiv (markovChainMarginal p₀ pStep T) (markovChainMarginal q₀ qStep T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hkl_real : (klDiv (markovChainMarginal p₀ pStep T)
      (markovChainMarginal q₀ qStep T)).toReal ≤ ε_prior + ∑ t ∈ Finset.range T, ε_step t := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal (add_nonneg hεp hsum_nn)] at h
  have htv : (Metrics.tvDist (markovChainMarginal p₀ pStep T)
      (markovChainMarginal q₀ qStep T)).toReal ≤
      Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2) :=
    (tvDist_toReal_le_sqrt_half_klDiv _ _ hne).trans (Real.sqrt_le_sqrt (by linarith))
  exact ⟨hkl, htv⟩

/-- **`Objects.World.DiffGen` Score-Matching Error to Generative TV & Evaluation Bound:**
grounded directly on `w : World.DiffGen E Θ`. -/
theorem diffGen_scoreError_tv_and_expectation_bound {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (w : World.DiffGen E Θ) (θ : Θ)
    (p₀ q₀ : Measure E) [IsProbabilityMeasure p₀] [IsProbabilityMeasure q₀]
    (pStep qStep : ℕ → Kernel E E)
    [∀ t, IsMarkovKernel (pStep t)] [∀ t, IsMarkovKernel (qStep t)]
    (T : ℕ) (τ : ℕ → ℝ)
    (hdata : w.dataLaw = markovChainMarginal p₀ pStep T)
    (hgen : w.genLaw θ = markovChainMarginal q₀ qStep T)
    {ε_prior : ℝ} (hεp : 0 ≤ ε_prior) (hprior : klDiv p₀ q₀ ≤ ENNReal.ofReal ε_prior)
    {ε_step : ℕ → ℝ} (hεs : ∀ t < T, 0 ≤ ε_step t)
    (hlocal : ∀ t < T,
      klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
        (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) ≤
      w.timeWeight (τ t) *
        ∫⁻ x, ENNReal.ofReal (‖w.scoreNet θ (τ t) x - w.trueScore (τ t) x‖ ^ 2)
          ∂(markovChainMarginal p₀ pStep t))
    (hscore : ∀ t < T,
      w.timeWeight (τ t) *
        ∫⁻ x, ENNReal.ofReal (‖w.scoreNet θ (τ t) x - w.trueScore (τ t) x‖ ^ 2)
          ∂(markovChainMarginal p₀ pStep t) ≤ ENNReal.ofReal (ε_step t)) :
    (Metrics.tvDist w.dataLaw (w.genLaw θ)).toReal ≤
      Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : E → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂w.dataLaw - ∫ x, f x ∂(w.genLaw θ)| ≤
        B * Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2) := by
  have hstep : ∀ t < T,
      klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
        (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) ≤ ENNReal.ofReal (ε_step t) :=
    fun t ht => (hlocal t ht).trans (hscore t ht)
  have hrc := reverseChain_tvDist_le_sqrt_sum p₀ q₀ pStep qStep T hεp hprior hεs hstep
  have hsum_nn : 0 ≤ ε_prior + ∑ t ∈ Finset.range T, ε_step t :=
    add_nonneg hεp (Finset.sum_nonneg fun t ht => hεs t (Finset.mem_range.mp ht))
  have : IsProbabilityMeasure w.dataLaw := by rw [hdata]; infer_instance
  have : IsProbabilityMeasure (w.genLaw θ) := by rw [hgen]; infer_instance
  have hkl : klDiv w.dataLaw (w.genLaw θ) ≤
      ENNReal.ofReal (ε_prior + ∑ t ∈ Finset.range T, ε_step t) := by
    rw [hdata, hgen]
    exact hrc.1
  exact genLaw_tv_and_expectation_bound w.dataLaw (w.genLaw θ) hsum_nn hkl

/-- **Bounded-Diameter `Objects.World.MetricGen` KL → `W₁` Bound:**
`W₁(w.dataLaw, w.genLaw θ) ≤ D * ENNReal.ofReal (√(ε / 2))`. -/
theorem metricGen_kl_to_wasserstein1_bound {X Θ : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (w : World.MetricGen X Θ) (θ : Θ)
    [IsProbabilityMeasure w.dataLaw] [IsProbabilityMeasure (w.genLaw θ)]
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hkl : klDiv w.dataLaw (w.genLaw θ) ≤ ENNReal.ofReal ε) :
    Probability.wasserstein1 w.dataLaw (w.genLaw θ) ≤
      D * ENNReal.ofReal (Real.sqrt (ε / 2)) := by
  have htv := (genLaw_tv_and_expectation_bound w.dataLaw (w.genLaw θ) hε hkl).1
  have htv_enn : Probability.tvDist w.dataLaw (w.genLaw θ) ≤
      ENNReal.ofReal (Real.sqrt (ε / 2)) := by
    rw [← ENNReal.ofReal_toReal (tvDist_ne_top w.dataLaw (w.genLaw θ))]
    exact ENNReal.ofReal_le_ofReal htv
  exact (wasserstein1_le_diam_mul_tvDist _ _ hD).trans (mul_le_mul_of_nonneg_left htv_enn zero_le)

end MetricAndDiffusion

/-! ## Section 3: Multi-Distribution / Group-DRO on `Objects.FamilySetup` / `BatchSetup` -/

section MultiDistGroupDRO

variable {G X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- Embed any `G`-indexed family of `Objects.BatchSetup`s directly into `Objects.FamilySetup G`
along `Filter.top` (the canonical group-DRO index filter). -/
def batchFamilyToFamilySetup {G : Type} {X Y O Θ U : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (groups : G → BatchSetup X Y O Θ U n) : FamilySetup G :=
  FamilySetup.ofFixedSpaces ⊤ (fun _ => Θ) (fun _ => U) (fun _ => ℕ)
    (fun _ => Fin n → X × Y) groups

/-- Probability-simplex predicate on group weights `w : G → ℝ≥0∞`: `∑_g w_g = 1`. -/
def IsSimplexWeight [Fintype G] (w : G → ℝ≥0∞) : Prop :=
  ∑ g : G, w g = 1

/-- Real-valued probability-simplex predicate on group weights `w : G → ℝ`. -/
def IsRealSimplexWeight [Fintype G] (w : G → ℝ) : Prop :=
  (∀ g : G, 0 ≤ w g) ∧ ∑ g : G, w g = 1

/-- Worst-group `ℝ≥0∞`-risk `⨆ g, ennRisk (groups g) θ` across a family of `BatchSetup`s. -/
def worstGroupEnnRisk (groups : G → BatchSetup X Y O Θ U n) (θ : Θ) : ℝ≥0∞ :=
  ⨆ g : G, ennRisk (groups g) θ

theorem groupEnnRisk_le_worstGroupEnnRisk (groups : G → BatchSetup X Y O Θ U n) (g : G) (θ : Θ) :
    ennRisk (groups g) θ ≤ worstGroupEnnRisk groups θ :=
  le_iSup (fun g' => ennRisk (groups g') θ) g

/-- Weighted mixture `ℝ≥0∞`-risk `∑_g w_g * ennRisk (groups g) θ`. -/
def mixtureEnnRisk [Fintype G] (groups : G → BatchSetup X Y O Θ U n)
    (w : G → ℝ≥0∞) (θ : Θ) : ℝ≥0∞ :=
  ∑ g : G, w g * ennRisk (groups g) θ

/-- Uniform average `ℝ≥0∞`-risk `(1 / |G|) * ∑_g ennRisk (groups g) θ`. -/
def uniformAvgEnnRisk [Fintype G] (groups : G → BatchSetup X Y O Θ U n) (θ : Θ) : ℝ≥0∞ :=
  ((Fintype.card G : ℝ≥0∞)⁻¹) * ∑ g : G, ennRisk (groups g) θ

/-- Real-valued worst-group population risk `max_{g ∈ G} realRisk (groups g) θ`. -/
def worstGroupRisk [Fintype G] [Nonempty G] (groups : G → BatchSetup X Y O Θ U n) (θ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun g : G => realRisk (groups g) θ)

/-- Real-valued worst-group empirical risk `max_{g ∈ G} realEmpRisk (groups g) (D g) θ`. -/
def worstGroupEmpRisk [Fintype G] [Nonempty G] (groups : G → BatchSetup X Y O Θ U n)
    (D : G → Fin n → X × Y) (θ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun g : G => realEmpRisk (groups g) (D g) θ)

/-- Product multi-group dataset law `∏_{g ∈ G} (groups g).sampling` on `G → Fin n → X × Y`. -/
def multiGroupSampleLaw [Fintype G] (groups : G → BatchSetup X Y O Θ U n)
    [∀ g, SigmaFinite (groups g).sampling] : Measure (G → Fin n → X × Y) :=
  Measure.pi fun g => (groups g).sampling

/-- **Exact Minimax / Simplex Mixture Duality for Group-DRO (`ℝ≥0∞` Form):**
`⨆ (w ∈ Δ(G)), ∑_g w_g R_g(θ) = worstGroupEnnRisk groups θ`. -/
theorem familySetup_mixture_duality [Fintype G] [Nonempty G]
    (groups : G → BatchSetup X Y O Θ U n) (θ : Θ) :
    (⨆ (w : G → ℝ≥0∞) (_ : IsSimplexWeight w), mixtureEnnRisk groups w θ) =
      worstGroupEnnRisk groups θ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun w hw => ?_
    unfold mixtureEnnRisk
    calc ∑ g : G, w g * ennRisk (groups g) θ
        ≤ ∑ g : G, w g * worstGroupEnnRisk groups θ :=
          Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (groupEnnRisk_le_worstGroupEnnRisk groups g θ) zero_le
      _ = (∑ g : G, w g) * worstGroupEnnRisk groups θ := (Finset.sum_mul _ _ _).symm
      _ = worstGroupEnnRisk groups θ := by rw [hw, one_mul]
  · unfold worstGroupEnnRisk
    refine iSup_le fun g₀ => ?_
    let w₀ : G → ℝ≥0∞ := fun g => if g = g₀ then 1 else 0
    have hw₀ : IsSimplexWeight w₀ := by unfold IsSimplexWeight; simp [w₀]
    have hval : mixtureEnnRisk groups w₀ θ = ennRisk (groups g₀) θ := by
      unfold mixtureEnnRisk; simp [w₀]
    rw [← hval]
    exact le_iSup₂ (f := fun (w : G → ℝ≥0∞) (_ : IsSimplexWeight w) => mixtureEnnRisk groups w θ)
      w₀ hw₀

/-- **Real-Valued Simplex Mixture Duality for Group-DRO.** -/
theorem familySetup_mixture_duality_real [Fintype G] [Nonempty G]
    (groups : G → BatchSetup X Y O Θ U n) (θ : Θ) :
    (∀ w : G → ℝ, IsRealSimplexWeight w →
      ∑ g : G, w g * realRisk (groups g) θ ≤ worstGroupRisk groups θ) ∧
    (∃ w : G → ℝ, IsRealSimplexWeight w ∧
      ∑ g : G, w g * realRisk (groups g) θ = worstGroupRisk groups θ) := by
  constructor
  · intro w hw
    calc ∑ g : G, w g * realRisk (groups g) θ
        ≤ ∑ g : G, w g * worstGroupRisk groups θ :=
          Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (f := fun g' : G => realRisk (groups g') θ) (Finset.mem_univ g))
              (hw.1 g)
      _ = (∑ g : G, w g) * worstGroupRisk groups θ := (Finset.sum_mul _ _ _).symm
      _ = worstGroupRisk groups θ := by rw [hw.2, one_mul]
  · obtain ⟨g₀, -, hg₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun g : G => realRisk (groups g) θ)
    let w₀ : G → ℝ := fun g => if g = g₀ then 1 else 0
    refine ⟨w₀, ⟨fun g => by simp only [w₀]; split_ifs <;> norm_num, by simp [w₀]⟩, ?_⟩
    simp [w₀, worstGroupRisk, hg₀]

/-- **Uniform Average vs. Worst-Group Factor-`K` Envelope:**
`uniformAvgEnnRisk groups θ ≤ worstGroupEnnRisk groups θ ≤ |G| * uniformAvgEnnRisk groups θ`. -/
theorem familySetup_worstGroup_le_card_mul_avg [Fintype G] [Nonempty G]
    (groups : G → BatchSetup X Y O Θ U n) (θ : Θ) :
    uniformAvgEnnRisk groups θ ≤ worstGroupEnnRisk groups θ ∧
    worstGroupEnnRisk groups θ ≤ (Fintype.card G : ℝ≥0∞) * uniformAvgEnnRisk groups θ := by
  have hKpos : 0 < Fintype.card G := Fintype.card_pos
  have hKne0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hKpos
  have hKtop : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  constructor
  · unfold uniformAvgEnnRisk
    calc ((Fintype.card G : ℝ≥0∞)⁻¹) * ∑ g : G, ennRisk (groups g) θ
        ≤ ((Fintype.card G : ℝ≥0∞)⁻¹) * ∑ _g : G, worstGroupEnnRisk groups θ := by
          gcongr with g _
          exact groupEnnRisk_le_worstGroupEnnRisk groups g θ
      _ = ((Fintype.card G : ℝ≥0∞)⁻¹) * ((Fintype.card G : ℝ≥0∞) * worstGroupEnnRisk groups θ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (((Fintype.card G : ℝ≥0∞)⁻¹) * (Fintype.card G : ℝ≥0∞)) * worstGroupEnnRisk groups θ :=
          (mul_assoc _ _ _).symm
      _ = worstGroupEnnRisk groups θ := by rw [ENNReal.inv_mul_cancel hKne0 hKtop, one_mul]
  · unfold worstGroupEnnRisk uniformAvgEnnRisk
    rw [← mul_assoc, ENNReal.mul_inv_cancel hKne0 hKtop, one_mul]
    exact iSup_le fun g₀ =>
      Finset.single_le_sum (f := fun g : G => ennRisk (groups g) θ)
        (fun _ _ => zero_le) (Finset.mem_univ g₀)

/-- Helper trivial algorithm outputting constant `θ₀` (used for static risk-evaluation families). -/
private def constAlgorithm {D Θ : Type*} (θ₀ : Θ) : Algorithm ℕ D Unit Θ where
  init := Measure.dirac ()
  stateLaw _ _ := Measure.dirac ()
  stateLaw_zero _ := rfl
  params _ := θ₀

/-- Explicit `K`-group `BatchSetup` family separating uniform-average ERM (`false`) from
Group-DRO (`true`): `false` achieves `0` risk on `K - 1` majority groups and `1` on group `0`,
while `true` achieves uniform risk `3 / 4` on every group. -/
def factorKSepFamily (K : ℕ) [NeZero K] (g : Fin K) :
    BatchSetup (Fin K) (ZMod 2) ℝ Bool Unit 1 where
  world :=
    { population := Measure.dirac g
      task := Kernel.deterministic (fun _ => if g.val = 0 then (1 : ZMod 2) else 0) measurable_const }
  sampling := StatLean.StatisticalLearning.sampleLaw
    (Measure.dirac g ⊗ₘ
      Kernel.deterministic (fun _ => if g.val = 0 then (1 : ZMod 2) else 0) measurable_const) 1
  model θ _ := if θ then (3 / 4 : ℝ) else 0
  algorithm := constAlgorithm false
  loss o y := ((if o = 0 then (if y = 0 then (0 : ℝ) else 1) else o : ℝ) : EReal)

/-- **Sharp Factor-`K` Worst-Group Amplification & ERM-vs-DRO Separation:**
for every `K ≥ 2`, `factorKSepFamily K` attains exact factor-`K` worst-group amplification on
`false`, while ERM strictly prefers `false` and Group-DRO strictly prefers `true`. -/
theorem familySetup_erm_vs_dro_factorK_separation (K : ℕ) [NeZero K] (hK : 2 ≤ K) :
    (∀ g : Fin K, IsProbabilityMeasure (factorKSepFamily K g).world.population) ∧
    (∀ g : Fin K, IsMarkovKernel (factorKSepFamily K g).world.task) ∧
    worstGroupEnnRisk (factorKSepFamily K) false =
      (Fintype.card (Fin K) : ℝ≥0∞) * uniformAvgEnnRisk (factorKSepFamily K) false ∧
    uniformAvgEnnRisk (factorKSepFamily K) false < uniformAvgEnnRisk (factorKSepFamily K) true ∧
    worstGroupEnnRisk (factorKSepFamily K) true < worstGroupEnnRisk (factorKSepFamily K) false := by
  have hprob : ∀ g : Fin K, IsProbabilityMeasure (factorKSepFamily K g).world.population := fun g => by
    unfold factorKSepFamily; infer_instance
  have hmarkov : ∀ g : Fin K, IsMarkovKernel (factorKSepFamily K g).world.task := fun g => by
    unfold factorKSepFamily; infer_instance
  have hlaw_apply : ∀ (g : Fin K) (f : Fin K × ZMod 2 → ℝ≥0∞), Measurable f →
      ∫⁻ z, f z ∂(dataLaw (factorKSepFamily K g)) =
        f (g, if g.val = 0 then (1 : ZMod 2) else 0) := by
    intro g f hf
    unfold dataLaw World.dataLaw factorKSepFamily
    dsimp only
    rw [Measure.lintegral_compProd hf, lintegral_dirac' _ (measurable_of_countable _),
      Kernel.deterministic_apply, lintegral_dirac' _ (measurable_of_countable _)]
  have htoENN : ∀ r : ℝ, ((r : EReal)).toENNReal = ENNReal.ofReal r := fun r => by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]
  have hrisk_false : ∀ g : Fin K,
      ennRisk (factorKSepFamily K g) false = if g.val = 0 then 1 else 0 := by
    intro g
    unfold ennRisk pointLossENN pointLoss
    rw [hlaw_apply g _ (measurable_of_countable _)]
    unfold factorKSepFamily
    dsimp only
    rw [htoENN]
    by_cases hg0 : g.val = 0 <;> simp [hg0]
  have hrisk_true : ∀ g : Fin K,
      ennRisk (factorKSepFamily K g) true = ENNReal.ofReal (3 / 4 : ℝ) := by
    intro g
    unfold ennRisk pointLossENN pointLoss
    rw [hlaw_apply g _ (measurable_of_countable _)]
    unfold factorKSepFamily
    dsimp only
    rw [htoENN]
    have hne : (3 / 4 : ℝ) ≠ 0 := by norm_num
    simp [hne]
  have hsum_false : ∑ g : Fin K, ennRisk (factorKSepFamily K g) false = 1 := by
    simp_rw [hrisk_false]
    have hzero : (⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩]
    · simp
    · intro g _ hne
      have hval : g.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      simp [hval]
    · intro hnot
      exact absurd hzero hnot
  have hworst_false : worstGroupEnnRisk (factorKSepFamily K) false = 1 := by
    unfold worstGroupEnnRisk
    refine le_antisymm ?_ ?_
    · refine iSup_le fun g => ?_
      rw [hrisk_false g]
      split_ifs <;> simp
    · have h0 := le_iSup (fun g : Fin K => ennRisk (factorKSepFamily K g) false)
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
      simpa [hrisk_false] using h0
  have hworst_true : worstGroupEnnRisk (factorKSepFamily K) true = ENNReal.ofReal (3 / 4 : ℝ) := by
    unfold worstGroupEnnRisk
    refine le_antisymm ?_ ?_
    · refine iSup_le fun g => ?_
      rw [hrisk_true g]
    · have h0 := le_iSup (fun g : Fin K => ennRisk (factorKSepFamily K g) true)
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
      rw [hrisk_true] at h0
      exact h0
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne K
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have havg_false : uniformAvgEnnRisk (factorKSepFamily K) false = (K : ℝ≥0∞)⁻¹ := by
    unfold uniformAvgEnnRisk
    rw [Fintype.card_fin, hsum_false, mul_one]
  have havg_true : uniformAvgEnnRisk (factorKSepFamily K) true = ENNReal.ofReal (3 / 4 : ℝ) := by
    unfold uniformAvgEnnRisk
    simp_rw [hrisk_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hK0 hKtop, one_mul]
  have hsharp : worstGroupEnnRisk (factorKSepFamily K) false =
      (Fintype.card (Fin K) : ℝ≥0∞) * uniformAvgEnnRisk (factorKSepFamily K) false := by
    rw [hworst_false, havg_false, Fintype.card_fin, ENNReal.mul_inv_cancel hK0 hKtop]
  have havg_lt : uniformAvgEnnRisk (factorKSepFamily K) false <
      uniformAvgEnnRisk (factorKSepFamily K) true := by
    rw [havg_false, havg_true]
    have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hinv_eq : (K : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((K : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_natCast]
    rw [hinv_eq]
    refine ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr ?_
    have hle : (K : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hK_real
    linarith
  have hworst_lt : worstGroupEnnRisk (factorKSepFamily K) true <
      worstGroupEnnRisk (factorKSepFamily K) false := by
    rw [hworst_true, hworst_false, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact ⟨hprob, hmarkov, hsharp, havg_lt, hworst_lt⟩

/-! ### Finite-Sample Multi-Group Uniform Deviation & Group-DRO PAC Bound -/

/-- `1`-Lipschitz stability of `Finset.sup'` on finite real families. -/
theorem abs_sup'_sub_sup'_le {α : Type*} [Fintype α] [Nonempty α] (a b : α → ℝ) :
    |Finset.univ.sup' Finset.univ_nonempty a - Finset.univ.sup' Finset.univ_nonempty b| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => |a i - b i|) := by
  have h1 : ∀ f g : α → ℝ,
      Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.sup' Finset.univ_nonempty g ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i => |f i - g i|) := by
    intro f g
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun i _ => ?_
    have hgi : g i ≤ Finset.univ.sup' Finset.univ_nonempty g :=
      Finset.le_sup' (f := g) (Finset.mem_univ i)
    have hdi : f i - g i ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => |f j - g j|) :=
      (le_abs_self (f i - g i)).trans
        (Finset.le_sup' (f := fun j => |f j - g j|) (Finset.mem_univ i))
    linarith
  rw [abs_le]
  constructor
  · have h := h1 b a
    have hsym : Finset.univ.sup' Finset.univ_nonempty (fun i => |b i - a i|) =
        Finset.univ.sup' Finset.univ_nonempty (fun i => |a i - b i|) := by
      congr 1; funext i; exact abs_sub_comm (b i) (a i)
    rw [hsym] at h
    linarith
  · exact h1 a b

/-- **Simultaneous Multi-Group Finite-Class Uniform Deviation Bound** on `G → BatchSetup`. -/
theorem familySetup_uniformDeviation_le [Fintype G]
    (groups : G → BatchSetup X Y O Θ U n)
    [∀ g, IsProbabilityMeasure (groups g).world.population]
    [∀ g, IsMarkovKernel (groups g).world.task]
    [∀ g, IsProbabilityMeasure (groups g).sampling]
    (hiid : ∀ g : G, Sampling.IID (dataLaw (groups g)) (groups g).sampling)
    (𝓗 : Finset Θ) {ε : ℝ}
    (hrange : ∀ g : G, ∀ θ ∈ 𝓗, ∀ z : X × Y, pointLossReal (groups g) θ z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ g : G, ∀ θ ∈ 𝓗, Measurable (pointLossReal (groups g) θ))
    (hn : 1 ≤ n) (hε : 0 < ε) :
    multiGroupSampleLaw groups
      {D | ∃ g : G, ∃ θ ∈ 𝓗, ε < |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ|} ≤
      ENNReal.ofReal
        (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hprob_law : ∀ g : G, IsProbabilityMeasure (dataLaw (groups g)) := fun g => by
    unfold dataLaw World.dataLaw; infer_instance
  have hset :
      {D : G → Fin n → X × Y |
        ∃ g : G, ∃ θ ∈ 𝓗, ε < |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ|} =
      ⋃ g ∈ (Finset.univ : Finset G),
        (Function.eval g) ⁻¹'
          {s : Fin n → X × Y |
            ∃ θ ∈ 𝓗, ε < |realEmpRisk (groups g) s θ - realRisk (groups g) θ|} := by
    ext D; simp
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hgroup : ∀ g : G,
      multiGroupSampleLaw groups
        ((Function.eval g) ⁻¹'
          {s : Fin n → X × Y |
            ∃ θ ∈ 𝓗, ε < |realEmpRisk (groups g) s θ - realRisk (groups g) θ|}) ≤
        ENNReal.ofReal (2 * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
    intro g
    let S_g : Set (Fin n → X × Y) :=
      {s | ∃ θ ∈ 𝓗, ε < |realEmpRisk (groups g) s θ - realRisk (groups g) θ|}
    have hSg_meas : MeasurableSet S_g := by
      have heq : S_g = ⋃ θ ∈ 𝓗, {s : Fin n → X × Y |
          ε < |realEmpRisk (groups g) s θ - realRisk (groups g) θ|} := by
        ext s; simp [S_g]
      rw [heq]
      refine Finset.measurableSet_biUnion 𝓗 fun θ hθ => ?_
      have hemp_meas : Measurable (fun s : Fin n → X × Y => realEmpRisk (groups g) s θ) := by
        unfold realEmpRisk StatLean.StatisticalLearning.empRisk
        refine measurable_const.mul ?_
        exact Finset.measurable_sum Finset.univ fun i _ =>
          (hmeas g θ hθ).comp (measurable_pi_apply i)
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hemp_meas.sub measurable_const))
    have hmp := measurePreserving_eval (fun g' => (groups g').sampling) g
    have hpre_eq : multiGroupSampleLaw groups ((Function.eval g) ⁻¹' S_g) =
        (groups g).sampling S_g := by
      unfold multiGroupSampleLaw
      exact hmp.measure_preimage hSg_meas.nullMeasurableSet
    rw [hpre_eq, hiid g]
    have := hprob_law g
    exact StatLean.StatisticalLearning.finiteClass_measure_uniformDeviation_le
      (D := dataLaw (groups g)) (ℓ := pointLossReal (groups g)) 𝓗 (hrange g) (hmeas g) hn hε
  calc ∑ g ∈ (Finset.univ : Finset G),
          multiGroupSampleLaw groups
            ((Function.eval g) ⁻¹'
              {s : Fin n → X × Y |
                ∃ θ ∈ 𝓗, ε < |realEmpRisk (groups g) s θ - realRisk (groups g) θ|})
      ≤ ∑ _g ∈ (Finset.univ : Finset G),
          ENNReal.ofReal (2 * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) :=
        Finset.sum_le_sum fun g _ => hgroup g
    _ = (Fintype.card G : ℝ≥0∞) *
          ENNReal.ofReal (2 * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal
          (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

/-- **Worst-Group Uniform Deviation Failure Probability Bound** on `G → BatchSetup`. -/
theorem familySetup_worstGroup_uniformDeviation_le [Fintype G] [Nonempty G]
    (groups : G → BatchSetup X Y O Θ U n)
    [∀ g, IsProbabilityMeasure (groups g).world.population]
    [∀ g, IsMarkovKernel (groups g).world.task]
    [∀ g, IsProbabilityMeasure (groups g).sampling]
    (hiid : ∀ g : G, Sampling.IID (dataLaw (groups g)) (groups g).sampling)
    (𝓗 : Finset Θ) {ε : ℝ}
    (hrange : ∀ g : G, ∀ θ ∈ 𝓗, ∀ z : X × Y, pointLossReal (groups g) θ z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ g : G, ∀ θ ∈ 𝓗, Measurable (pointLossReal (groups g) θ))
    (hn : 1 ≤ n) (hε : 0 < ε) :
    multiGroupSampleLaw groups
      {D | ∃ θ ∈ 𝓗, ε < |worstGroupEmpRisk groups D θ - worstGroupRisk groups θ|} ≤
      ENNReal.ofReal
        (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hsub :
      {D : G → Fin n → X × Y |
        ∃ θ ∈ 𝓗, ε < |worstGroupEmpRisk groups D θ - worstGroupRisk groups θ|} ⊆
      {D : G → Fin n → X × Y |
        ∃ g : G, ∃ θ ∈ 𝓗, ε < |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ|} := by
    rintro D ⟨θ, hθ, hlt⟩
    have hlip : |worstGroupEmpRisk groups D θ - worstGroupRisk groups θ| ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun g : G => |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ|) :=
      abs_sup'_sub_sup'_le (fun g => realEmpRisk (groups g) (D g) θ)
        (fun g => realRisk (groups g) θ)
    have hsup_lt : ε < Finset.univ.sup' Finset.univ_nonempty
        (fun g : G => |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ|) :=
      lt_of_lt_of_le hlt hlip
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun g : G => |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ|)
    rw [hg] at hsup_lt
    exact ⟨g, θ, hθ, hsup_lt⟩
  exact (measure_mono hsub).trans
    (familySetup_uniformDeviation_le groups hiid 𝓗 hrange hmeas hn hε)

/-- **Finite-Sample Multi-Group Uniform Control & Group-DRO PAC Bound** on `G → BatchSetup`. -/
theorem familySetup_worstGroup_pac_bound [Fintype G] [Nonempty G]
    (groups : G → BatchSetup X Y O Θ U n)
    [∀ g, IsProbabilityMeasure (groups g).world.population]
    [∀ g, IsMarkovKernel (groups g).world.task]
    [∀ g, IsProbabilityMeasure (groups g).sampling]
    (hiid : ∀ g : G, Sampling.IID (dataLaw (groups g)) (groups g).sampling)
    (𝓗 : Finset Θ) (h𝓗 : 𝓗.Nonempty)
    (hrange : ∀ g : G, ∀ θ ∈ 𝓗, ∀ z : X × Y, pointLossReal (groups g) θ z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ g : G, ∀ θ ∈ 𝓗, Measurable (pointLossReal (groups g) θ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hn : ⌈Real.log (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ) / (2 * ε ^ 2)⌉₊ ≤ n) :
    ENNReal.ofReal (1 - δ) ≤
      multiGroupSampleLaw groups
        {D | (∀ g : G, ∀ θ ∈ 𝓗, |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ| ≤ ε) ∧
             (∀ θ ∈ 𝓗, |worstGroupEmpRisk groups D θ - worstGroupRisk groups θ| ≤ ε) ∧
             (∀ θ_hat ∈ 𝓗,
                (∀ θ ∈ 𝓗, worstGroupEmpRisk groups D θ_hat ≤ worstGroupEmpRisk groups D θ) →
                ∀ θ ∈ 𝓗, worstGroupRisk groups θ_hat ≤ worstGroupRisk groups θ + 2 * ε)} := by
  have : IsProbabilityMeasure (multiGroupSampleLaw groups) := by
    unfold multiGroupSampleLaw; infer_instance
  have hK1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hH1 : (1 : ℝ) ≤ (𝓗.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h𝓗
  have hKH : (1 : ℝ) ≤ (Fintype.card G : ℝ) * (𝓗.card : ℝ) := by nlinarith
  have hlogpos : 0 < Real.log (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ]
    nlinarith
  have hquot : 0 < Real.log (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ) / (2 * ε ^ 2) := by
    positivity
  have hn1 : 1 ≤ n := le_trans (Nat.ceil_pos.mpr hquot) hn
  have hnR : Real.log (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ) / (2 * ε ^ 2) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hlog_le : Real.log (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ) ≤ 2 * (n : ℝ) * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hnR
    nlinarith
  have h2KH_pos : (0 : ℝ) < 2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) := by positivity
  have hinv : (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ)⁻¹ =
      Real.exp (-Real.log (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ)) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hexp : Real.exp (-2 * (n : ℝ) * ε ^ 2) ≤
      (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ)⁻¹ := by
    rw [hinv]
    exact Real.exp_le_exp.mpr (by linarith)
  have hbound :
      2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2) ≤ δ := by
    calc 2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)
        ≤ 2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) *
            (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp h2KH_pos.le
      _ = δ := by field_simp
  let Good : Set (G → Fin n → X × Y) :=
    {D | (∀ g : G, ∀ θ ∈ 𝓗, |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ| ≤ ε) ∧
         (∀ θ ∈ 𝓗, |worstGroupEmpRisk groups D θ - worstGroupRisk groups θ| ≤ ε) ∧
         (∀ θ_hat ∈ 𝓗,
            (∀ θ ∈ 𝓗, worstGroupEmpRisk groups D θ_hat ≤ worstGroupEmpRisk groups D θ) →
            ∀ θ ∈ 𝓗, worstGroupRisk groups θ_hat ≤ worstGroupRisk groups θ + 2 * ε)}
  let Bad : Set (G → Fin n → X × Y) :=
    {D | ∃ g : G, ∃ θ ∈ 𝓗, ε < |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ|}
  have hcompl : Goodᶜ ⊆ Bad := by
    intro D hD
    by_contra hnotBad
    apply hD
    have hall : ∀ g : G, ∀ θ ∈ 𝓗, |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ| ≤ ε := by
      intro g θ hθ
      by_contra hgt
      push Not at hgt
      exact hnotBad ⟨g, θ, hθ, hgt⟩
    have hworst : ∀ θ ∈ 𝓗, |worstGroupEmpRisk groups D θ - worstGroupRisk groups θ| ≤ ε := by
      intro θ hθ
      refine (abs_sup'_sub_sup'_le (fun g => realEmpRisk (groups g) (D g) θ)
        (fun g => realRisk (groups g) θ)).trans ?_
      exact Finset.sup'_le _ _ fun g _ => hall g θ hθ
    have herm : ∀ θ_hat ∈ 𝓗,
        (∀ θ ∈ 𝓗, worstGroupEmpRisk groups D θ_hat ≤ worstGroupEmpRisk groups D θ) →
        ∀ θ ∈ 𝓗, worstGroupRisk groups θ_hat ≤ worstGroupRisk groups θ + 2 * ε := by
      intro θ_hat hhat hmin θ hθ
      have h1 := (abs_le.mp (hworst θ_hat hhat)).1
      have h2 := (abs_le.mp (hworst θ hθ)).2
      have h3 := hmin θ hθ
      linarith
    exact ⟨hall, hworst, herm⟩
  have hbad_le : multiGroupSampleLaw groups Bad ≤ ENNReal.ofReal δ :=
    (familySetup_uniformDeviation_le groups hiid 𝓗 hrange hmeas hn1 hε).trans
      (ENNReal.ofReal_le_ofReal hbound)
  have hcover : (1 : ℝ≥0∞) ≤ multiGroupSampleLaw groups Good + multiGroupSampleLaw groups Goodᶜ := by
    have h := measure_union_le (μ := multiGroupSampleLaw groups) Good Goodᶜ
    rwa [Set.union_compl_self, measure_univ] at h
  rw [ENNReal.ofReal_sub 1 hδ.le, ENNReal.ofReal_one]
  refine tsub_le_iff_right.mpr ?_
  exact hcover.trans (add_le_add le_rfl ((measure_mono hcompl).trans hbad_le))

end MultiDistGroupDRO

/-! ## Section 4: Concrete Non-Vacuous Witnesses -/

section ConcreteWitnesses

/-- Binary probability measure `p • dirac 0 + (1 - p) • dirac 1` on `ZMod 2`. -/
def bernZMod2 (p : ℝ) : Measure (ZMod 2) :=
  ENNReal.ofReal p • Measure.dirac (0 : ZMod 2) +
    ENNReal.ofReal (1 - p) • Measure.dirac (1 : ZMod 2)

theorem bernZMod2_isProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernZMod2 p) := by
  refine ⟨?_⟩
  unfold bernZMod2
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  norm_num

theorem bernZMod2_zero {p : ℝ} : bernZMod2 p {(0 : ZMod 2)} = ENNReal.ofReal p := by
  unfold bernZMod2
  simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']

theorem bernZMod2_one {p : ℝ} : bernZMod2 p {(1 : ZMod 2)} = ENNReal.ofReal (1 - p) := by
  unfold bernZMod2
  simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']

theorem bernZMod2_zero_toReal {p : ℝ} (hp : 0 ≤ p) :
    (bernZMod2 p {(0 : ZMod 2)}).toReal = p := by
  rw [bernZMod2_zero, ENNReal.toReal_ofReal hp]

theorem bernZMod2_one_toReal {p : ℝ} (hp : p ≤ 1) :
    (bernZMod2 p {(1 : ZMod 2)}).toReal = 1 - p := by
  rw [bernZMod2_one, ENNReal.toReal_ofReal (by linarith)]

/-- Markov kernel on `ZMod 2` outputting `bernZMod2 (f a)`. -/
def bernZMod2Kernel (f : ZMod 2 → ℝ) : Kernel (ZMod 2) (ZMod 2) where
  toFun a := bernZMod2 (f a)
  measurable' := measurable_of_countable _

theorem isMarkovKernel_bernZMod2Kernel {f : ZMod 2 → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    IsMarkovKernel (bernZMod2Kernel f) :=
  ⟨fun a => bernZMod2_isProb (hf0 a) (hf1 a)⟩

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sum_zmod2 (g : ZMod 2 → ℝ) : ∑ x : ZMod 2, g x = g 0 + g 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

/-- Concrete non-degenerate `ZMod 2` latent-variable generative model. -/
def zmod2LatentModel : LatentGenModel (ZMod 2) (ZMod 2) Unit Unit where
  dataLaw := bernZMod2 (3 / 4)
  latentPrior := bernZMod2 (1 / 2)
  decoder _ := bernZMod2Kernel (fun z => if z = 0 then (3 / 4 : ℝ) else 1 / 2)
  encoder _ := bernZMod2Kernel (fun _ => (1 / 2 : ℝ))

/-- **Witness 1 (Concrete Non-Degenerate Latent ELBO + Pinsker Witness on `ZMod 2`).** -/
theorem witness_genLatent_elbo_pinsker_zmod2 :
    ∃ (m : LatentGenModel (ZMod 2) (ZMod 2) Unit Unit) (θ φ : Unit) (ε : ℝ)
      (f : ZMod 2 → ℝ),
      0 < ε ∧
      0 < Metrics.tvDist m.dataLaw (m.marginalGen θ) ∧
      discreteMarginalKL m θ + discretePosteriorKL m θ φ =
        -discreteEntropy m - discreteELBO m θ φ ∧
      klDiv (jointEnc m φ) (jointGen m θ) ≤ ENNReal.ofReal ε ∧
      (Metrics.tvDist m.dataLaw (m.marginalGen θ)).toReal ≤ Real.sqrt (ε / 2) ∧
      |∫ x, f x ∂m.dataLaw - ∫ x, f x ∂(m.marginalGen θ)| ≤ Real.sqrt (ε / 2) := by
  let m := zmod2LatentModel
  let f : ZMod 2 → ℝ := fun x => if x = 0 then 1 else 0
  have hprob_data : IsProbabilityMeasure m.dataLaw := bernZMod2_isProb (by norm_num) (by norm_num)
  have hprob_prior : IsProbabilityMeasure m.latentPrior := bernZMod2_isProb (by norm_num) (by norm_num)
  have hmarkov_dec : IsMarkovKernel (m.decoder ()) :=
    isMarkovKernel_bernZMod2Kernel (fun z => by split_ifs <;> norm_num)
      (fun z => by split_ifs <;> norm_num)
  have hmarkov_enc : IsMarkovKernel (m.encoder ()) :=
    isMarkovKernel_bernZMod2Kernel (fun _ => by norm_num) (fun _ => by norm_num)
  have hprob_marg : IsProbabilityMeasure (m.marginalGen ()) := inferInstance
  have hpos : ∀ x z : ZMod 2, 0 < dataProb m x → 0 < encoderProb m () x z →
      0 < priorProb m z ∧ 0 < decoderProb m () z x := by
    intro x z _ _
    constructor
    · rcases zmod2_eq_zero_or_one z with rfl | rfl
      · rw [priorProb, show m.latentPrior = bernZMod2 (1 / 2) from rfl,
          bernZMod2_zero_toReal (by norm_num)]; norm_num
      · rw [priorProb, show m.latentPrior = bernZMod2 (1 / 2) from rfl,
          bernZMod2_one_toReal (by norm_num)]; norm_num
    · rcases zmod2_eq_zero_or_one z with rfl | rfl <;> rcases zmod2_eq_zero_or_one x with rfl | rfl
      · change 0 < (bernZMod2 (3 / 4) {(0 : ZMod 2)}).toReal
        rw [bernZMod2_zero_toReal (by norm_num)]; norm_num
      · change 0 < (bernZMod2 (3 / 4) {(1 : ZMod 2)}).toReal
        rw [bernZMod2_one_toReal (by norm_num)]; norm_num
      · change 0 < (bernZMod2 (1 / 2) {(0 : ZMod 2)}).toReal
        rw [bernZMod2_zero_toReal (by norm_num)]; norm_num
      · change 0 < (bernZMod2 (1 / 2) {(1 : ZMod 2)}).toReal
        rw [bernZMod2_one_toReal (by norm_num)]; norm_num
  have helbo_eq := elbo_exact_decomposition m () () hpos
  have hmarg0 : marginalGenProb m () 0 = 5 / 8 := by
    rw [marginalGenProb_eq_sum m () 0, sum_zmod2]
    change (bernZMod2 (1 / 2) {(0 : ZMod 2)}).toReal * (bernZMod2 (3 / 4) {(0 : ZMod 2)}).toReal +
        (bernZMod2 (1 / 2) {(1 : ZMod 2)}).toReal * (bernZMod2 (1 / 2) {(0 : ZMod 2)}).toReal = 5 / 8
    rw [bernZMod2_zero_toReal (by norm_num), bernZMod2_zero_toReal (by norm_num),
      bernZMod2_one_toReal (by norm_num)]
    norm_num
  have hdata0 : dataProb m 0 = 3 / 4 := by
    change (bernZMod2 (3 / 4) {(0 : ZMod 2)}).toReal = 3 / 4
    exact bernZMod2_zero_toReal (by norm_num)
  have htv_pos : 0 < Metrics.tvDist m.dataLaw (m.marginalGen ()) := by
    have h0 := abs_measure_real_sub_le_tvDist m.dataLaw (m.marginalGen ())
      (measurableSet_singleton (0 : ZMod 2))
    have hdiff : |(m.dataLaw {(0 : ZMod 2)}).toReal -
        (m.marginalGen () {(0 : ZMod 2)}).toReal| = 1 / 8 := by
      change |dataProb m 0 - marginalGenProb m () 0| = 1 / 8
      rw [hdata0, hmarg0]; norm_num
    rw [hdiff] at h0
    exact lt_of_lt_of_le (by norm_num) h0
  have hsupp_joint : ∀ p : ZMod 2 × ZMod 2, jointEnc m () {p} ≠ 0 → jointGen m () {p} ≠ 0 := by
    rintro ⟨x, z⟩ _
    rw [jointGen_singleton m () x z]
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;> rcases zmod2_eq_zero_or_one x with rfl | rfl
    · change bernZMod2 (1 / 2) {(0 : ZMod 2)} * bernZMod2 (3 / 4) {(0 : ZMod 2)} ≠ 0
      rw [bernZMod2_zero, bernZMod2_zero]; positivity
    · change bernZMod2 (1 / 2) {(0 : ZMod 2)} * bernZMod2 (3 / 4) {(1 : ZMod 2)} ≠ 0
      rw [bernZMod2_zero, bernZMod2_one]; norm_num
    · change bernZMod2 (1 / 2) {(1 : ZMod 2)} * bernZMod2 (1 / 2) {(0 : ZMod 2)} ≠ 0
      rw [bernZMod2_one, bernZMod2_zero]; norm_num
    · change bernZMod2 (1 / 2) {(1 : ZMod 2)} * bernZMod2 (1 / 2) {(1 : ZMod 2)} ≠ 0
      rw [bernZMod2_one]; norm_num
  have hkl_joint_eq := (klDiv_fintype_eq (jointEnc m ()) (jointGen m ()) hsupp_joint).1
  have hkl_sum_le :
      ∑ p : ZMod 2 × ZMod 2,
        (jointEnc m () {p}).toReal *
          Real.log ((jointEnc m () {p}).toReal / (jointGen m () {p}).toReal) ≤ 1 / 2 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x z : ZMod 2,
        (jointEnc m () {(x, z)}).toReal *
          Real.log ((jointEnc m () {(x, z)}).toReal / (jointGen m () {(x, z)}).toReal) ≤
        (jointEnc m () {(x, z)}).toReal *
          ((jointEnc m () {(x, z)}).toReal / (jointGen m () {(x, z)}).toReal - 1) := by
      intro x z
      have hratio_pos : 0 < (jointEnc m () {(x, z)}).toReal / (jointGen m () {(x, z)}).toReal := by
        rw [jointEnc_singleton m () x z, jointGen_singleton m () x z,
          ENNReal.toReal_mul, ENNReal.toReal_mul]
        rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rcases zmod2_eq_zero_or_one z with rfl | rfl
        · change 0 < ((bernZMod2 (3 / 4) {0}).toReal * (bernZMod2 (1 / 2) {0}).toReal) /
            ((bernZMod2 (1 / 2) {0}).toReal * (bernZMod2 (3 / 4) {0}).toReal)
          rw [bernZMod2_zero_toReal (by norm_num), bernZMod2_zero_toReal (by norm_num)]; norm_num
        · change 0 < ((bernZMod2 (3 / 4) {0}).toReal * (bernZMod2 (1 / 2) {1}).toReal) /
            ((bernZMod2 (1 / 2) {1}).toReal * (bernZMod2 (1 / 2) {0}).toReal)
          rw [bernZMod2_zero_toReal (by norm_num), bernZMod2_one_toReal (by norm_num),
            bernZMod2_zero_toReal (by norm_num)]; norm_num
        · change 0 < ((bernZMod2 (3 / 4) {1}).toReal * (bernZMod2 (1 / 2) {0}).toReal) /
            ((bernZMod2 (1 / 2) {0}).toReal * (bernZMod2 (3 / 4) {1}).toReal)
          rw [bernZMod2_one_toReal (by norm_num), bernZMod2_zero_toReal (by norm_num)]; norm_num
        · change 0 < ((bernZMod2 (3 / 4) {1}).toReal * (bernZMod2 (1 / 2) {1}).toReal) /
            ((bernZMod2 (1 / 2) {1}).toReal * (bernZMod2 (1 / 2) {1}).toReal)
          rw [bernZMod2_one_toReal (by norm_num), bernZMod2_one_toReal (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hratio_pos) ENNReal.toReal_nonneg
    calc ∑ x : ZMod 2, ∑ z : ZMod 2,
            (jointEnc m () {(x, z)}).toReal *
              Real.log ((jointEnc m () {(x, z)}).toReal / (jointGen m () {(x, z)}).toReal)
        ≤ ∑ x : ZMod 2, ∑ z : ZMod 2,
            (jointEnc m () {(x, z)}).toReal *
              ((jointEnc m () {(x, z)}).toReal / (jointGen m () {(x, z)}).toReal - 1) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hterm x z
      _ ≤ 1 / 2 := by
          simp_rw [jointEnc_singleton, jointGen_singleton, ENNReal.toReal_mul]
          rw [sum_zmod2, sum_zmod2, sum_zmod2]
          simp only [m, zmod2LatentModel, bernZMod2Kernel, Kernel.coe_mk,
            ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0),
            bernZMod2_zero_toReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
            bernZMod2_zero_toReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
            bernZMod2_one_toReal (by norm_num : (3 / 4 : ℝ) ≤ 1),
            bernZMod2_one_toReal (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          norm_num
  have hkl_le : klDiv (jointEnc m ()) (jointGen m ()) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hkl_joint_eq]
    exact ENNReal.ofReal_le_ofReal hkl_sum_le
  have hgen_bound := genLatent_tv_and_expectation_bound m () () (by norm_num) hkl_le
  have hf_bound : |∫ x, f x ∂m.dataLaw - ∫ x, f x ∂(m.marginalGen ())| ≤
      Real.sqrt ((1 / 2 : ℝ) / 2) := by
    have h := hgen_bound.2.2 zero_le_one (measurable_of_countable f)
      (fun x => by simp only [f]; split_ifs <;> norm_num)
      (fun x => by simp only [f]; split_ifs <;> norm_num)
    simpa [one_mul] using h
  exact ⟨m, (), (), 1 / 2, f, by norm_num, htv_pos, helbo_eq.2.1, hkl_le,
    hgen_bound.2.1, hf_bound⟩

/-- **Witness 2 (Concrete Metric Pushforward `W₁` & 2-Step Reverse-Chain Diffusion Witness).** -/
theorem witness_metric_reverseChain_diffusion_zmod2 :
    ∃ (p₀ q₀ : Measure (ZMod 2)) (pStep qStep : ℕ → Kernel (ZMod 2) (ZMod 2))
      (ε_prior : ℝ) (ε_step : ℕ → ℝ),
      IsProbabilityMeasure p₀ ∧
      IsProbabilityMeasure q₀ ∧
      Probability.wasserstein1 ((Measure.dirac (0 : ℝ)).map (fun z => (2 : ℝ) * z))
          ((Measure.dirac (1 : ℝ)).map (fun z => (2 : ℝ) * z)) ≤
        ((2 : ℝ≥0) : ℝ≥0∞) * Probability.wasserstein1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ∧
      0 < ε_prior ∧
      klDiv (markovChainMarginal p₀ pStep 2) (markovChainMarginal q₀ qStep 2) ≤
        ENNReal.ofReal (ε_prior + ∑ t ∈ Finset.range 2, ε_step t) ∧
      (Metrics.tvDist (markovChainMarginal p₀ pStep 2)
          (markovChainMarginal q₀ qStep 2)).toReal ≤
        Real.sqrt ((ε_prior + ∑ t ∈ Finset.range 2, ε_step t) / 2) := by
  let p₀ : Measure (ZMod 2) := bernZMod2 (3 / 5)
  let q₀ : Measure (ZMod 2) := bernZMod2 (1 / 2)
  let pStep : ℕ → Kernel (ZMod 2) (ZMod 2) := fun _ =>
    bernZMod2Kernel (fun z => if z = 0 then (3 / 5 : ℝ) else 1 / 2)
  let qStep : ℕ → Kernel (ZMod 2) (ZMod 2) := fun _ =>
    bernZMod2Kernel (fun _ => (1 / 2 : ℝ))
  have hp0 : IsProbabilityMeasure p₀ := bernZMod2_isProb (by norm_num) (by norm_num)
  have hq0 : IsProbabilityMeasure q₀ := bernZMod2_isProb (by norm_num) (by norm_num)
  have hpStep : ∀ t, IsMarkovKernel (pStep t) := fun _ =>
    isMarkovKernel_bernZMod2Kernel (fun z => by split_ifs <;> norm_num)
      (fun z => by split_ifs <;> norm_num)
  have hqStep : ∀ t, IsMarkovKernel (qStep t) := fun _ =>
    isMarkovKernel_bernZMod2Kernel (fun _ => by norm_num) (fun _ => by norm_num)
  have hw_lip : Probability.wasserstein1 ((Measure.dirac (0 : ℝ)).map (fun z => (2 : ℝ) * z))
      ((Measure.dirac (1 : ℝ)).map (fun z => (2 : ℝ) * z)) ≤
      ((2 : ℝ≥0) : ℝ≥0∞) * Probability.wasserstein1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) := by
    have hlip : LipschitzWith (2 : ℝ≥0) (fun z : ℝ => (2 : ℝ) * z) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        simp only [Real.dist_eq, NNReal.coe_ofNat]
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact wasserstein1_pushforward_lipschitz_le (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))
      (measurable_const.mul measurable_id) hlip
  have hprior_kl : klDiv p₀ q₀ ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
    have hsupp : ∀ x : ZMod 2, p₀ {x} ≠ 0 → q₀ {x} ≠ 0 := by
      intro x _
      rcases zmod2_eq_zero_or_one x with rfl | rfl
      · change bernZMod2 (1 / 2) {(0 : ZMod 2)} ≠ 0; rw [bernZMod2_zero]; norm_num
      · change bernZMod2 (1 / 2) {(1 : ZMod 2)} ≠ 0; rw [bernZMod2_one]; norm_num
    rw [(klDiv_fintype_eq p₀ q₀ hsupp).1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt : ∀ x : ZMod 2,
        (p₀ {x}).toReal * Real.log ((p₀ {x}).toReal / (q₀ {x}).toReal) ≤
        (p₀ {x}).toReal * ((p₀ {x}).toReal / (q₀ {x}).toReal - 1) := by
      intro x
      have hpos : 0 < (p₀ {x}).toReal / (q₀ {x}).toReal := by
        rcases zmod2_eq_zero_or_one x with rfl | rfl
        · change 0 < (bernZMod2 (3 / 5) {0}).toReal / (bernZMod2 (1 / 2) {0}).toReal
          rw [bernZMod2_zero_toReal (by norm_num), bernZMod2_zero_toReal (by norm_num)]; norm_num
        · change 0 < (bernZMod2 (3 / 5) {1}).toReal / (bernZMod2 (1 / 2) {1}).toReal
          rw [bernZMod2_one_toReal (by norm_num), bernZMod2_one_toReal (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) ENNReal.toReal_nonneg
    calc ∑ x : ZMod 2, (p₀ {x}).toReal * Real.log ((p₀ {x}).toReal / (q₀ {x}).toReal)
        ≤ ∑ x : ZMod 2, (p₀ {x}).toReal * ((p₀ {x}).toReal / (q₀ {x}).toReal - 1) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ ≤ 1 / 10 := by
          rw [sum_zmod2]
          simp only [p₀, q₀,
            bernZMod2_zero_toReal (by norm_num : (0 : ℝ) ≤ 3 / 5),
            bernZMod2_zero_toReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
            bernZMod2_one_toReal (by norm_num : (3 / 5 : ℝ) ≤ 1),
            bernZMod2_one_toReal (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          norm_num
  have hstep_kl : ∀ t < 2,
      klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
        (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) ≤ ENNReal.ofReal (1 / 5 : ℝ) := by
    intro t _
    let μ := markovChainMarginal p₀ pStep t
    have : IsMarkovKernel (pStep t) := hpStep t
    have : IsMarkovKernel (qStep t) := hqStep t
    have : IsProbabilityMeasure μ :=
      @instIsProbabilityMeasureMarkovChainMarginal (ZMod 2) _ p₀ hp0 pStep hpStep t
    have hsupp : ∀ p : ZMod 2 × ZMod 2, (μ ⊗ₘ pStep t) {p} ≠ 0 → (μ ⊗ₘ qStep t) {p} ≠ 0 := by
      rintro ⟨x, y⟩ hxy
      have hprod : ({(x, y)} : Set (ZMod 2 × ZMod 2)) = {x} ×ˢ {y} := by ext q; simp [Prod.ext_iff]
      rw [hprod, Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
        lintegral_singleton] at hxy ⊢
      refine mul_ne_zero ?_ (right_ne_zero_of_mul hxy)
      rcases zmod2_eq_zero_or_one y with rfl | rfl
      · change bernZMod2 (1 / 2) {(0 : ZMod 2)} ≠ 0; rw [bernZMod2_zero]; norm_num
      · change bernZMod2 (1 / 2) {(1 : ZMod 2)} ≠ 0; rw [bernZMod2_one]; norm_num
    rw [(klDiv_fintype_eq (μ ⊗ₘ pStep t) (μ ⊗ₘ qStep t) hsupp).1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : ZMod 2,
        ∑ y : ZMod 2, ((μ ⊗ₘ pStep t) {(x, y)}).toReal *
          Real.log (((μ ⊗ₘ pStep t) {(x, y)}).toReal / ((μ ⊗ₘ qStep t) {(x, y)}).toReal) ≤
        (μ {x}).toReal * (1 / 5 : ℝ) := by
      intro x
      have hsingle : ∀ (κ : Kernel (ZMod 2) (ZMod 2)) [IsMarkovKernel κ] (y : ZMod 2),
          ((μ ⊗ₘ κ) {(x, y)}).toReal = (μ {x}).toReal * (κ x {y}).toReal := by
        intro κ _ y
        have hprod : ({(x, y)} : Set (ZMod 2 × ZMod 2)) = {x} ×ˢ {y} := by ext q; simp [Prod.ext_iff]
        rw [hprod, Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
          lintegral_singleton, ENNReal.toReal_mul, mul_comm]
      by_cases hμx : (μ {x}).toReal = 0
      · have h0 : ∀ y : ZMod 2, ((μ ⊗ₘ pStep t) {(x, y)}).toReal = 0 := fun y => by
          rw [hsingle (pStep t) y, hμx, zero_mul]
        simp [h0, hμx]
      · have hμx_pos : 0 < (μ {x}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμx)
        have hpt : ∀ y : ZMod 2,
            ((μ ⊗ₘ pStep t) {(x, y)}).toReal *
              Real.log (((μ ⊗ₘ pStep t) {(x, y)}).toReal / ((μ ⊗ₘ qStep t) {(x, y)}).toReal) ≤
            (μ {x}).toReal * ((pStep t x {y}).toReal *
              ((pStep t x {y}).toReal / (qStep t x {y}).toReal - 1)) := by
          intro y
          rw [hsingle (pStep t) y, hsingle (qStep t) y, mul_div_mul_left _ _ (ne_of_gt hμx_pos)]
          have hrat : 0 < (pStep t x {y}).toReal / (qStep t x {y}).toReal := by
            rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one y with rfl | rfl
            · change 0 < (bernZMod2 (3 / 5) {0}).toReal / (bernZMod2 (1 / 2) {0}).toReal
              rw [bernZMod2_zero_toReal (by norm_num), bernZMod2_zero_toReal (by norm_num)]; norm_num
            · change 0 < (bernZMod2 (3 / 5) {1}).toReal / (bernZMod2 (1 / 2) {1}).toReal
              rw [bernZMod2_one_toReal (by norm_num), bernZMod2_one_toReal (by norm_num)]; norm_num
            · change 0 < (bernZMod2 (1 / 2) {0}).toReal / (bernZMod2 (1 / 2) {0}).toReal
              rw [bernZMod2_zero_toReal (by norm_num)]; norm_num
            · change 0 < (bernZMod2 (1 / 2) {1}).toReal / (bernZMod2 (1 / 2) {1}).toReal
              rw [bernZMod2_one_toReal (by norm_num)]; norm_num
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hrat) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
        calc ∑ y : ZMod 2, ((μ ⊗ₘ pStep t) {(x, y)}).toReal *
                Real.log (((μ ⊗ₘ pStep t) {(x, y)}).toReal / ((μ ⊗ₘ qStep t) {(x, y)}).toReal)
            ≤ ∑ y : ZMod 2, (μ {x}).toReal * ((pStep t x {y}).toReal *
                ((pStep t x {y}).toReal / (qStep t x {y}).toReal - 1)) :=
              Finset.sum_le_sum fun y _ => hpt y
          _ = (μ {x}).toReal * ∑ y : ZMod 2, (pStep t x {y}).toReal *
                ((pStep t x {y}).toReal / (qStep t x {y}).toReal - 1) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (μ {x}).toReal * (1 / 5 : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              rw [sum_zmod2]
              rcases zmod2_eq_zero_or_one x with rfl | rfl
              · simp only [pStep, qStep, bernZMod2Kernel, Kernel.coe_mk, ↓reduceIte,
                  bernZMod2_zero_toReal (by norm_num : (0 : ℝ) ≤ 3 / 5),
                  bernZMod2_zero_toReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
                  bernZMod2_one_toReal (by norm_num : (3 / 5 : ℝ) ≤ 1),
                  bernZMod2_one_toReal (by norm_num : (1 / 2 : ℝ) ≤ 1)]
                norm_num
              · simp only [pStep, qStep, bernZMod2Kernel, Kernel.coe_mk,
                  (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte,
                  bernZMod2_zero_toReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
                  bernZMod2_one_toReal (by norm_num : (1 / 2 : ℝ) ≤ 1)]
                norm_num
    have hsum_μ : ∑ x : ZMod 2, (μ {x}).toReal = 1 := by
      have hu : (Set.univ : Set (ZMod 2)) =
          ⋃ x ∈ (Finset.univ : Finset (ZMod 2)), ({x} : Set (ZMod 2)) := by ext x; simp
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod 2)) : Set (ZMod 2))
          (fun x : ZMod 2 => ({x} : Set (ZMod 2))) := fun a _ b _ hab => Set.disjoint_singleton.mpr hab
      have h1 : ∑ x : ZMod 2, μ {x} = 1 := by
        rw [← measure_univ (μ := μ), hu,
          measure_biUnion_finset hdisj (fun x _ => measurableSet_singleton x)]
      have hr := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_sum (fun x _ => measure_ne_top _ _), ENNReal.toReal_one] at hr
      exact hr
    calc ∑ x : ZMod 2, ∑ y : ZMod 2, ((μ ⊗ₘ pStep t) {(x, y)}).toReal *
            Real.log (((μ ⊗ₘ pStep t) {(x, y)}).toReal / ((μ ⊗ₘ qStep t) {(x, y)}).toReal)
        ≤ ∑ x : ZMod 2, (μ {x}).toReal * (1 / 5 : ℝ) := Finset.sum_le_sum fun x _ => hrow x
      _ = (∑ x : ZMod 2, (μ {x}).toReal) * (1 / 5 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 5 := by rw [hsum_μ, one_mul]
  have hrc := @reverseChain_tvDist_le_sqrt_sum (ZMod 2) _ p₀ q₀ hp0 hq0 pStep qStep hpStep hqStep 2
    (1 / 10) (by norm_num) hprior_kl
    (fun _ => 1 / 5) (fun _ _ => by norm_num) hstep_kl
  exact ⟨p₀, q₀, pStep, qStep, 1 / 10, fun _ => 1 / 5, hp0, hq0, hw_lip, by norm_num,
    hrc.1, hrc.2⟩

/-- Concrete non-degenerate `Fin 2`-group supervised DRO family on `X = ZMod 2`, `Y = ZMod 2`. -/
def fin2GroupDROFamily (n : ℕ) (g : Fin 2) :
    BatchSetup (ZMod 2) (ZMod 2) (ZMod 2) (Fin 2) Unit n where
  world :=
    { population := if g = 0 then bernZMod2 (3 / 4) else bernZMod2 (1 / 4)
      task := bernZMod2Kernel
        (fun x => if g = 0 then (if x = 0 then 3 / 4 else 1 / 4) else (if x = 0 then 1 / 4 else 3 / 4)) }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((if g = 0 then bernZMod2 (3 / 4) else bernZMod2 (1 / 4)) ⊗ₘ
      bernZMod2Kernel
        (fun x => if g = 0 then (if x = 0 then 3 / 4 else 1 / 4) else (if x = 0 then 1 / 4 else 3 / 4))) n
  model θ x := if θ = 0 then x else x + 1
  algorithm := constAlgorithm (0 : Fin 2)
  loss o y := ((if o = y then (0 : ℝ) else 1 : ℝ) : EReal)

instance instIsProbFin2GroupDROPop (n : ℕ) (g : Fin 2) :
    IsProbabilityMeasure (fin2GroupDROFamily n g).world.population := by
  unfold fin2GroupDROFamily; dsimp only
  split_ifs <;> exact bernZMod2_isProb (by norm_num) (by norm_num)

instance instIsMarkovFin2GroupDROTask (n : ℕ) (g : Fin 2) :
    IsMarkovKernel (fin2GroupDROFamily n g).world.task := by
  unfold fin2GroupDROFamily; dsimp only
  exact isMarkovKernel_bernZMod2Kernel (fun x => by split_ifs <;> norm_num)
    (fun x => by split_ifs <;> norm_num)

instance instIsProbFin2GroupDROSamp (n : ℕ) (g : Fin 2) :
    IsProbabilityMeasure (fin2GroupDROFamily n g).sampling := by
  unfold fin2GroupDROFamily; dsimp only
  have : IsProbabilityMeasure (if g = 0 then bernZMod2 (3 / 4) else bernZMod2 (1 / 4)) := by
    split_ifs <;> exact bernZMod2_isProb (by norm_num) (by norm_num)
  have : IsMarkovKernel (bernZMod2Kernel
      (fun x => if g = 0 then (if x = 0 then 3 / 4 else 1 / 4) else (if x = 0 then 1 / 4 else 3 / 4))) :=
    isMarkovKernel_bernZMod2Kernel (fun x => by split_ifs <;> norm_num)
      (fun x => by split_ifs <;> norm_num)
  infer_instance

/-- **Witness 3A (Concrete Factor-`2` ERM-vs-DRO Separation & Exact Mixture Duality Witness).** -/
theorem witness_multiDist_factorK_sharp_fin2 :
    ∃ (groups : Fin 2 → BatchSetup (Fin 2) (ZMod 2) ℝ Bool Unit 1),
      (∀ g : Fin 2, IsProbabilityMeasure (groups g).world.population) ∧
      (∀ g : Fin 2, IsMarkovKernel (groups g).world.task) ∧
      (⨆ (w : Fin 2 → ℝ≥0∞) (_ : IsSimplexWeight w), mixtureEnnRisk groups w false) =
        worstGroupEnnRisk groups false ∧
      worstGroupEnnRisk groups false = (2 : ℝ≥0∞) * uniformAvgEnnRisk groups false ∧
      uniformAvgEnnRisk groups false < uniformAvgEnnRisk groups true ∧
      worstGroupEnnRisk groups true < worstGroupEnnRisk groups false := by
  let groups := factorKSepFamily 2
  have hsep := familySetup_erm_vs_dro_factorK_separation 2 le_rfl
  have hdual := familySetup_mixture_duality groups false
  have hsharp : worstGroupEnnRisk groups false = (2 : ℝ≥0∞) * uniformAvgEnnRisk groups false := by
    simpa [groups, Fintype.card_fin] using hsep.2.2.1
  exact ⟨groups, hsep.1, hsep.2.1, hdual, hsharp, hsep.2.2.2.1, hsep.2.2.2.2⟩

/-- **Witness 3B (Concrete Finite-Sample Multi-Distribution Group-DRO PAC Witness on `Fin 2 × ZMod 2`).** -/
theorem witness_multiDist_groupDRO_pac_fin2 :
    ∃ (𝓗 : Finset (Fin 2)) (ε δ : ℝ) (n : ℕ),
      0 < ε ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ⌈Real.log (2 * (Fintype.card (Fin 2) : ℝ) * (𝓗.card : ℝ) / δ) / (2 * ε ^ 2)⌉₊ ≤ n ∧
      (∀ g : Fin 2, Sampling.IID (dataLaw (fin2GroupDROFamily n g))
        (fin2GroupDROFamily n g).sampling) ∧
      ENNReal.ofReal (1 - δ) ≤
        multiGroupSampleLaw (fin2GroupDROFamily n)
          {D | (∀ g : Fin 2, ∀ θ ∈ 𝓗,
                  |realEmpRisk (fin2GroupDROFamily n g) (D g) θ -
                    realRisk (fin2GroupDROFamily n g) θ| ≤ ε) ∧
               (∀ θ ∈ 𝓗,
                  |worstGroupEmpRisk (fin2GroupDROFamily n) D θ -
                    worstGroupRisk (fin2GroupDROFamily n) θ| ≤ ε) ∧
               (∀ θ_hat ∈ 𝓗,
                  (∀ θ ∈ 𝓗,
                    worstGroupEmpRisk (fin2GroupDROFamily n) D θ_hat ≤
                      worstGroupEmpRisk (fin2GroupDROFamily n) D θ) →
                  ∀ θ ∈ 𝓗,
                    worstGroupRisk (fin2GroupDROFamily n) θ_hat ≤
                      worstGroupRisk (fin2GroupDROFamily n) θ + 2 * ε)} := by
  let 𝓗 : Finset (Fin 2) := Finset.univ
  have hiid : ∀ g : Fin 2, Sampling.IID (dataLaw (fin2GroupDROFamily 28 g))
      (fin2GroupDROFamily 28 g).sampling := fun _ => rfl
  have hrange : ∀ g : Fin 2, ∀ θ ∈ 𝓗, ∀ z : ZMod 2 × ZMod 2,
      pointLossReal (fin2GroupDROFamily 28 g) θ z ∈ Set.Icc (0 : ℝ) 1 := by
    intro g θ _ z
    unfold pointLossReal pointLoss fin2GroupDROFamily
    dsimp only
    rw [EReal.toReal_coe]
    split_ifs <;> norm_num
  have hmeas : ∀ g : Fin 2, ∀ θ ∈ 𝓗, Measurable (pointLossReal (fin2GroupDROFamily 28 g) θ) :=
    fun _ _ _ => measurable_of_countable _
  have hlog2 : Real.log (2 : ℝ) < 7 / 10 := by
    have h2 : (2 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 7 := by norm_num
    have hexp1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2 : ℝ) ^ 10 < Real.exp 7 := by
      have h1 : (2718 / 1000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h1
      simpa using h2.trans h1
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    linarith
  have hn_bound :
      ⌈Real.log (2 * (Fintype.card (Fin 2) : ℝ) * (𝓗.card : ℝ) / (1 / 4 : ℝ)) /
          (2 * (1 / 4 : ℝ) ^ 2)⌉₊ ≤ 28 := by
    refine Nat.ceil_le.mpr ?_
    have harg : 2 * (Fintype.card (Fin 2) : ℝ) * (𝓗.card : ℝ) / (1 / 4 : ℝ) = (2 : ℝ) ^ 5 := by
      simp [𝓗, Fintype.card_fin]; norm_num
    rw [harg, Real.log_pow]
    have hEq : ((5 : ℕ) : ℝ) * Real.log 2 / (2 * (1 / 4 : ℝ) ^ 2) = 40 * Real.log 2 := by
      norm_num; ring
    rw [hEq]
    push_cast
    linarith
  have hpac := familySetup_worstGroup_pac_bound (fin2GroupDROFamily 28) hiid 𝓗 Finset.univ_nonempty
    hrange hmeas (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hn_bound
  exact ⟨𝓗, 1 / 4, 1 / 4, 28, by norm_num, ⟨by norm_num, by norm_num⟩, hn_bound, hiid, hpac⟩

end ConcreteWitnesses

/-! ## Section 5: Layer 4 `TheoremFamily` & Kernel-Checked Dominance Hierarchy -/

section Families

/-- **`Objects.GenerativeSetup` KL → TV + Functional Transfer `TheoremFamily`**. -/
def genSetupPinskerFamily (X Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace D]
    (θ : Θ) {ε : ℝ} (hε : 0 ≤ ε) :
    TheoremFamily (GenerativeSetup X Θ U T D) where
  region := {s | IsProbabilityMeasure s.world.dataLaw.snd ∧
    IsProbabilityMeasure (s.model θ ()) ∧
    klDiv s.world.dataLaw.snd (s.model θ ()) ≤ ENNReal.ofReal ε}
  conclusion := fun s =>
    (Metrics.tvDist s.world.dataLaw.snd (s.model θ ())).toReal ≤ Real.sqrt (ε / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : X → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂s.world.dataLaw.snd - ∫ x, f x ∂(s.model θ ())| ≤ B * Real.sqrt (ε / 2)
  family := .generalization
  signature :=
    { observable := .distributionDiscrepancy
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := by
    rintro s ⟨hprob1, hprob2, hkl⟩
    have : IsProbabilityMeasure s.world.dataLaw.snd := hprob1
    have : IsProbabilityMeasure (s.model θ ()) := hprob2
    exact genSetup_tv_and_expectation_bound s θ hε hkl

/-- **`LatentGenModel` ELBO → TV + Functional Transfer `ClaimSpec`** (subsumed by
`genSetupPinskerFamily` via `DominatesVia`). -/
def latentELBOTransferSpec (X Z Θ Φ : Type*) [MeasurableSpace X] [MeasurableSpace Z]
    (θ : Θ) (φ : Φ) (ε : ℝ) : ClaimSpec (LatentGenModel X Z Θ Φ) where
  region := {m | IsProbabilityMeasure m.dataLaw ∧
    IsProbabilityMeasure m.latentPrior ∧
    IsMarkovKernel (m.decoder θ) ∧
    IsMarkovKernel (m.encoder φ) ∧
    klDiv (jointEnc m φ) (jointGen m θ) ≤ ENNReal.ofReal ε}
  conclusion := fun m =>
    (Metrics.tvDist m.dataLaw (m.marginalGen θ)).toReal ≤ Real.sqrt (ε / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : X → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂m.dataLaw - ∫ x, f x ∂(m.marginalGen θ)| ≤ B * Real.sqrt (ε / 2)
  family := .generalization
  signature :=
    { observable := .distributionDiscrepancy
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }

/-- Embed any `LatentGenModel` into `Objects.GenerativeSetup` via `World.ofLaw m.dataLaw` and
`model θ _ := m.marginalGen θ`. -/
def latentModelToGenSetup {X Z Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (θ₀ : Θ) (m : LatentGenModel X Z Θ Φ) : GenerativeSetup X Θ Unit ℕ Unit where
  world := World.ofLaw m.dataLaw
  sampling := Measure.dirac ()
  model θ _ := m.marginalGen θ
  algorithm := constAlgorithm θ₀
  loss _ _ := 0

/-- **Kernel-checked cross-type dominance (`GenerativeSetup Pinsker ⪰ LatentGenModel ELBO`)**:
via `latentModelToGenSetup` and data-processing (`genLatent_kl_le_joint_kl`). -/
theorem genSetupPinsker_dominates_latentELBO (X Z Θ Φ : Type*)
    [MeasurableSpace X] [MeasurableSpace Z]
    (θ : Θ) (φ : Φ) {ε : ℝ} (hε : 0 ≤ ε) :
    DominatesVia (latentModelToGenSetup (X := X) (Z := Z) (Θ := Θ) (Φ := Φ) θ)
      (genSetupPinskerFamily X Θ Unit ℕ Unit θ hε).toClaimSpec
      (latentELBOTransferSpec X Z Θ Φ θ φ ε) := by
  constructor
  · rintro m ⟨hprobD, hprobP, hdec, henc, helbo⟩
    have : IsProbabilityMeasure m.dataLaw := hprobD
    have : IsProbabilityMeasure m.latentPrior := hprobP
    have : IsMarkovKernel (m.decoder θ) := hdec
    have : IsMarkovKernel (m.encoder φ) := henc
    have hsnd : (latentModelToGenSetup θ m).world.dataLaw.snd = m.dataLaw :=
      World.ofLaw_snd m.dataLaw
    refine ⟨?_, ?_, ?_⟩
    · rw [hsnd]; exact hprobD
    · exact LatentGenModel.isProbabilityMeasure_marginalGen m θ
    · rw [hsnd]
      exact (genLatent_kl_le_joint_kl m θ φ).trans helbo
  · rintro m ⟨hprobD, _, _, _, _⟩ hconc
    have : IsProbabilityMeasure m.dataLaw := hprobD
    simpa [genSetupPinskerFamily, latentELBOTransferSpec, latentModelToGenSetup,
      World.ofLaw_snd] using hconc

/-- Embed any `Objects.World.DiffGen E Θ` into `Objects.GenerativeSetup` via `World.ofLaw`. -/
def diffGenToGenSetup {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (θ₀ : Θ) (w : World.DiffGen E Θ) : GenerativeSetup E Θ Unit ℕ Unit where
  world := World.ofLaw w.dataLaw
  sampling := Measure.dirac ()
  model θ _ := w.genLaw θ
  algorithm := constAlgorithm θ₀
  loss _ _ := 0

/-- **`Objects.World.DiffGen` Score-Matching Transfer `ClaimSpec`** (subsumed by
`genSetupPinskerFamily` via `DominatesVia`). -/
def diffGenScoreTransferSpec (E Θ : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (θ : Θ) (T : ℕ) (ε_prior : ℝ) (ε_step : ℕ → ℝ) :
    ClaimSpec (World.DiffGen E Θ) where
  region := {w | ∃ (p₀ q₀ : Measure E) (_ : IsProbabilityMeasure p₀) (_ : IsProbabilityMeasure q₀)
      (pStep qStep : ℕ → Kernel E E)
      (_ : ∀ t, IsMarkovKernel (pStep t)) (_ : ∀ t, IsMarkovKernel (qStep t))
      (τ : ℕ → ℝ),
      w.dataLaw = markovChainMarginal p₀ pStep T ∧
      w.genLaw θ = markovChainMarginal q₀ qStep T ∧
      klDiv p₀ q₀ ≤ ENNReal.ofReal ε_prior ∧
      (∀ t < T, klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
          (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) ≤
        w.timeWeight (τ t) *
          ∫⁻ x, ENNReal.ofReal (‖w.scoreNet θ (τ t) x - w.trueScore (τ t) x‖ ^ 2)
            ∂(markovChainMarginal p₀ pStep t)) ∧
      (∀ t < T, w.timeWeight (τ t) *
          ∫⁻ x, ENNReal.ofReal (‖w.scoreNet θ (τ t) x - w.trueScore (τ t) x‖ ^ 2)
            ∂(markovChainMarginal p₀ pStep t) ≤ ENNReal.ofReal (ε_step t))}
  conclusion := fun w =>
    (Metrics.tvDist w.dataLaw (w.genLaw θ)).toReal ≤
      Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : E → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂w.dataLaw - ∫ x, f x ∂(w.genLaw θ)| ≤
        B * Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2)
  family := .generalization
  signature :=
    { observable := .distributionDiscrepancy
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }

/-- **Kernel-checked cross-type dominance (`GenerativeSetup Pinsker ⪰ DiffGen Score-Matching`)**:
via `diffGenToGenSetup` and reverse-chain KL telescoping (`reverseChain_tvDist_le_sqrt_sum`). -/
theorem genSetupPinsker_dominates_diffGenScore (E Θ : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (θ : Θ) (T : ℕ) {ε_prior : ℝ} (hεp : 0 ≤ ε_prior)
    {ε_step : ℕ → ℝ} (hεs : ∀ t < T, 0 ≤ ε_step t) :
    DominatesVia (diffGenToGenSetup (E := E) (Θ := Θ) θ)
      (genSetupPinskerFamily E Θ Unit ℕ Unit θ
        (add_nonneg hεp (Finset.sum_nonneg fun t ht => hεs t (Finset.mem_range.mp ht)))).toClaimSpec
      (diffGenScoreTransferSpec E Θ θ T ε_prior ε_step) := by
  constructor
  · rintro w ⟨p₀, q₀, hp0, hq0, pStep, qStep, hpStep, hqStep, τ, hdata, hgen, hprior, hlocal, hscore⟩
    have : IsProbabilityMeasure p₀ := hp0
    have : IsProbabilityMeasure q₀ := hq0
    have : ∀ t, IsMarkovKernel (pStep t) := hpStep
    have : ∀ t, IsMarkovKernel (qStep t) := hqStep
    have : IsProbabilityMeasure w.dataLaw := by rw [hdata]; infer_instance
    have : IsProbabilityMeasure (w.genLaw θ) := by rw [hgen]; infer_instance
    have hsnd : (diffGenToGenSetup θ w).world.dataLaw.snd = w.dataLaw :=
      World.ofLaw_snd w.dataLaw
    have hrc := reverseChain_tvDist_le_sqrt_sum p₀ q₀ pStep qStep T hεp hprior hεs
      (fun t ht => (hlocal t ht).trans (hscore t ht))
    refine ⟨?_, ?_, ?_⟩
    · rw [hsnd]; infer_instance
    · exact ‹IsProbabilityMeasure (w.genLaw θ)›
    · rw [hsnd, hdata]
      dsimp only [diffGenToGenSetup]
      rw [hgen]
      exact hrc.1
  · rintro w ⟨p₀, q₀, hp0, hq0, pStep, qStep, hpStep, hqStep, _, hdata, _, _, _, _⟩ hconc
    have : IsProbabilityMeasure p₀ := hp0
    have : ∀ t, IsMarkovKernel (pStep t) := hpStep
    have : IsProbabilityMeasure w.dataLaw := by rw [hdata]; infer_instance
    simpa [genSetupPinskerFamily, diffGenScoreTransferSpec, diffGenToGenSetup,
      World.ofLaw_snd] using hconc

/-- **Multi-Group Group-DRO PAC `TheoremFamily`** on `G → BatchSetup X Y O Θ U n`. -/
def groupDROPACFamily (G X Y O Θ U : Type*) [Fintype G] [Nonempty G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} (𝓗 : Finset Θ) (h𝓗 : 𝓗.Nonempty) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hn : ⌈Real.log (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ) / (2 * ε ^ 2)⌉₊ ≤ n) :
    TheoremFamily (G → BatchSetup X Y O Θ U n) where
  region := {groups |
    (∀ g, IsProbabilityMeasure (groups g).world.population) ∧
    (∀ g, IsMarkovKernel (groups g).world.task) ∧
    (∀ g, IsProbabilityMeasure (groups g).sampling) ∧
    (∀ g, Sampling.IID (dataLaw (groups g)) (groups g).sampling) ∧
    (∀ g, ∀ θ ∈ 𝓗, ∀ z : X × Y, pointLossReal (groups g) θ z ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ g, ∀ θ ∈ 𝓗, Measurable (pointLossReal (groups g) θ))}
  conclusion := fun groups =>
    ∃ (hsf : ∀ g, SigmaFinite (groups g).sampling),
      ENNReal.ofReal (1 - δ) ≤
        @multiGroupSampleLaw G X Y O Θ U _ _ _ n _ groups hsf
          {D | (∀ g : G, ∀ θ ∈ 𝓗, |realEmpRisk (groups g) (D g) θ - realRisk (groups g) θ| ≤ ε) ∧
               (∀ θ ∈ 𝓗, |worstGroupEmpRisk groups D θ - worstGroupRisk groups θ| ≤ ε) ∧
               (∀ θ_hat ∈ 𝓗,
                  (∀ θ ∈ 𝓗, worstGroupEmpRisk groups D θ_hat ≤ worstGroupEmpRisk groups D θ) →
                  ∀ θ ∈ 𝓗, worstGroupRisk groups θ_hat ≤ worstGroupRisk groups θ + 2 * ε)}
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro groups ⟨hprobP, hmk, hprobS, hiid, hrange, hmeas⟩
    have : ∀ g, IsProbabilityMeasure (groups g).world.population := hprobP
    have : ∀ g, IsMarkovKernel (groups g).world.task := hmk
    have : ∀ g, IsProbabilityMeasure (groups g).sampling := hprobS
    exact ⟨fun g => inferInstance,
      familySetup_worstGroup_pac_bound groups hiid 𝓗 h𝓗 hrange hmeas hε hδ hδ1 hn⟩

/-- **Single-Group Finite-Class Hoeffding PAC `ClaimSpec`** on `BatchSetup X Y O Θ U n`
(subsumed by `groupDROPACFamily` on `G = Unit` via `DominatesVia`). -/
def singleGroupHoeffdingPACSpec (X Y O Θ U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} (𝓗 : Finset Θ) (ε δ : ℝ) :
    ClaimSpec (BatchSetup X Y O Θ U n) where
  region := {s |
    IsProbabilityMeasure s.world.population ∧
    IsMarkovKernel s.world.task ∧
    IsProbabilityMeasure s.sampling ∧
    Sampling.IID (dataLaw s) s.sampling ∧
    (∀ θ ∈ 𝓗, ∀ z : X × Y, pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ θ ∈ 𝓗, Measurable (pointLossReal s θ))}
  conclusion := fun s =>
    ENNReal.ofReal (1 - δ) ≤
      s.sampling
        {d | (∀ θ ∈ 𝓗, |realEmpRisk s d θ - realRisk s θ| ≤ ε) ∧
             (∀ θ_hat ∈ 𝓗,
                (∀ θ ∈ 𝓗, realEmpRisk s d θ_hat ≤ realEmpRisk s d θ) →
                ∀ θ ∈ 𝓗, realRisk s θ_hat ≤ realRisk s θ + 2 * ε)}
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }

/-- **Kernel-checked cross-type dominance (`Group-DRO PAC ⪰ Single-Group Hoeffding PAC`)**:
embedding a single `BatchSetup` as a `Unit`-indexed family (`fun _ => s`) recovers standard
single-group finite-class Hoeffding PAC directly from `groupDROPACFamily`. -/
theorem groupDROPAC_dominates_singleGroup (X Y O Θ U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} (𝓗 : Finset Θ) (h𝓗 : 𝓗.Nonempty) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hn : ⌈Real.log (2 * (Fintype.card Unit : ℝ) * (𝓗.card : ℝ) / δ) / (2 * ε ^ 2)⌉₊ ≤ n) :
    DominatesVia (fun s : BatchSetup X Y O Θ U n => fun _ : Unit => s)
      (groupDROPACFamily Unit X Y O Θ U 𝓗 h𝓗 hε hδ hδ1 hn).toClaimSpec
      (singleGroupHoeffdingPACSpec X Y O Θ U 𝓗 ε δ) := by
  constructor
  · rintro s ⟨hprobP, hmk, hprobS, hiid, hrange, hmeas⟩
    exact ⟨fun _ => hprobP, fun _ => hmk, fun _ => hprobS, fun _ => hiid,
      fun _ => hrange, fun _ => hmeas⟩
  · rintro s ⟨_, _, hprobS, _, _, _⟩ ⟨hsf, hpac⟩
    have : IsProbabilityMeasure s.sampling := hprobS
    let eval0 : (Unit → Fin n → X × Y) → (Fin n → X × Y) := fun D => D ()
    have hmp : MeasurePreserving eval0
        (@multiGroupSampleLaw Unit X Y O Θ U _ _ _ n _ (fun _ => s) hsf) s.sampling :=
      measurePreserving_eval (fun _ : Unit => s.sampling) ()
    let GoodSingle : Set (Fin n → X × Y) :=
      {d | (∀ θ ∈ 𝓗, |realEmpRisk s d θ - realRisk s θ| ≤ ε) ∧
           (∀ θ_hat ∈ 𝓗,
              (∀ θ ∈ 𝓗, realEmpRisk s d θ_hat ≤ realEmpRisk s d θ) →
              ∀ θ ∈ 𝓗, realRisk s θ_hat ≤ realRisk s θ + 2 * ε)}
    have hsub :
        {D : Unit → Fin n → X × Y |
          (∀ g : Unit, ∀ θ ∈ 𝓗, |realEmpRisk s (D g) θ - realRisk s θ| ≤ ε) ∧
          (∀ θ ∈ 𝓗, |worstGroupEmpRisk (fun _ : Unit => s) D θ -
            worstGroupRisk (fun _ : Unit => s) θ| ≤ ε) ∧
          (∀ θ_hat ∈ 𝓗,
            (∀ θ ∈ 𝓗, worstGroupEmpRisk (fun _ : Unit => s) D θ_hat ≤
              worstGroupEmpRisk (fun _ : Unit => s) D θ) →
            ∀ θ ∈ 𝓗, worstGroupRisk (fun _ : Unit => s) θ_hat ≤
              worstGroupRisk (fun _ : Unit => s) θ + 2 * ε)} ⊆
        eval0 ⁻¹' GoodSingle := by
      rintro D ⟨hall, _, herm⟩
      refine ⟨hall (), fun θ_hat hhat hmin θ hθ => ?_⟩
      have hwg_emp : ∀ θ' : Θ, worstGroupEmpRisk (fun _ : Unit => s) D θ' =
          realEmpRisk s (D ()) θ' := fun θ' => by
        unfold worstGroupEmpRisk
        simp
      have hwg_risk : ∀ θ' : Θ, worstGroupRisk (fun _ : Unit => s) θ' =
          realRisk s θ' := fun θ' => by
        unfold worstGroupRisk
        simp
      have hmin' : ∀ θ' ∈ 𝓗, worstGroupEmpRisk (fun _ : Unit => s) D θ_hat ≤
          worstGroupEmpRisk (fun _ : Unit => s) D θ' := by
        intro θ' hθ'
        rw [hwg_emp, hwg_emp]
        exact hmin θ' hθ'
      have hres := herm θ_hat hhat hmin' θ hθ
      rwa [hwg_risk, hwg_risk] at hres
    calc ENNReal.ofReal (1 - δ)
        ≤ (@multiGroupSampleLaw Unit X Y O Θ U _ _ _ n _ (fun _ => s) hsf)
            (eval0 ⁻¹' GoodSingle) := hpac.trans (measure_mono hsub)
      _ ≤ ((@multiGroupSampleLaw Unit X Y O Θ U _ _ _ n _ (fun _ => s) hsf).map eval0)
            GoodSingle := Measure.le_map_apply hmp.measurable.aemeasurable GoodSingle
      _ = s.sampling GoodSingle := by rw [hmp.map_eq]

end Families

end OpenTheory.Theorems.Generalization.GenerativeModeling
