import Assumptions.Generative.Contexts
import Assumptions.Sampling
import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Foundations.Probability.Wasserstein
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

Populates OpenTheory's generative-modeling and multi-distribution L3 contexts
(`GenMeasContext`, `GenMetricContext`, `GenDiffContext`, `GenLatentContext`, and
`MultiDistContext` in `Assumptions.Generative.Contexts`) with kernel-checked predictive deep
learning theorems reusing Mathlib `InformationTheory.klDiv`, OpenTheory's
`Foundations/Probability/{TotalVariation,Pinsker,Wasserstein}.lean`, and StatLean's finite-class
Hoeffding uniform convergence:

1. **Section 1 — Latent-Variable Generative Models & Variational ELBO (`GenLatentContext`, `GenMeasContext`):**
   * `genLatent_kl_le_joint_kl`: Exact joint-to-marginal Data-Processing / ELBO inequality
     `klDiv p_data (marginalGen θ) ≤ klDiv (p_data ⊗ₘ q_φ) ((p_z ⊗ₘ p_θ).map Prod.swap)`.
   * `genLatent_joint_kl_eq_marginal_add_posterior_kl` &
     `genLatent_joint_kl_eq_marginal_add_condKernel_kl`: Exact general measure-theoretic
     variational gap identity via Mathlib's `InformationTheory.klDiv_compProd_eq_add` separating
     the marginal generative KL from the amortized inference / posterior mismatch KL.
   * `klDiv_fintype_eq` & `elbo_exact_decomposition`: Exact finite/discrete ELBO decomposition
     `discreteMarginalKL ctx θ + discretePosteriorKL ctx θ φ = -discreteEntropy ctx - discreteELBO ctx θ φ`,
     with `discreteELBO` proved equal to reconstruction expectation minus prior KL, and linked
     exactly to Mathlib's `InformationTheory.klDiv`.
   * `abs_integral_sub_le_bound_mul_tvDist`, `genMeas_tv_and_expectation_bound`, and
     `genLatent_tv_and_expectation_bound`: End-to-end Pinsker + `[0, B]`-bounded evaluation
     functional risk transfer `|E_{p_data}[f] - E_{p_θ}[f]| ≤ B * √(ε / 2)`.

2. **Section 2 — Metric Generators, Wasserstein-1 Stability & Discrete-Time Reverse-Chain Diffusion (`GenMetricContext`, `GenDiffContext`):**
   * `wasserstein1_pushforward_lipschitz_le`: An `L`-Lipschitz decoder maps `W₁(p_z, q_z)` to at
     most `L * W₁(p_z, q_z)`.
   * `wasserstein1_map_le_lintegral_edist`, `wasserstein1_map_le_of_pointwise_edist`, and
     `wasserstein1_decoder_error_and_prior_shift`: Synchronous-coupling generator approximation
     bound `W₁(p_z.map g₁, q_z.map g₂) ≤ L * W₁(p_z, q_z) + δ` and downstream Kantorovich–Rubinstein
     transfer on `GenMetricContext` (`genMetric_lipschitz_eval_transfer`).
   * `reverseChain_klDiv_le_sum` & `reverseChain_tvDist_le_sqrt_sum`: Discrete-time reverse-step
     KL telescoping bound via `klDiv_map_le` + `klDiv_compProd_eq_add` + Pinsker:
     `TV(p_T, q_T) ≤ √((ε_prior + ∑_{t < T} ε_t) / 2)`.
   * `genDiff_scoreError_tv_and_expectation_bound` & `genDiff_scoreError_wasserstein1_bound`:
     End-to-end `GenDiffContext` score-matching error to TV, bounded functional, and bounded-diameter
     `W₁` generative-distribution bounds.

3. **Section 3 — Multi-Distribution / Group-DRO Duality, Amplification & Finite-Sample PAC Bounds (`MultiDistContext`):**
   * `multiDist_mixture_duality` & `multiDist_mixture_duality_real`: Exact minimax / mixture
     duality `⨆ (w ∈ Δ(G)), ∑_g w_g R_g(θ) = worstGroupEnnRisk θ`.
   * `multiDist_worstGroup_le_card_mul_avg` & `multiDist_erm_vs_dro_factorK_separation`: General
     factor-`K` worst-group amplification envelope `avgRisk ≤ worstGroupRisk ≤ K * avgRisk` and
     sharp attainment for every `K ≥ 2` separating uniform-average ERM from Group-DRO.
   * `multiDist_uniformDeviation_le`, `multiDist_worstGroup_uniformDeviation_le`, and
     `multiDist_worstGroup_pac_bound`: High-probability uniform control across all `G` groups and
     all hypotheses `𝓗` simultaneously, yielding `|worstGroupEmpRisk - worstGroupRisk| ≤ ε` and
     Group-DRO ERM excess risk `≤ 2 * ε` with sample complexity `⌈log(2 |G| |𝓗| / δ) / (2 ε²)⌉₊`
     per group.

4. **Section 4 — Concrete Non-Vacuous Witnesses:**
   * `witness_genLatent_elbo_pinsker_zmod2`: Concrete non-degenerate `ZMod 2` latent-variable model
     with strictly positive marginal gap and strictly positive amortization gap certifying
     `elbo_exact_decomposition` and `genLatent_tv_and_expectation_bound`.
   * `witness_metric_reverseChain_diffusion_zmod2`: Concrete 2-step reverse Markov chain on
     `ZMod 2` + 2-Lipschitz pushforward on `ℝ` certifying `reverseChain_tvDist_le_sqrt_sum` and
     `wasserstein1_pushforward_lipschitz_le`.
   * `witness_multiDist_factorK_sharp_fin2` & `witness_multiDist_groupDRO_pac_fin2`: Concrete
     non-degenerate `Fin 2`-group DRO instances certifying mixture duality, exact factor-`2`
     ERM-vs-DRO separation, and the finite-sample Group-DRO PAC bound at explicit `(ε, δ, n)`.

Zero `sorry`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Finset
open scoped Classical ENNReal NNReal

namespace OpenTheory.Generative.GenerativeModelingTheory

open OpenTheory.Assumptions
open OpenTheory.Generative
open OpenTheory.Probability

/-! ## Section 1: Latent-Variable Generative Models & Variational ELBO -/

section LatentGenerativeELBO

variable {X Z Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Joint variational (recognition) distribution `q_φ(x, z) = p_data(x) q_φ(z | x)` on `X × Z`. -/
def jointEnc (ctx : GenLatentContext X Z Θ Φ) (φ : Φ) : Measure (X × Z) :=
  ctx.dataLaw ⊗ₘ ctx.encoder φ

/-- Joint generative distribution `p_θ(x, z) = p(z) p_θ(x | z)` pushed onto `X × Z`. -/
def jointGen (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) : Measure (X × Z) :=
  (ctx.latentPrior ⊗ₘ ctx.decoder θ).map Prod.swap

/-- The `X`-marginal of the joint variational distribution `jointEnc ctx φ` is `ctx.dataLaw`. -/
theorem jointEnc_map_fst (ctx : GenLatentContext X Z Θ Φ) (φ : Φ)
    [SFinite ctx.dataLaw] [IsMarkovKernel (ctx.encoder φ)] :
    (jointEnc ctx φ).map Prod.fst = ctx.dataLaw := by
  unfold jointEnc
  exact Measure.fst_compProd ctx.dataLaw (ctx.encoder φ)

/-- The `X`-marginal of the joint generative distribution `jointGen ctx θ` is `ctx.marginalGen θ`. -/
theorem jointGen_map_fst (ctx : GenLatentContext X Z Θ Φ) (θ : Θ)
    [SFinite ctx.latentPrior] [IsSFiniteKernel (ctx.decoder θ)] :
    (jointGen ctx θ).map Prod.fst = ctx.marginalGen θ := by
  unfold jointGen GenLatentContext.marginalGen
  rw [Measure.map_map measurable_fst measurable_swap]
  have hcomp : (Prod.fst ∘ Prod.swap : Z × X → X) = Prod.snd := rfl
  rw [hcomp]
  exact Measure.snd_compProd ctx.latentPrior (ctx.decoder θ)

instance instIsFiniteMeasureJointEnc (ctx : GenLatentContext X Z Θ Φ) (φ : Φ)
    [IsFiniteMeasure ctx.dataLaw] [IsMarkovKernel (ctx.encoder φ)] :
    IsFiniteMeasure (jointEnc ctx φ) := by
  unfold jointEnc
  infer_instance

instance instIsFiniteMeasureJointGen (ctx : GenLatentContext X Z Θ Φ) (θ : Θ)
    [IsFiniteMeasure ctx.latentPrior] [IsMarkovKernel (ctx.decoder θ)] :
    IsFiniteMeasure (jointGen ctx θ) := by
  unfold jointGen
  exact (Measure.isFiniteMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

instance instIsProbabilityMeasureJointEnc (ctx : GenLatentContext X Z Θ Φ) (φ : Φ)
    [IsProbabilityMeasure ctx.dataLaw] [IsMarkovKernel (ctx.encoder φ)] :
    IsProbabilityMeasure (jointEnc ctx φ) := by
  unfold jointEnc
  infer_instance

instance instIsProbabilityMeasureJointGen (ctx : GenLatentContext X Z Θ Φ) (θ : Θ)
    [IsProbabilityMeasure ctx.latentPrior] [IsMarkovKernel (ctx.decoder θ)] :
    IsProbabilityMeasure (jointGen ctx θ) := by
  unfold jointGen
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

/-- **Theorem 1A (Exact Joint-to-Marginal Data-Processing / Variational ELBO Inequality):**
for any latent-variable generative model `ctx`, minimizing the joint variational KL divergence
`KL(p_data ⊗ₘ q_φ ‖ p_θ(x, z))` upper-bounds the exact marginal data KL divergence
`KL(p_data ‖ p_θ)`. -/
theorem genLatent_kl_le_joint_kl (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsFiniteMeasure ctx.dataLaw] [IsFiniteMeasure ctx.latentPrior]
    [IsMarkovKernel (ctx.decoder θ)] [IsMarkovKernel (ctx.encoder φ)] :
    klDiv ctx.dataLaw (ctx.marginalGen θ) ≤ klDiv (jointEnc ctx φ) (jointGen ctx θ) := by
  calc klDiv ctx.dataLaw (ctx.marginalGen θ)
      = klDiv ((jointEnc ctx φ).map Prod.fst) ((jointGen ctx θ).map Prod.fst) := by
          rw [jointEnc_map_fst ctx φ, jointGen_map_fst ctx θ]
    _ ≤ klDiv (jointEnc ctx φ) (jointGen ctx θ) :=
          klDiv_map_le (jointEnc ctx φ) (jointGen ctx θ) measurable_fst

/-- **Theorem 1A' (Exact General Posterior-Chain-Rule Variational Identity):**
whenever `posterior : Kernel X Z` is a Markov disintegration of `jointGen ctx θ` with respect to
its `X`-marginal `ctx.marginalGen θ`, the joint variational KL divergence decomposes **exactly**
into the marginal generative KL plus the conditional posterior (amortization) KL gap:
`KL(p_data ⊗ₘ q_φ ‖ p_θ(x, z)) = KL(p_data ‖ p_θ) + KL(p_data ⊗ₘ q_φ ‖ p_data ⊗ₘ p_θ(·|x))`. -/
theorem genLatent_joint_kl_eq_marginal_add_posterior_kl
    (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsFiniteMeasure ctx.dataLaw] [IsFiniteMeasure ctx.latentPrior]
    [IsMarkovKernel (ctx.decoder θ)] [IsMarkovKernel (ctx.encoder φ)]
    (posterior : Kernel X Z) [IsMarkovKernel posterior]
    (hdis : ctx.marginalGen θ ⊗ₘ posterior = jointGen ctx θ) :
    klDiv (jointEnc ctx φ) (jointGen ctx θ) =
      klDiv ctx.dataLaw (ctx.marginalGen θ) +
        klDiv (ctx.dataLaw ⊗ₘ ctx.encoder φ) (ctx.dataLaw ⊗ₘ posterior) := by
  have : IsFiniteMeasure (ctx.marginalGen θ) := by
    unfold GenLatentContext.marginalGen
    infer_instance
  rw [← hdis, jointEnc]
  exact klDiv_compProd_eq_add ctx.dataLaw (ctx.marginalGen θ) (ctx.encoder φ) posterior

/-- **Standard-Borel Disintegration Corollary:** on any nonempty standard Borel latent space `Z`,
Mathlib's conditional kernel `(jointGen ctx θ).condKernel` automatically furnishes an exact
posterior Markov kernel satisfying the variational KL decomposition identity. -/
theorem genLatent_joint_kl_eq_marginal_add_condKernel_kl
    [StandardBorelSpace Z] [Nonempty Z]
    (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsFiniteMeasure ctx.dataLaw] [IsFiniteMeasure ctx.latentPrior]
    [IsMarkovKernel (ctx.decoder θ)] [IsMarkovKernel (ctx.encoder φ)] :
    klDiv (jointEnc ctx φ) (jointGen ctx θ) =
      klDiv ctx.dataLaw (ctx.marginalGen θ) +
        klDiv (ctx.dataLaw ⊗ₘ ctx.encoder φ)
          (ctx.dataLaw ⊗ₘ (jointGen ctx θ).condKernel) := by
  have hdis : ctx.marginalGen θ ⊗ₘ (jointGen ctx θ).condKernel = jointGen ctx θ := by
    have h := (jointGen ctx θ).disintegrate (jointGen ctx θ).condKernel
    have hfst : (jointGen ctx θ).fst = ctx.marginalGen θ := jointGen_map_fst ctx θ
    rwa [hfst] at h
  exact genLatent_joint_kl_eq_marginal_add_posterior_kl ctx θ φ (jointGen ctx θ).condKernel hdis

/-! ### Finite / Discrete Exact KL & ELBO Decomposition Identity -/

/-- On any finite measurable space with measurable singletons, absolute continuity between finite
measures is characterized pointwise on singletons. -/
theorem absolutelyContinuous_fintype_iff {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) :
    μ ≪ ν ↔ ∀ x : α, ν {x} = 0 → μ {x} = 0 := by
  constructor
  · intro h x hx
    exact h hx
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun s hs hνs => ?_
    have hunion : s = ⋃ x ∈ Finset.univ.filter (fun x : α => x ∈ s), ({x} : Set α) := by
      ext y
      simp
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

/-- On any finite measurable space with measurable singletons, the Radon–Nikodym derivative at an
atom `x` with `ν {x} ≠ 0` equals the mass ratio `μ {x} / ν {x}`. -/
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
`μ ≪ ν`, Mathlib's `InformationTheory.klDiv μ ν` equals
`ENNReal.ofReal (∑ x, (μ {x}).toReal * log ((μ {x}).toReal / (ν {x}).toReal))`. -/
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

/-- Real-valued probability mass of `x` under `ctx.dataLaw`. -/
def dataProb (ctx : GenLatentContext X Z Θ Φ) (x : X) : ℝ :=
  (ctx.dataLaw {x}).toReal

/-- Real-valued probability mass of `z` under `ctx.latentPrior`. -/
def priorProb (ctx : GenLatentContext X Z Θ Φ) (z : Z) : ℝ :=
  (ctx.latentPrior {z}).toReal

/-- Real-valued conditional likelihood `p_θ(x | z)`. -/
def decoderProb (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (z : Z) (x : X) : ℝ :=
  (ctx.decoder θ z {x}).toReal

/-- Real-valued amortized encoder mass `q_φ(z | x)`. -/
def encoderProb (ctx : GenLatentContext X Z Θ Φ) (φ : Φ) (x : X) (z : Z) : ℝ :=
  (ctx.encoder φ x {z}).toReal

/-- Real-valued marginal generated likelihood `p_θ(x) = (ctx.marginalGen θ {x}).toReal`. -/
def marginalGenProb (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (x : X) : ℝ :=
  (ctx.marginalGen θ {x}).toReal

/-- Exact Bayes posterior probability `p_θ(z | x) = p(z) p_θ(x | z) / p_θ(x)`. -/
def bayesPosteriorProb (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (x : X) (z : Z) : ℝ :=
  (priorProb ctx z * decoderProb ctx θ z x) / marginalGenProb ctx θ x

/-- Discrete Shannon entropy `H(p_data) = - ∑_x p_data(x) log p_data(x)`. -/
def discreteEntropy (ctx : GenLatentContext X Z Θ Φ) : ℝ :=
  -∑ x : X, dataProb ctx x * Real.log (dataProb ctx x)

/-- Variational Evidence Lower Bound (ELBO) averaged over `x ~ p_data`:
`ELBO(θ, φ) = E_{x ~ p_data} E_{z ~ q_φ(·|x)} [log (p(z) p_θ(x | z) / q_φ(z | x))]`. -/
def discreteELBO (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ) : ℝ :=
  ∑ x : X, dataProb ctx x *
    ∑ z : Z, encoderProb ctx φ x z *
      Real.log (priorProb ctx z * decoderProb ctx θ z x / encoderProb ctx φ x z)

/-- Expected reconstruction log-likelihood `E_{x ~ p_data} E_{z ~ q_φ(·|x)} [log p_θ(x | z)]`. -/
def discreteReconTerm (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ) : ℝ :=
  ∑ x : X, dataProb ctx x *
    ∑ z : Z, encoderProb ctx φ x z * Real.log (decoderProb ctx θ z x)

/-- Expected encoder-to-prior KL regularizer `E_{x ~ p_data}[KL(q_φ(·|x) ‖ p(z))]`. -/
def discretePriorKL (ctx : GenLatentContext X Z Θ Φ) (φ : Φ) : ℝ :=
  ∑ x : X, dataProb ctx x *
    ∑ z : Z, encoderProb ctx φ x z * Real.log (encoderProb ctx φ x z / priorProb ctx z)

/-- Expected amortization / posterior inference gap
`E_{x ~ p_data}[KL(q_φ(·|x) ‖ p_θ(·|x))]`. -/
def discretePosteriorKL (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ) : ℝ :=
  ∑ x : X, dataProb ctx x *
    ∑ z : Z, encoderProb ctx φ x z *
      Real.log (encoderProb ctx φ x z / bayesPosteriorProb ctx θ x z)

/-- Marginal generative KL divergence `KL(p_data ‖ p_θ) = ∑_x p_data(x) log (p_data(x) / p_θ(x))`. -/
def discreteMarginalKL (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) : ℝ :=
  ∑ x : X, dataProb ctx x * Real.log (dataProb ctx x / marginalGenProb ctx θ x)

/-- Expected marginal log-likelihood `E_{x ~ p_data}[log p_θ(x)]`. -/
def discreteExpectedLogLik (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) : ℝ :=
  ∑ x : X, dataProb ctx x * Real.log (marginalGenProb ctx θ x)

omit [Fintype X] [Fintype Z] in
/-- Finite-space singleton mass of `jointEnc ctx φ`. -/
theorem jointEnc_singleton (ctx : GenLatentContext X Z Θ Φ) (φ : Φ)
    [IsFiniteMeasure ctx.dataLaw] [IsMarkovKernel (ctx.encoder φ)] (x : X) (z : Z) :
    jointEnc ctx φ {(x, z)} = ctx.dataLaw {x} * ctx.encoder φ x {z} := by
  have hprod : ({(x, z)} : Set (X × Z)) = ({x} : Set X) ×ˢ ({z} : Set Z) := by
    ext p
    simp [Prod.ext_iff]
  unfold jointEnc
  rw [hprod, Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton z),
    lintegral_singleton, mul_comm]

omit [Fintype X] [Fintype Z] in
/-- Finite-space singleton mass of `jointGen ctx θ`. -/
theorem jointGen_singleton (ctx : GenLatentContext X Z Θ Φ) (θ : Θ)
    [IsFiniteMeasure ctx.latentPrior] [IsMarkovKernel (ctx.decoder θ)] (x : X) (z : Z) :
    jointGen ctx θ {(x, z)} = ctx.latentPrior {z} * ctx.decoder θ z {x} := by
  unfold jointGen
  rw [Measure.map_apply measurable_swap (measurableSet_singleton (x, z))]
  have hpre : Prod.swap ⁻¹' ({(x, z)} : Set (X × Z)) = ({z} : Set Z) ×ˢ ({x} : Set X) := by
    ext p
    simp [Prod.ext_iff, and_comm]
  rw [hpre, Measure.compProd_apply_prod (measurableSet_singleton z) (measurableSet_singleton x),
    lintegral_singleton, mul_comm]

omit [Fintype X] in
/-- Finite-space marginal likelihood formula `p_θ(x) = ∑_z p(z) p_θ(x | z)`. -/
theorem marginalGenProb_eq_sum (ctx : GenLatentContext X Z Θ Φ) (θ : Θ)
    [IsProbabilityMeasure ctx.latentPrior] [IsMarkovKernel (ctx.decoder θ)] (x : X) :
    marginalGenProb ctx θ x = ∑ z : Z, priorProb ctx z * decoderProb ctx θ z x := by
  unfold marginalGenProb GenLatentContext.marginalGen priorProb decoderProb
  rw [Measure.bind_apply (measurableSet_singleton x) (ctx.decoder θ).aemeasurable,
    lintegral_fintype]
  have hne : ∀ z : Z, ctx.decoder θ z {x} * ctx.latentPrior {z} ≠ ⊤ := fun z =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [ENNReal.toReal_sum (fun z _ => hne z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ENNReal.toReal_mul, mul_comm]

omit [Fintype X] [MeasurableSingletonClass X] in
/-- For every `x`, the encoder probabilities `q_φ(z | x)` sum to `1`. -/
theorem sum_encoderProb (ctx : GenLatentContext X Z Θ Φ) (φ : Φ)
    [IsMarkovKernel (ctx.encoder φ)] (x : X) :
    ∑ z : Z, encoderProb ctx φ x z = 1 := by
  unfold encoderProb
  have hsum : ∑ z : Z, ctx.encoder φ x {z} = (1 : ℝ≥0∞) := by
    have hu : (Set.univ : Set Z) = ⋃ z ∈ (Finset.univ : Finset Z), ({z} : Set Z) := by
      ext z; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Z) : Set Z) (fun z : Z => ({z} : Set Z)) := by
      intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    rw [← measure_univ (μ := ctx.encoder φ x), hu,
      measure_biUnion_finset hdisj (fun z _ => measurableSet_singleton z)]
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun z _ => measure_ne_top _ _), ENNReal.toReal_one] at hreal
  exact hreal

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Z] in
/-- **VAE Reconstruction-minus-Prior-KL Form of the ELBO:**
under positive support on `(x, z)` where `p_data(x) > 0` and `q_φ(z | x) > 0`,
`discreteELBO ctx θ φ = discreteReconTerm ctx θ φ - discretePriorKL ctx φ`. -/
theorem discreteELBO_eq_recon_sub_priorKL (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ)
    (hpos : ∀ x z, 0 < dataProb ctx x → 0 < encoderProb ctx φ x z →
      0 < priorProb ctx z ∧ 0 < decoderProb ctx θ z x) :
    discreteELBO ctx θ φ = discreteReconTerm ctx θ φ - discretePriorKL ctx φ := by
  unfold discreteELBO discreteReconTerm discretePriorKL
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : dataProb ctx x = 0
  · simp [hx]
  · have hx_pos : 0 < dataProb ctx x :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hq : encoderProb ctx φ x z = 0
    · simp [hq]
    · have hq_pos : 0 < encoderProb ctx φ x z :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
      obtain ⟨hpz, hpxz⟩ := hpos x z hx_pos hq_pos
      rw [← mul_sub]
      congr 1
      have hne_z : priorProb ctx z ≠ 0 := ne_of_gt hpz
      have hne_d : decoderProb ctx θ z x ≠ 0 := ne_of_gt hpxz
      have hne_q : encoderProb ctx φ x z ≠ 0 := ne_of_gt hq_pos
      rw [Real.log_div (mul_ne_zero hne_z hne_d) hne_q, Real.log_mul hne_z hne_d,
        Real.log_div hne_q hne_z]
      ring

/-- **Theorem 1B (Finite / Discrete Exact ELBO Decomposition Identity):**
for any finite `GenLatentContext` with positive generative support over the variational support:
1. Exact log-likelihood decomposition:
   `E_{x ~ p_data}[log p_θ(x)] = ELBO(θ, φ) + E_{x ~ p_data}[KL(q_φ(·|x) ‖ p_θ(·|x))]`;
2. Exact KL–ELBO–Entropy identity separating the **marginal generative gap** from the
   **amortization / inference gap**:
   `KL(p_data ‖ p_θ) + E_{x ~ p_data}[KL(q_φ(·|x) ‖ p_θ(·|x))] = -H(p_data) - ELBO(θ, φ)`;
3. Exact agreement with Mathlib's `InformationTheory.klDiv`:
   `(klDiv ctx.dataLaw (ctx.marginalGen θ)).toReal = discreteMarginalKL ctx θ` and
   `(klDiv (jointEnc ctx φ) (jointGen ctx θ)).toReal = -discreteEntropy ctx - discreteELBO ctx θ φ`. -/
theorem elbo_exact_decomposition (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsProbabilityMeasure ctx.dataLaw] [IsProbabilityMeasure ctx.latentPrior]
    [IsMarkovKernel (ctx.decoder θ)] [IsMarkovKernel (ctx.encoder φ)]
    (hpos : ∀ x z, 0 < dataProb ctx x → 0 < encoderProb ctx φ x z →
      0 < priorProb ctx z ∧ 0 < decoderProb ctx θ z x) :
    discreteExpectedLogLik ctx θ =
      discreteELBO ctx θ φ + discretePosteriorKL ctx θ φ ∧
    discreteMarginalKL ctx θ + discretePosteriorKL ctx θ φ =
      -discreteEntropy ctx - discreteELBO ctx θ φ ∧
    (klDiv ctx.dataLaw (ctx.marginalGen θ)).toReal = discreteMarginalKL ctx θ ∧
    (klDiv (jointEnc ctx φ) (jointGen ctx θ)).toReal =
      -discreteEntropy ctx - discreteELBO ctx θ φ := by
  have hmarg_pos : ∀ x, 0 < dataProb ctx x → 0 < marginalGenProb ctx θ x := by
    intro x hx
    have hsum1 : ∑ z : Z, encoderProb ctx φ x z = 1 := sum_encoderProb ctx φ x
    have hex : ∃ z : Z, 0 < encoderProb ctx φ x z := by
      by_contra hall
      push Not at hall
      have h0 : ∑ z : Z, encoderProb ctx φ x z = 0 :=
        Finset.sum_eq_zero fun z _ => le_antisymm (hall z) ENNReal.toReal_nonneg
      linarith
    obtain ⟨z₀, hz₀⟩ := hex
    obtain ⟨hpz, hpxz⟩ := hpos x z₀ hx hz₀
    rw [marginalGenProb_eq_sum ctx θ x]
    have hterm : 0 < priorProb ctx z₀ * decoderProb ctx θ z₀ x := mul_pos hpz hpxz
    have hle : priorProb ctx z₀ * decoderProb ctx θ z₀ x ≤
        ∑ z : Z, priorProb ctx z * decoderProb ctx θ z x :=
      Finset.single_le_sum (f := fun z => priorProb ctx z * decoderProb ctx θ z x)
        (fun z _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ z₀)
    linarith
  have hloglik : discreteExpectedLogLik ctx θ =
      discreteELBO ctx θ φ + discretePosteriorKL ctx θ φ := by
    unfold discreteExpectedLogLik discreteELBO discretePosteriorKL
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : dataProb ctx x = 0
    · simp [hx]
    · have hx_pos : 0 < dataProb ctx x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      have hm_pos : 0 < marginalGenProb ctx θ x := hmarg_pos x hx_pos
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      have hinner : ∑ z : Z,
          (encoderProb ctx φ x z *
              Real.log (priorProb ctx z * decoderProb ctx θ z x / encoderProb ctx φ x z) +
            encoderProb ctx φ x z *
              Real.log (encoderProb ctx φ x z / bayesPosteriorProb ctx θ x z)) =
          ∑ z : Z, encoderProb ctx φ x z * Real.log (marginalGenProb ctx θ x) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hq : encoderProb ctx φ x z = 0
        · simp [hq]
        · have hq_pos : 0 < encoderProb ctx φ x z :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
          obtain ⟨hpz, hpxz⟩ := hpos x z hx_pos hq_pos
          have hne_joint : priorProb ctx z * decoderProb ctx θ z x ≠ 0 :=
            mul_ne_zero (ne_of_gt hpz) (ne_of_gt hpxz)
          have hne_m : marginalGenProb ctx θ x ≠ 0 := ne_of_gt hm_pos
          have hne_q : encoderProb ctx φ x z ≠ 0 := ne_of_gt hq_pos
          have hne_post : bayesPosteriorProb ctx θ x z ≠ 0 := by
            unfold bayesPosteriorProb
            exact div_ne_zero hne_joint hne_m
          rw [← mul_add]
          congr 1
          rw [Real.log_div hne_joint hne_q, Real.log_div hne_q hne_post]
          unfold bayesPosteriorProb
          rw [Real.log_div hne_joint hne_m]
          ring
      rw [hinner, ← Finset.sum_mul, sum_encoderProb ctx φ x, one_mul]
  have hmarg_kl_eq : discreteMarginalKL ctx θ = -discreteEntropy ctx - discreteExpectedLogLik ctx θ := by
    unfold discreteMarginalKL discreteEntropy discreteExpectedLogLik
    rw [neg_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : dataProb ctx x = 0
    · simp [hx]
    · have hx_pos : 0 < dataProb ctx x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      have hm_pos : 0 < marginalGenProb ctx θ x := hmarg_pos x hx_pos
      rw [← mul_sub, Real.log_div (ne_of_gt hx_pos) (ne_of_gt hm_pos)]
  have hdecomp : discreteMarginalKL ctx θ + discretePosteriorKL ctx θ φ =
      -discreteEntropy ctx - discreteELBO ctx θ φ := by
    linarith
  have hsupp_marg : ∀ x : X, ctx.dataLaw {x} ≠ 0 → ctx.marginalGen θ {x} ≠ 0 := by
    intro x hx
    have hx_pos : 0 < dataProb ctx x :=
      ENNReal.toReal_pos hx (measure_ne_top ctx.dataLaw {x})
    have hm_pos : 0 < marginalGenProb ctx θ x := hmarg_pos x hx_pos
    intro hm0
    have hm0' : marginalGenProb ctx θ x = 0 := by simp [marginalGenProb, hm0]
    linarith
  have hkl_marg : (klDiv ctx.dataLaw (ctx.marginalGen θ)).toReal = discreteMarginalKL ctx θ := by
    have : IsProbabilityMeasure (ctx.marginalGen θ) :=
      GenLatentContext.isProbabilityMeasure_marginalGen ctx θ
    exact (klDiv_fintype_eq ctx.dataLaw (ctx.marginalGen θ) hsupp_marg).2
  have hsupp_joint : ∀ p : X × Z, jointEnc ctx φ {p} ≠ 0 → jointGen ctx θ {p} ≠ 0 := by
    rintro ⟨x, z⟩ hp
    rw [jointEnc_singleton ctx φ x z] at hp
    have hx0 : ctx.dataLaw {x} ≠ 0 := left_ne_zero_of_mul hp
    have hq0 : ctx.encoder φ x {z} ≠ 0 := right_ne_zero_of_mul hp
    have hx_pos : 0 < dataProb ctx x := ENNReal.toReal_pos hx0 (measure_ne_top _ _)
    have hq_pos : 0 < encoderProb ctx φ x z := ENNReal.toReal_pos hq0 (measure_ne_top _ _)
    obtain ⟨hpz, hpxz⟩ := hpos x z hx_pos hq_pos
    rw [jointGen_singleton ctx θ x z]
    refine mul_ne_zero ?_ ?_
    · intro h0
      have : priorProb ctx z = 0 := by simp [priorProb, h0]
      linarith
    · intro h0
      have : decoderProb ctx θ z x = 0 := by simp [decoderProb, h0]
      linarith
  have hkl_joint : (klDiv (jointEnc ctx φ) (jointGen ctx θ)).toReal =
      -discreteEntropy ctx - discreteELBO ctx θ φ := by
    have h := (klDiv_fintype_eq (jointEnc ctx φ) (jointGen ctx θ) hsupp_joint).2
    rw [h, Fintype.sum_prod_type]
    unfold discreteEntropy discreteELBO
    rw [neg_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : dataProb ctx x = 0
    · have hx0 : ctx.dataLaw {x} = 0 := by
        by_contra hne
        have hpos_x : 0 < dataProb ctx x := ENNReal.toReal_pos hne (measure_ne_top _ _)
        linarith
      have hterm0 : ∀ z : Z,
          (jointEnc ctx φ {(x, z)}).toReal *
            Real.log ((jointEnc ctx φ {(x, z)}).toReal / (jointGen ctx θ {(x, z)}).toReal) = 0 := by
        intro z
        rw [jointEnc_singleton ctx φ x z, hx0, zero_mul, ENNReal.toReal_zero, zero_mul]
      rw [Finset.sum_eq_zero (fun z _ => hterm0 z)]
      simp [hx]
    · have hx_pos : 0 < dataProb ctx x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      have hleft :
          ∑ z : Z, (jointEnc ctx φ {(x, z)}).toReal *
              Real.log ((jointEnc ctx φ {(x, z)}).toReal / (jointGen ctx θ {(x, z)}).toReal) =
          dataProb ctx x * Real.log (dataProb ctx x) -
            dataProb ctx x * ∑ z : Z, encoderProb ctx φ x z *
              Real.log (priorProb ctx z * decoderProb ctx θ z x / encoderProb ctx φ x z) := by
        have hpt : ∀ z : Z,
            (jointEnc ctx φ {(x, z)}).toReal *
              Real.log ((jointEnc ctx φ {(x, z)}).toReal / (jointGen ctx θ {(x, z)}).toReal) =
            dataProb ctx x * (encoderProb ctx φ x z * Real.log (dataProb ctx x) -
              encoderProb ctx φ x z *
                Real.log (priorProb ctx z * decoderProb ctx θ z x / encoderProb ctx φ x z)) := by
          intro z
          rw [jointEnc_singleton ctx φ x z, jointGen_singleton ctx θ x z,
            ENNReal.toReal_mul, ENNReal.toReal_mul]
          change (dataProb ctx x * encoderProb ctx φ x z) *
              Real.log ((dataProb ctx x * encoderProb ctx φ x z) /
                (priorProb ctx z * decoderProb ctx θ z x)) = _
          by_cases hq : encoderProb ctx φ x z = 0
          · simp [hq]
          · have hq_pos : 0 < encoderProb ctx φ x z :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
            obtain ⟨hpz, hpxz⟩ := hpos x z hx_pos hq_pos
            have hne_x : dataProb ctx x ≠ 0 := ne_of_gt hx_pos
            have hne_q : encoderProb ctx φ x z ≠ 0 := ne_of_gt hq_pos
            have hne_g : priorProb ctx z * decoderProb ctx θ z x ≠ 0 :=
              mul_ne_zero (ne_of_gt hpz) (ne_of_gt hpxz)
            rw [Real.log_div (mul_ne_zero hne_x hne_q) hne_g, Real.log_mul hne_x hne_q,
              Real.log_div hne_g hne_q]
            ring
        simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_encoderProb ctx φ x, one_mul, mul_sub]
      exact hleft
  exact ⟨hloglik, hdecomp, hkl_marg, hkl_joint⟩

end DiscreteELBO

/-! ### End-to-End Pinsker + Bounded-Test-Function Generative Risk Transfer -/

/-- Integral difference bound for measurable `[0, B]`-valued test functions under probability
measures (scaling `abs_integral_sub_le_tvDist_toReal` from `[0, 1]` to `[0, B]`). -/
theorem abs_integral_sub_le_bound_mul_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ B * (Probability.tvDist μ ν).toReal := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hfzero : f = fun _ => (0 : ℝ) := funext fun x => le_antisymm (hfB x) (hf0 x)
    simp [hfzero]
  · let g : α → ℝ := fun x => f x / B
    have hg_meas : Measurable g := hf.div_const B
    have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (hf0 x) (le_of_lt hBpos)
    have hg1 : ∀ x, g x ≤ 1 := fun x => (div_le_one hBpos).mpr (hfB x)
    have htv := abs_integral_sub_le_tvDist_toReal μ ν hg_meas hg0 hg1
    have hμ : ∫ x, g x ∂μ = (∫ x, f x ∂μ) / B := integral_div B f
    have hν : ∫ x, g x ∂ν = (∫ x, f x ∂ν) / B := integral_div B f
    rw [hμ, hν, ← sub_div, abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos] at htv
    linarith

/-- **Measurable Generative Context Pinsker + Functional Transfer:**
for any `ctx : GenMeasContext X Θ`, an `ε`-KL bound forces `TV(p_data, p_θ) ≤ √(ε / 2)` AND
controls EVERY measurable `[0, B]`-bounded evaluation functional by `B * √(ε / 2)`. -/
theorem genMeas_tv_and_expectation_bound (ctx : GenMeasContext X Θ) (θ : Θ)
    [IsProbabilityMeasure ctx.dataLaw] [IsProbabilityMeasure (ctx.genLaw θ)]
    {ε : ℝ} (hε : 0 ≤ ε) (hkl : klDiv ctx.dataLaw (ctx.genLaw θ) ≤ ENNReal.ofReal ε) :
    (Probability.tvDist ctx.dataLaw (ctx.genLaw θ)).toReal ≤ Real.sqrt (ε / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : X → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂ctx.dataLaw - ∫ x, f x ∂(ctx.genLaw θ)| ≤ B * Real.sqrt (ε / 2) := by
  have hne : klDiv ctx.dataLaw (ctx.genLaw θ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hkl_real : (klDiv ctx.dataLaw (ctx.genLaw θ)).toReal ≤ ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal hε] at h
  have htv : (Probability.tvDist ctx.dataLaw (ctx.genLaw θ)).toReal ≤ Real.sqrt (ε / 2) :=
    (tvDist_toReal_le_sqrt_half_klDiv ctx.dataLaw (ctx.genLaw θ) hne).trans
      (Real.sqrt_le_sqrt (by linarith))
  refine ⟨htv, fun {B} hB {f} hf hf0 hfB => ?_⟩
  exact (abs_integral_sub_le_bound_mul_tvDist ctx.dataLaw (ctx.genLaw θ) hB hf hf0 hfB).trans
    (mul_le_mul_of_nonneg_left htv hB)

/-- **Theorem 1C (End-to-End Latent ELBO + Pinsker + Bounded-Test-Function Risk Transfer):**
for any `GenLatentContext`, if the joint variational KL (equivalently negative ELBO minus data
entropy) is at most `ε`, then:
1. Marginal KL divergence satisfies `klDiv p_data (marginalGen θ) ≤ ENNReal.ofReal ε`;
2. Total variation distance satisfies `(tvDist p_data (marginalGen θ)).toReal ≤ √(ε / 2)`;
3. EVERY measurable `[0, B]`-bounded downstream evaluation functional `f : X → ℝ` satisfies
   `|E_{p_data}[f] - E_{p_θ}[f]| ≤ B * √(ε / 2)`. -/
theorem genLatent_tv_and_expectation_bound (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ)
    [IsProbabilityMeasure ctx.dataLaw] [IsProbabilityMeasure ctx.latentPrior]
    [IsMarkovKernel (ctx.decoder θ)] [IsMarkovKernel (ctx.encoder φ)]
    {ε : ℝ} (hε : 0 ≤ ε)
    (helbo : klDiv (jointEnc ctx φ) (jointGen ctx θ) ≤ ENNReal.ofReal ε) :
    klDiv ctx.dataLaw (ctx.marginalGen θ) ≤ ENNReal.ofReal ε ∧
    (Probability.tvDist ctx.dataLaw (ctx.marginalGen θ)).toReal ≤ Real.sqrt (ε / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : X → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂ctx.dataLaw - ∫ x, f x ∂(ctx.marginalGen θ)| ≤ B * Real.sqrt (ε / 2) := by
  have : IsProbabilityMeasure ctx.toGenMeas.dataLaw := ‹IsProbabilityMeasure ctx.dataLaw›
  have : IsProbabilityMeasure (ctx.toGenMeas.genLaw θ) :=
    GenLatentContext.isProbabilityMeasure_marginalGen ctx θ
  have hmarg : klDiv ctx.dataLaw (ctx.marginalGen θ) ≤ ENNReal.ofReal ε :=
    (genLatent_kl_le_joint_kl ctx θ φ).trans helbo
  have hmeas := genMeas_tv_and_expectation_bound ctx.toGenMeas θ hε hmarg
  exact ⟨hmarg, hmeas.1, hmeas.2⟩

end LatentGenerativeELBO

/-! ## Section 2: Metric Generators, Wasserstein-1 Stability & Discrete-Time Reverse-Chain Diffusion -/

section MetricAndDiffusion

/-! ### Part 2A: Wasserstein-1 Pushforward Lipschitz Contraction & Generator Approximation -/

/-- **Theorem 2A (Lipschitz Pushforward Stability for `W₁`):**
pushing two probability measures through a measurable `L`-Lipschitz decoder `g : Z → X` scales
their `1`-Wasserstein distance by at most `L`: `W₁(μ.map g, ν.map g) ≤ L * W₁(μ, ν)`. -/
theorem wasserstein1_pushforward_lipschitz_le {Z X : Type*}
    [PseudoEMetricSpace Z] [MeasurableSpace Z] [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} {g : Z → X} (hg_meas : Measurable g) (hg_lip : LipschitzWith L g) :
    wasserstein1 (μ.map g) (ν.map g) ≤ (L : ℝ≥0∞) * wasserstein1 μ ν := by
  have hmap_coup : ∀ {γ : Measure (Z × Z)}, IsCoupling μ ν γ →
      IsCoupling (μ.map g) (ν.map g) (γ.map (Prod.map g g)) := by
    intro γ hγ
    have hgg : Measurable (Prod.map g g) := hg_meas.prodMap hg_meas
    constructor
    · rw [Measure.map_map measurable_fst hgg]
      have hc : (Prod.fst ∘ Prod.map g g : Z × Z → X) = g ∘ Prod.fst := rfl
      rw [hc, ← Measure.map_map hg_meas measurable_fst, hγ.1]
    · rw [Measure.map_map measurable_snd hgg]
      have hc : (Prod.snd ∘ Prod.map g g : Z × Z → X) = g ∘ Prod.snd := rfl
      rw [hc, ← Measure.map_map hg_meas measurable_snd, hγ.2]
  by_cases hL : L = 0
  · subst hL
    have hprod : IsCoupling μ ν (μ.prod ν) := isCoupling_prod μ ν
    have hgg : Measurable (Prod.map g g) := hg_meas.prodMap hg_meas
    have hzero : wasserstein1 (μ.map g) (ν.map g) ≤ 0 := by
      calc wasserstein1 (μ.map g) (ν.map g)
          ≤ ∫⁻ p, edist p.1 p.2 ∂((μ.prod ν).map (Prod.map g g)) :=
            wasserstein1_le_of_coupling (hmap_coup hprod)
        _ ≤ ∫⁻ q, edist (g q.1) (g q.2) ∂(μ.prod ν) :=
            lintegral_map_le (fun p : X × X => edist p.1 p.2) hgg.aemeasurable
        _ ≤ ∫⁻ q, ((0 : ℝ≥0) : ℝ≥0∞) * edist q.1 q.2 ∂(μ.prod ν) :=
            lintegral_mono fun q => hg_lip q.1 q.2
        _ = 0 := by simp
    exact hzero.trans zero_le
  · have hL0 : (L : ℝ≥0∞) ≠ 0 := by simpa using hL
    conv_rhs => rw [wasserstein1, ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top]
    refine le_iInf fun γ => ?_
    rw [ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top]
    refine le_iInf fun hγ => ?_
    have hgg : Measurable (Prod.map g g) := hg_meas.prodMap hg_meas
    calc wasserstein1 (μ.map g) (ν.map g)
        ≤ ∫⁻ p, edist p.1 p.2 ∂(γ.map (Prod.map g g)) :=
          wasserstein1_le_of_coupling (hmap_coup hγ)
      _ ≤ ∫⁻ q, edist (g q.1) (g q.2) ∂γ :=
          lintegral_map_le (fun p : X × X => edist p.1 p.2) hgg.aemeasurable
      _ ≤ ∫⁻ q, (L : ℝ≥0∞) * edist q.1 q.2 ∂γ :=
          lintegral_mono fun q => hg_lip q.1 q.2
      _ = (L : ℝ≥0∞) * ∫⁻ q, edist q.1 q.2 ∂γ :=
          lintegral_const_mul' (L : ℝ≥0∞) _ ENNReal.coe_ne_top

/-- **Synchronous-Coupling `L¹` Generator Approximation Bound:**
for any two measurable generators `f, g : Z → X` acting on a shared latent law `μ`,
`W₁(μ.map f, μ.map g) ≤ ∫⁻ z, edist (f z) (g z) ∂μ`. -/
theorem wasserstein1_map_le_lintegral_edist {Z X : Type*}
    [MeasurableSpace Z] [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure Z) {f g : Z → X} (hf : Measurable f) (hg : Measurable g) :
    wasserstein1 (μ.map f) (μ.map g) ≤ ∫⁻ z, edist (f z) (g z) ∂μ := by
  have hfg : Measurable (fun z : Z => (f z, g z)) := hf.prodMk hg
  have hcoup : IsCoupling (μ.map f) (μ.map g) (μ.map fun z => (f z, g z)) := by
    constructor
    · rw [Measure.map_map measurable_fst hfg]
      rfl
    · rw [Measure.map_map measurable_snd hfg]
      rfl
  calc wasserstein1 (μ.map f) (μ.map g)
      ≤ ∫⁻ p, edist p.1 p.2 ∂(μ.map fun z => (f z, g z)) :=
        wasserstein1_le_of_coupling hcoup
    _ ≤ ∫⁻ z, edist (f z) (g z) ∂μ :=
        lintegral_map_le (fun p : X × X => edist p.1 p.2) hfg.aemeasurable

/-- **Pointwise `δ`-Accurate Generator `W₁` Bound:**
if `edist (f z) (g z) ≤ δ` everywhere on latent space `Z`, then `W₁(μ.map f, μ.map g) ≤ δ`. -/
theorem wasserstein1_map_le_of_pointwise_edist {Z X : Type*}
    [MeasurableSpace Z] [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {f g : Z → X} (hf : Measurable f) (hg : Measurable g)
    {δ : ℝ≥0∞} (hδ : ∀ z : Z, edist (f z) (g z) ≤ δ) :
    wasserstein1 (μ.map f) (μ.map g) ≤ δ := by
  calc wasserstein1 (μ.map f) (μ.map g)
      ≤ ∫⁻ z, edist (f z) (g z) ∂μ := wasserstein1_map_le_lintegral_edist μ hf hg
    _ ≤ ∫⁻ _, δ ∂μ := lintegral_mono hδ
    _ = δ := by rw [lintegral_const, measure_univ, mul_one]

/-- **Combined Prior-Shift & Decoder-Approximation `W₁` Bound:**
if `g₁` is `L`-Lipschitz and `g₂` approximates `g₁` within `δ` pointwise, then for any latent
probability laws `μ, ν` on `Z`,
`W₁(μ.map g₁, ν.map g₂) ≤ L * W₁(μ, ν) + δ` (without requiring `StandardBorelSpace` gluing). -/
theorem wasserstein1_decoder_error_and_prior_shift {Z X : Type*}
    [PseudoEMetricSpace Z] [MeasurableSpace Z] [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} {g₁ g₂ : Z → X} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hlip : LipschitzWith L g₁) {δ : ℝ≥0∞} (hδ : ∀ z : Z, edist (g₁ z) (g₂ z) ≤ δ) :
    wasserstein1 (μ.map g₁) (ν.map g₂) ≤ (L : ℝ≥0∞) * wasserstein1 μ ν + δ := by
  have hmap_coup : ∀ {γ : Measure (Z × Z)}, IsCoupling μ ν γ →
      IsCoupling (μ.map g₁) (ν.map g₂) (γ.map (Prod.map g₁ g₂)) := by
    intro γ hγ
    have h12 : Measurable (Prod.map g₁ g₂) := hg₁.prodMap hg₂
    constructor
    · rw [Measure.map_map measurable_fst h12]
      have hc : (Prod.fst ∘ Prod.map g₁ g₂ : Z × Z → X) = g₁ ∘ Prod.fst := rfl
      rw [hc, ← Measure.map_map hg₁ measurable_fst, hγ.1]
    · rw [Measure.map_map measurable_snd h12]
      have hc : (Prod.snd ∘ Prod.map g₁ g₂ : Z × Z → X) = g₂ ∘ Prod.snd := rfl
      rw [hc, ← Measure.map_map hg₂ measurable_snd, hγ.2]
  have hpt : ∀ q : Z × Z, edist (g₁ q.1) (g₂ q.2) ≤ (L : ℝ≥0∞) * edist q.1 q.2 + δ := fun q =>
    (edist_triangle (g₁ q.1) (g₁ q.2) (g₂ q.2)).trans (add_le_add (hlip q.1 q.2) (hδ q.2))
  have hstep : ∀ (γ : Measure (Z × Z)), IsCoupling μ ν γ →
      wasserstein1 (μ.map g₁) (ν.map g₂) ≤ (L : ℝ≥0∞) * (∫⁻ q, edist q.1 q.2 ∂γ) + δ := by
    intro γ hγ
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have h12 : Measurable (Prod.map g₁ g₂) := hg₁.prodMap hg₂
    calc wasserstein1 (μ.map g₁) (ν.map g₂)
        ≤ ∫⁻ p, edist p.1 p.2 ∂(γ.map (Prod.map g₁ g₂)) :=
          wasserstein1_le_of_coupling (hmap_coup hγ)
      _ ≤ ∫⁻ q, edist (g₁ q.1) (g₂ q.2) ∂γ :=
          lintegral_map_le (fun p : X × X => edist p.1 p.2) h12.aemeasurable
      _ ≤ ∫⁻ q, ((L : ℝ≥0∞) * edist q.1 q.2 + δ) ∂γ :=
          lintegral_mono hpt
      _ = (∫⁻ q, (L : ℝ≥0∞) * edist q.1 q.2 ∂γ) + ∫⁻ _, δ ∂γ :=
          lintegral_add_right _ measurable_const
      _ = (L : ℝ≥0∞) * (∫⁻ q, edist q.1 q.2 ∂γ) + δ := by
          rw [lintegral_const_mul' (L : ℝ≥0∞) _ ENNReal.coe_ne_top, lintegral_const,
            measure_univ, mul_one]
  by_cases hL : L = 0
  · subst hL
    have h := hstep (μ.prod ν) (isCoupling_prod μ ν)
    simp only [ENNReal.coe_zero, zero_mul, zero_add] at h ⊢
    exact h
  · have hL0 : (L : ℝ≥0∞) ≠ 0 := by simpa using hL
    conv_rhs => rw [wasserstein1, ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top, ENNReal.iInf_add]
    refine le_iInf fun γ => ?_
    rw [ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top, ENNReal.iInf_add]
    exact le_iInf fun hγ => hstep γ hγ

/-- **`GenMetricContext` Kantorovich–Rubinstein Functional Transfer:**
on a metric generative context realized by pushforward decoders `g₁, g₂`, every bounded
`M`-Lipschitz evaluation functional `f : X → ℝ` has expectation error at most
`M * (L * W₁(p_z, q_z) + δ)`. -/
theorem genMetric_lipschitz_eval_transfer {Z X Θ : Type*}
    [PseudoEMetricSpace Z] [MeasurableSpace Z]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ctx : GenMetricContext X Θ) (θ : Θ)
    (p_z q_z : Measure Z) [IsProbabilityMeasure p_z] [IsProbabilityMeasure q_z]
    {L : ℝ≥0} {g₁ g₂ : Z → X} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hlip : LipschitzWith L g₁) {δ : ℝ≥0∞} (hδ : ∀ z : Z, edist (g₁ z) (g₂ z) ≤ δ)
    (hdata : ctx.toMeas.dataLaw = p_z.map g₁) (hgen : ctx.toMeas.genLaw θ = q_z.map g₂) :
    wasserstein1 ctx.toMeas.dataLaw (ctx.toMeas.genLaw θ) ≤
      (L : ℝ≥0∞) * wasserstein1 p_z q_z + δ ∧
    ∀ {M : ℝ≥0} {B : ℝ} {f : X → ℝ}, LipschitzWith M f → (∀ x, |f x| ≤ B) →
      ENNReal.ofReal |∫ x, f x ∂ctx.toMeas.dataLaw - ∫ x, f x ∂(ctx.toMeas.genLaw θ)| ≤
        (M : ℝ≥0∞) * ((L : ℝ≥0∞) * wasserstein1 p_z q_z + δ) := by
  have : IsProbabilityMeasure ctx.toMeas.dataLaw := by
    rw [hdata]
    exact (Measure.isProbabilityMeasure_map_iff hg₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ctx.toMeas.genLaw θ) := by
    rw [hgen]
    exact (Measure.isProbabilityMeasure_map_iff hg₂.aemeasurable).mpr inferInstance
  have hw : wasserstein1 ctx.toMeas.dataLaw (ctx.toMeas.genLaw θ) ≤
      (L : ℝ≥0∞) * wasserstein1 p_z q_z + δ := by
    rw [hdata, hgen]
    exact wasserstein1_decoder_error_and_prior_shift p_z q_z hg₁ hg₂ hlip hδ
  refine ⟨hw, fun {M} {B} {f} hf_lip hf_bdd => ?_⟩
  calc ENNReal.ofReal |∫ x, f x ∂ctx.toMeas.dataLaw - ∫ x, f x ∂(ctx.toMeas.genLaw θ)|
      ≤ (M : ℝ≥0∞) * wasserstein1 ctx.toMeas.dataLaw (ctx.toMeas.genLaw θ) :=
        abs_integral_sub_le_lipschitz_mul_wasserstein1_of_bounded
          ctx.toMeas.dataLaw (ctx.toMeas.genLaw θ) hf_lip hf_bdd
    _ ≤ (M : ℝ≥0∞) * ((L : ℝ≥0∞) * wasserstein1 p_z q_z + δ) := by gcongr

/-! ### Part 2B: Discrete-Time Reverse-Step KL Telescoping & Score-Matching Diffusion Bounds -/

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
  | 0 => by
      change IsProbabilityMeasure μ₀
      infer_instance
  | t + 1 => by
      have := instIsProbabilityMeasureMarkovChainMarginal μ₀ κ t
      change IsProbabilityMeasure (κ t ∘ₘ markovChainMarginal μ₀ κ t)
      infer_instance

/-- **One-Step KL Contraction–Chain-Rule Inequality:**
applying two possibly distinct Markov kernels `κ, η` to finite measures `μ, ν` satisfies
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

/-- **Theorem 2B (Discrete-Time Reverse-Step KL Telescoping Bound):**
for any `T`-step reverse diffusion / Markov chain `(p₀, pStep)` and learned approximation
`(q₀, qStep)`, the KL divergence between the final `T`-step generated distributions is bounded by
the prior KL plus the sum of per-step conditional transition KL errors evaluated along the true
marginal trajectory `μ_t`:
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
  | zero =>
      simp [markovChainMarginal]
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

/-- **Theorem 2B' (Discrete-Time Reverse-Step TV Error Bound via Chain Rule + Pinsker):**
combining `reverseChain_klDiv_le_sum` with `Pinsker.lean`, prior KL error `≤ ε_prior` and
per-step conditional KL errors `≤ ε_step t` yield final generated distribution TV error
`≤ √((ε_prior + ∑_{t < T} ε_step t) / 2)`. -/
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
    (Probability.tvDist (markovChainMarginal p₀ pStep T) (markovChainMarginal q₀ qStep T)).toReal ≤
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
  have htv : (Probability.tvDist (markovChainMarginal p₀ pStep T)
      (markovChainMarginal q₀ qStep T)).toReal ≤
      Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2) :=
    (tvDist_toReal_le_sqrt_half_klDiv _ _ hne).trans (Real.sqrt_le_sqrt (by linarith))
  exact ⟨hkl, htv⟩

/-- **Theorem 2C (`GenDiffContext` Score-Matching Error to Generative TV & Evaluation Bound):**
in a diffusion context `ctx : GenDiffContext E Θ` whose data and generated laws are realized by
`T`-step reverse chains `(p₀, pStep)` and `(q₀, qStep)` whose per-step conditional KLs are
controlled by `ctx.timeWeight (τ t) * E_{μ_t}[‖scoreNet θ (τ t) x - trueScore (τ t) x‖²] ≤ ε_step t`,
the final generated distribution satisfies:
1. `TV(p_data, p_θ) ≤ √((ε_prior + ∑_{t < T} ε_step t) / 2)`;
2. Every measurable `[0, B]`-bounded evaluation functional has expectation error at most
   `B * √((ε_prior + ∑_{t < T} ε_step t) / 2)`. -/
theorem genDiff_scoreError_tv_and_expectation_bound {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ctx : GenDiffContext E Θ) (θ : Θ)
    (p₀ q₀ : Measure E) [IsProbabilityMeasure p₀] [IsProbabilityMeasure q₀]
    (pStep qStep : ℕ → Kernel E E)
    [∀ t, IsMarkovKernel (pStep t)] [∀ t, IsMarkovKernel (qStep t)]
    (T : ℕ) (τ : ℕ → ℝ)
    (hdata : ctx.toMetric.toMeas.dataLaw = markovChainMarginal p₀ pStep T)
    (hgen : ctx.toMetric.toMeas.genLaw θ = markovChainMarginal q₀ qStep T)
    {ε_prior : ℝ} (hεp : 0 ≤ ε_prior) (hprior : klDiv p₀ q₀ ≤ ENNReal.ofReal ε_prior)
    {ε_step : ℕ → ℝ} (hεs : ∀ t < T, 0 ≤ ε_step t)
    (hlocal : ∀ t < T,
      klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
        (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) ≤
      ctx.timeWeight (τ t) *
        ∫⁻ x, ENNReal.ofReal (‖ctx.scoreNet θ (τ t) x - ctx.trueScore (τ t) x‖ ^ 2)
          ∂(markovChainMarginal p₀ pStep t))
    (hscore : ∀ t < T,
      ctx.timeWeight (τ t) *
        ∫⁻ x, ENNReal.ofReal (‖ctx.scoreNet θ (τ t) x - ctx.trueScore (τ t) x‖ ^ 2)
          ∂(markovChainMarginal p₀ pStep t) ≤ ENNReal.ofReal (ε_step t)) :
    (Probability.tvDist ctx.toMetric.toMeas.dataLaw (ctx.toMetric.toMeas.genLaw θ)).toReal ≤
      Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2) ∧
    ∀ {B : ℝ}, 0 ≤ B → ∀ {f : E → ℝ}, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      |∫ x, f x ∂ctx.toMetric.toMeas.dataLaw - ∫ x, f x ∂(ctx.toMetric.toMeas.genLaw θ)| ≤
        B * Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2) := by
  have hstep : ∀ t < T,
      klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
        (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) ≤ ENNReal.ofReal (ε_step t) :=
    fun t ht => (hlocal t ht).trans (hscore t ht)
  have hrc := reverseChain_tvDist_le_sqrt_sum p₀ q₀ pStep qStep T hεp hprior hεs hstep
  have hsum_nn : 0 ≤ ε_prior + ∑ t ∈ Finset.range T, ε_step t :=
    add_nonneg hεp (Finset.sum_nonneg fun t ht => hεs t (Finset.mem_range.mp ht))
  have : IsProbabilityMeasure ctx.toMetric.toMeas.dataLaw := by rw [hdata]; infer_instance
  have : IsProbabilityMeasure (ctx.toMetric.toMeas.genLaw θ) := by rw [hgen]; infer_instance
  have hkl : klDiv ctx.toMetric.toMeas.dataLaw (ctx.toMetric.toMeas.genLaw θ) ≤
      ENNReal.ofReal (ε_prior + ∑ t ∈ Finset.range T, ε_step t) := by
    rw [hdata, hgen]
    exact hrc.1
  exact genMeas_tv_and_expectation_bound ctx.toMetric.toMeas θ hsum_nn hkl

/-- **Bounded-Diameter Diffusion `W₁` Corollary:**
combining `wasserstein1_le_diam_mul_tvDist` with `reverseChain_tvDist_le_sqrt_sum` bounds
`W₁(p_data, p_θ) ≤ D * √((ε_prior + ∑_{t < T} ε_step t) / 2)` on any bounded-diameter metric
generative context. -/
theorem genMetric_kl_to_wasserstein1_bound {X Θ : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ctx : GenMetricContext X Θ) (θ : Θ)
    [IsProbabilityMeasure ctx.toMeas.dataLaw] [IsProbabilityMeasure (ctx.toMeas.genLaw θ)]
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hkl : klDiv ctx.toMeas.dataLaw (ctx.toMeas.genLaw θ) ≤ ENNReal.ofReal ε) :
    wasserstein1 ctx.toMeas.dataLaw (ctx.toMeas.genLaw θ) ≤
      D * ENNReal.ofReal (Real.sqrt (ε / 2)) := by
  have htv := (genMeas_tv_and_expectation_bound ctx.toMeas θ hε hkl).1
  have htv_enn : Probability.tvDist ctx.toMeas.dataLaw (ctx.toMeas.genLaw θ) ≤
      ENNReal.ofReal (Real.sqrt (ε / 2)) := by
    rw [← ENNReal.ofReal_toReal (tvDist_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal htv
  exact (wasserstein1_le_diam_mul_tvDist _ _ hD).trans (mul_le_mul_of_nonneg_left htv_enn zero_le)

end MetricAndDiffusion

/-! ## Section 3: Multi-Distribution / Group-DRO Generalization & Transfer -/

section MultiDistGroupDRO

variable {G X Y O Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- Probability-simplex predicate on group weights `w : G → ℝ≥0∞`: `∑_g w_g = 1`. -/
def IsSimplexWeight [Fintype G] (w : G → ℝ≥0∞) : Prop :=
  ∑ g : G, w g = 1

/-- Real-valued probability-simplex predicate on group weights `w : G → ℝ`. -/
def IsRealSimplexWeight [Fintype G] (w : G → ℝ) : Prop :=
  (∀ g : G, 0 ≤ w g) ∧ ∑ g : G, w g = 1

/-- Weighted mixture `ℝ≥0∞`-risk `∑_g w_g R_g(θ)` across groups. -/
def mixtureEnnRisk [Fintype G] (ctx : MultiDistContext G X Y O Θ n)
    (w : G → ℝ≥0∞) (θ : Θ) : ℝ≥0∞ :=
  ∑ g : G, w g * ctx.groupEnnRisk g θ

/-- Uniform average `ℝ≥0∞`-risk `(1 / |G|) * ∑_g R_g(θ)` across all groups. -/
def uniformAvgEnnRisk [Fintype G] (ctx : MultiDistContext G X Y O Θ n) (θ : Θ) : ℝ≥0∞ :=
  ((Fintype.card G : ℝ≥0∞)⁻¹) * ∑ g : G, ctx.groupEnnRisk g θ

/-- Pointwise loss of parameter `θ` on example `z = (x, y)` in a `MultiDistContext`. -/
def groupPointLoss (ctx : MultiDistContext G X Y O Θ n) (θ : Θ) (z : X × Y) : ℝ :=
  ctx.loss (ctx.model θ z.1) z.2

/-- Real-valued population risk of parameter `θ` on group `g` (via StatLean `risk`). -/
def groupRisk (ctx : MultiDistContext G X Y O Θ n) (g : G) (θ : Θ) : ℝ :=
  StatLean.StatisticalLearning.risk (ctx.groupLaw g) (groupPointLoss ctx) θ

/-- Real-valued empirical risk of parameter `θ` on group dataset `d` (via StatLean `empRisk`). -/
def groupEmpRisk (ctx : MultiDistContext G X Y O Θ n) (d : Fin n → X × Y) (θ : Θ) : ℝ :=
  StatLean.StatisticalLearning.empRisk (groupPointLoss ctx) d θ

/-- Real-valued worst-group population risk `max_{g ∈ G} R_g(θ)`. -/
def worstGroupRisk [Fintype G] [Nonempty G] (ctx : MultiDistContext G X Y O Θ n) (θ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun g : G => groupRisk ctx g θ)

/-- Real-valued worst-group empirical risk `max_{g ∈ G} R̂_g(θ)` over multi-group samples `D`. -/
def worstGroupEmpRisk [Fintype G] [Nonempty G] (ctx : MultiDistContext G X Y O Θ n)
    (D : G → Fin n → X × Y) (θ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun g : G => groupEmpRisk ctx (D g) θ)

/-- Real-valued uniform average risk across groups `(1 / |G|) * ∑_g R_g(θ)`. -/
def uniformAvgRisk [Fintype G] (ctx : MultiDistContext G X Y O Θ n) (θ : Θ) : ℝ :=
  ((Fintype.card G : ℝ)⁻¹) * ∑ g : G, groupRisk ctx g θ

/-- Product multi-group dataset law `∏_{g ∈ G} ctx.samplings g` on `G → Fin n → X × Y`. -/
def multiGroupSampleLaw [Fintype G] (ctx : MultiDistContext G X Y O Θ n)
    [∀ g, SigmaFinite (ctx.samplings g)] : Measure (G → Fin n → X × Y) :=
  Measure.pi ctx.samplings

/-- **Theorem 3A (Exact Minimax / Simplex Mixture Duality for Group-DRO, `ℝ≥0∞` Form):**
for any finite nonempty group set `G` and any parameter `θ`, the supremum of mixture risks over
the probability simplex `Δ(G)` equals the worst-group DRO risk exactly:
`⨆ (w ∈ Δ(G)), ∑_g w_g R_g(θ) = worstGroupEnnRisk θ`. -/
theorem multiDist_mixture_duality [Fintype G] [Nonempty G]
    (ctx : MultiDistContext G X Y O Θ n) (θ : Θ) :
    (⨆ (w : G → ℝ≥0∞) (_ : IsSimplexWeight w), mixtureEnnRisk ctx w θ) =
      ctx.worstGroupEnnRisk θ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun w hw => ?_
    unfold mixtureEnnRisk
    calc ∑ g : G, w g * ctx.groupEnnRisk g θ
        ≤ ∑ g : G, w g * ctx.worstGroupEnnRisk θ :=
          Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (ctx.groupEnnRisk_le_worstGroupEnnRisk g θ) zero_le
      _ = (∑ g : G, w g) * ctx.worstGroupEnnRisk θ := (Finset.sum_mul _ _ _).symm
      _ = ctx.worstGroupEnnRisk θ := by rw [hw, one_mul]
  · unfold MultiDistContext.worstGroupEnnRisk
    refine iSup_le fun g₀ => ?_
    let w₀ : G → ℝ≥0∞ := fun g => if g = g₀ then 1 else 0
    have hw₀ : IsSimplexWeight w₀ := by
      unfold IsSimplexWeight
      simp [w₀]
    have hval : mixtureEnnRisk ctx w₀ θ = ctx.groupEnnRisk g₀ θ := by
      unfold mixtureEnnRisk
      simp [w₀]
    rw [← hval]
    exact le_iSup₂ (f := fun (w : G → ℝ≥0∞) (_ : IsSimplexWeight w) => mixtureEnnRisk ctx w θ)
      w₀ hw₀

/-- **Real-Valued Simplex Mixture Duality for Group-DRO:**
every simplex mixture `∑_g w_g R_g(θ)` is bounded above by `worstGroupRisk ctx θ`, and equality is
attained at a Dirac simplex vertex `w₀ ∈ Δ(G)`. -/
theorem multiDist_mixture_duality_real [Fintype G] [Nonempty G]
    (ctx : MultiDistContext G X Y O Θ n) (θ : Θ) :
    (∀ w : G → ℝ, IsRealSimplexWeight w →
      ∑ g : G, w g * groupRisk ctx g θ ≤ worstGroupRisk ctx θ) ∧
    (∃ w : G → ℝ, IsRealSimplexWeight w ∧
      ∑ g : G, w g * groupRisk ctx g θ = worstGroupRisk ctx θ) := by
  constructor
  · intro w hw
    calc ∑ g : G, w g * groupRisk ctx g θ
        ≤ ∑ g : G, w g * worstGroupRisk ctx θ :=
          Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (f := fun g' : G => groupRisk ctx g' θ) (Finset.mem_univ g))
              (hw.1 g)
      _ = (∑ g : G, w g) * worstGroupRisk ctx θ := (Finset.sum_mul _ _ _).symm
      _ = worstGroupRisk ctx θ := by rw [hw.2, one_mul]
  · obtain ⟨g₀, -, hg₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun g : G => groupRisk ctx g θ)
    let w₀ : G → ℝ := fun g => if g = g₀ then 1 else 0
    refine ⟨w₀, ⟨fun g => by simp only [w₀]; split_ifs <;> norm_num, by simp [w₀]⟩, ?_⟩
    simp [w₀, worstGroupRisk, hg₀]

/-- **Theorem 3A' (Uniform Average vs. Worst-Group Factor-`K` Envelope):**
for any `K = |G|`-group `MultiDistContext`,
`uniformAvgEnnRisk θ ≤ worstGroupEnnRisk θ ≤ K * uniformAvgEnnRisk θ`. -/
theorem multiDist_worstGroup_le_card_mul_avg [Fintype G] [Nonempty G]
    (ctx : MultiDistContext G X Y O Θ n) (θ : Θ) :
    uniformAvgEnnRisk ctx θ ≤ ctx.worstGroupEnnRisk θ ∧
    ctx.worstGroupEnnRisk θ ≤ (Fintype.card G : ℝ≥0∞) * uniformAvgEnnRisk ctx θ := by
  have hKpos : 0 < Fintype.card G := Fintype.card_pos
  have hKne0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hKpos
  have hKtop : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  constructor
  · unfold uniformAvgEnnRisk
    calc ((Fintype.card G : ℝ≥0∞)⁻¹) * ∑ g : G, ctx.groupEnnRisk g θ
        ≤ ((Fintype.card G : ℝ≥0∞)⁻¹) * ∑ _g : G, ctx.worstGroupEnnRisk θ := by
          gcongr with g _
          exact ctx.groupEnnRisk_le_worstGroupEnnRisk g θ
      _ = ((Fintype.card G : ℝ≥0∞)⁻¹) * ((Fintype.card G : ℝ≥0∞) * ctx.worstGroupEnnRisk θ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (((Fintype.card G : ℝ≥0∞)⁻¹) * (Fintype.card G : ℝ≥0∞)) * ctx.worstGroupEnnRisk θ :=
          (mul_assoc _ _ _).symm
      _ = ctx.worstGroupEnnRisk θ := by rw [ENNReal.inv_mul_cancel hKne0 hKtop, one_mul]
  · unfold MultiDistContext.worstGroupEnnRisk uniformAvgEnnRisk
    rw [← mul_assoc, ENNReal.mul_inv_cancel hKne0 hKtop, one_mul]
    exact iSup_le fun g₀ =>
      Finset.single_le_sum (f := fun g : G => ctx.groupEnnRisk g θ)
        (fun _ _ => zero_le) (Finset.mem_univ g₀)

/-- Explicit `K`-group `MultiDistContext` separating uniform-average ERM (`θ = false`) from
Group-DRO (`θ = true`): `false` achieves `0` risk on `K - 1` majority groups and `1` on group `0`,
while `true` achieves uniform risk `3 / 4` on every group. -/
def factorKSepContext (K : ℕ) [NeZero K] :
    MultiDistContext (Fin K) (Fin K) (ZMod 2) ℝ Bool 1 where
  populations g := Measure.dirac g
  tasks g := Kernel.deterministic (fun _ => if g.val = 0 then (1 : ZMod 2) else 0) measurable_const
  samplings g := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (Measure.dirac g)
      (Kernel.deterministic (fun _ => if g.val = 0 then (1 : ZMod 2) else 0) measurable_const)) 1
  model θ _ := if θ then (3 / 4 : ℝ) else 0
  loss o y := if o = 0 then (if y = 0 then 0 else 1) else o

/-- **Theorem 3A'' (Sharp Factor-`K` Worst-Group Amplification & ERM-vs-DRO Separation):**
for EVERY `K ≥ 2`, `factorKSepContext K` is a non-degenerate probability-measure multi-group
problem where:
1. The ERM hypothesis `false` attains the factor-`K` worst-group amplification bound **sharply**:
   `worstGroupEnnRisk false = K * uniformAvgEnnRisk false = 1` while `uniformAvgEnnRisk false = 1 / K`;
2. Uniform-average ERM strictly prefers `false` over `true` (`1 / K < 3 / 4`);
3. Group-DRO strictly prefers `true` over `false` (`3 / 4 < 1`). -/
theorem multiDist_erm_vs_dro_factorK_separation (K : ℕ) [NeZero K] (hK : 2 ≤ K) :
    (∀ g : Fin K, IsProbabilityMeasure ((factorKSepContext K).populations g)) ∧
    (∀ g : Fin K, IsMarkovKernel ((factorKSepContext K).tasks g)) ∧
    (factorKSepContext K).worstGroupEnnRisk false =
      (Fintype.card (Fin K) : ℝ≥0∞) * uniformAvgEnnRisk (factorKSepContext K) false ∧
    uniformAvgEnnRisk (factorKSepContext K) false < uniformAvgEnnRisk (factorKSepContext K) true ∧
    (factorKSepContext K).worstGroupEnnRisk true < (factorKSepContext K).worstGroupEnnRisk false := by
  have hprob : ∀ g : Fin K, IsProbabilityMeasure ((factorKSepContext K).populations g) := fun g => by
    unfold factorKSepContext
    infer_instance
  have hmarkov : ∀ g : Fin K, IsMarkovKernel ((factorKSepContext K).tasks g) := fun g => by
    unfold factorKSepContext
    infer_instance
  have hlaw_apply : ∀ (g : Fin K) (f : Fin K × ZMod 2 → ℝ≥0∞), Measurable f →
      ∫⁻ z, f z ∂((factorKSepContext K).groupLaw g) =
        f (g, if g.val = 0 then (1 : ZMod 2) else 0) := by
    intro g f hf
    unfold MultiDistContext.groupLaw dataLaw factorKSepContext
    dsimp only
    rw [Measure.lintegral_compProd hf]
    rw [lintegral_dirac' _ (measurable_of_countable _)]
    rw [Kernel.deterministic_apply, lintegral_dirac' _ (measurable_of_countable _)]
  have hrisk_false : ∀ g : Fin K,
      (factorKSepContext K).groupEnnRisk g false = if g.val = 0 then 1 else 0 := by
    intro g
    unfold MultiDistContext.groupEnnRisk
    have hmeas : Measurable (fun z : Fin K × ZMod 2 =>
        ENNReal.ofReal ((factorKSepContext K).loss ((factorKSepContext K).model false z.1) z.2)) :=
      measurable_of_countable _
    rw [hlaw_apply g _ hmeas]
    unfold factorKSepContext
    dsimp only
    by_cases hg0 : g.val = 0
    · simp [hg0]
    · simp [hg0]
  have hrisk_true : ∀ g : Fin K,
      (factorKSepContext K).groupEnnRisk g true = ENNReal.ofReal (3 / 4 : ℝ) := by
    intro g
    unfold MultiDistContext.groupEnnRisk
    have hmeas : Measurable (fun z : Fin K × ZMod 2 =>
        ENNReal.ofReal ((factorKSepContext K).loss ((factorKSepContext K).model true z.1) z.2)) :=
      measurable_of_countable _
    rw [hlaw_apply g _ hmeas]
    unfold factorKSepContext
    dsimp only
    have hne : (3 / 4 : ℝ) ≠ 0 := by norm_num
    simp [hne]
  have hsum_false : ∑ g : Fin K, (factorKSepContext K).groupEnnRisk g false = 1 := by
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
  have hworst_false : (factorKSepContext K).worstGroupEnnRisk false = 1 := by
    unfold MultiDistContext.worstGroupEnnRisk
    refine le_antisymm ?_ ?_
    · refine iSup_le fun g => ?_
      rw [hrisk_false g]
      split_ifs <;> simp
    · have h0 := le_iSup (fun g : Fin K => (factorKSepContext K).groupEnnRisk g false)
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
      simpa [hrisk_false] using h0
  have hworst_true : (factorKSepContext K).worstGroupEnnRisk true = ENNReal.ofReal (3 / 4 : ℝ) := by
    unfold MultiDistContext.worstGroupEnnRisk
    refine le_antisymm ?_ ?_
    · refine iSup_le fun g => ?_
      rw [hrisk_true g]
    · have h0 := le_iSup (fun g : Fin K => (factorKSepContext K).groupEnnRisk g true)
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
      rw [hrisk_true] at h0
      exact h0
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne K
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have havg_false : uniformAvgEnnRisk (factorKSepContext K) false = (K : ℝ≥0∞)⁻¹ := by
    unfold uniformAvgEnnRisk
    rw [Fintype.card_fin, hsum_false, mul_one]
  have havg_true : uniformAvgEnnRisk (factorKSepContext K) true = ENNReal.ofReal (3 / 4 : ℝ) := by
    unfold uniformAvgEnnRisk
    simp_rw [hrisk_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hK0 hKtop, one_mul]
  have hsharp : (factorKSepContext K).worstGroupEnnRisk false =
      (Fintype.card (Fin K) : ℝ≥0∞) * uniformAvgEnnRisk (factorKSepContext K) false := by
    rw [hworst_false, havg_false, Fintype.card_fin, ENNReal.mul_inv_cancel hK0 hKtop]
  have havg_lt : uniformAvgEnnRisk (factorKSepContext K) false <
      uniformAvgEnnRisk (factorKSepContext K) true := by
    rw [havg_false, havg_true]
    have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hinv_eq : (K : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((K : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_natCast]
    rw [hinv_eq]
    refine ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr ?_
    have hle : (K : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hK_real
    linarith
  have hworst_lt : (factorKSepContext K).worstGroupEnnRisk true <
      (factorKSepContext K).worstGroupEnnRisk false := by
    rw [hworst_true, hworst_false, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact ⟨hprob, hmarkov, hsharp, havg_lt, hworst_lt⟩

/-! ### Part 3B: Finite-Sample Multi-Group Uniform Deviation & Group-DRO PAC Bound -/

/-- `1`-Lipschitz stability of `Finset.sup'` on finite real families:
`|sup_g a_g - sup_g b_g| ≤ sup_g |a_g - b_g|`. -/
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
      congr 1
      funext i
      exact abs_sub_comm (b i) (a i)
    rw [hsym] at h
    linarith
  · exact h1 a b

/-- **Simultaneous Multi-Group Finite-Class Uniform Deviation Bound:**
under independent IID per-group sampling of size `n ≥ 1` for each of `K = |G|` groups and `[0, 1]`-
valued measurable losses over a finite class `𝓗`, the probability that ANY group `g` and ANY
hypothesis `θ ∈ 𝓗` suffer deviation `|R̂_g(θ) - R_g(θ)| > ε` is at most
`2 * |G| * |𝓗| * exp (-2 * n * ε²)`. -/
theorem multiDist_uniformDeviation_le [Fintype G]
    (ctx : MultiDistContext G X Y O Θ n)
    [∀ g, IsProbabilityMeasure (ctx.populations g)]
    [∀ g, IsMarkovKernel (ctx.tasks g)]
    [∀ g, IsProbabilityMeasure (ctx.samplings g)]
    (hiid : ∀ g : G, Sampling.IID (ctx.groupLaw g) (ctx.samplings g))
    (𝓗 : Finset Θ) {ε : ℝ}
    (hrange : ∀ θ ∈ 𝓗, ∀ z : X × Y, groupPointLoss ctx θ z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ θ ∈ 𝓗, Measurable (groupPointLoss ctx θ))
    (hn : 1 ≤ n) (hε : 0 < ε) :
    multiGroupSampleLaw ctx
      {D | ∃ g : G, ∃ θ ∈ 𝓗, ε < |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ|} ≤
      ENNReal.ofReal
        (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hprob_law : ∀ g : G, IsProbabilityMeasure (ctx.groupLaw g) := fun g => by
    unfold MultiDistContext.groupLaw dataLaw
    infer_instance
  have hset :
      {D : G → Fin n → X × Y |
        ∃ g : G, ∃ θ ∈ 𝓗, ε < |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ|} =
      ⋃ g ∈ (Finset.univ : Finset G),
        (Function.eval g) ⁻¹'
          {s : Fin n → X × Y | ∃ θ ∈ 𝓗, ε < |groupEmpRisk ctx s θ - groupRisk ctx g θ|} := by
    ext D
    simp
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hgroup : ∀ g : G,
      multiGroupSampleLaw ctx
        ((Function.eval g) ⁻¹'
          {s : Fin n → X × Y | ∃ θ ∈ 𝓗, ε < |groupEmpRisk ctx s θ - groupRisk ctx g θ|}) ≤
        ENNReal.ofReal (2 * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
    intro g
    let S_g : Set (Fin n → X × Y) :=
      {s | ∃ θ ∈ 𝓗, ε < |groupEmpRisk ctx s θ - groupRisk ctx g θ|}
    have hSg_meas : MeasurableSet S_g := by
      have heq : S_g = ⋃ θ ∈ 𝓗, {s : Fin n → X × Y |
          ε < |groupEmpRisk ctx s θ - groupRisk ctx g θ|} := by
        ext s; simp [S_g]
      rw [heq]
      refine Finset.measurableSet_biUnion 𝓗 fun θ hθ => ?_
      have hemp_meas : Measurable (fun s : Fin n → X × Y => groupEmpRisk ctx s θ) := by
        unfold groupEmpRisk StatLean.StatisticalLearning.empRisk
        refine measurable_const.mul ?_
        exact Finset.measurable_sum Finset.univ fun i _ =>
          (hmeas θ hθ).comp (measurable_pi_apply i)
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hemp_meas.sub measurable_const))
    have hmp := measurePreserving_eval ctx.samplings g
    have hpre_eq : multiGroupSampleLaw ctx ((Function.eval g) ⁻¹' S_g) = ctx.samplings g S_g := by
      unfold multiGroupSampleLaw
      exact hmp.measure_preimage hSg_meas.nullMeasurableSet
    rw [hpre_eq, hiid g]
    have := hprob_law g
    exact StatLean.StatisticalLearning.finiteClass_measure_uniformDeviation_le
      (D := ctx.groupLaw g) (ℓ := groupPointLoss ctx) 𝓗 hrange hmeas hn hε
  calc ∑ g ∈ (Finset.univ : Finset G),
          multiGroupSampleLaw ctx
            ((Function.eval g) ⁻¹'
              {s : Fin n → X × Y | ∃ θ ∈ 𝓗, ε < |groupEmpRisk ctx s θ - groupRisk ctx g θ|})
      ≤ ∑ _g ∈ (Finset.univ : Finset G),
          ENNReal.ofReal (2 * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) :=
        Finset.sum_le_sum fun g _ => hgroup g
    _ = (Fintype.card G : ℝ≥0∞) *
          ENNReal.ofReal (2 * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal
          (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring

/-- **Worst-Group Uniform Deviation Failure Probability Bound:**
immediate consequence of `multiDist_uniformDeviation_le` and `abs_sup'_sub_sup'_le`:
`P(∃ θ ∈ 𝓗, |worstGroupEmpRisk D θ - worstGroupRisk θ| > ε) ≤ 2 |G| |𝓗| exp(-2 n ε²)`. -/
theorem multiDist_worstGroup_uniformDeviation_le [Fintype G] [Nonempty G]
    (ctx : MultiDistContext G X Y O Θ n)
    [∀ g, IsProbabilityMeasure (ctx.populations g)]
    [∀ g, IsMarkovKernel (ctx.tasks g)]
    [∀ g, IsProbabilityMeasure (ctx.samplings g)]
    (hiid : ∀ g : G, Sampling.IID (ctx.groupLaw g) (ctx.samplings g))
    (𝓗 : Finset Θ) {ε : ℝ}
    (hrange : ∀ θ ∈ 𝓗, ∀ z : X × Y, groupPointLoss ctx θ z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ θ ∈ 𝓗, Measurable (groupPointLoss ctx θ))
    (hn : 1 ≤ n) (hε : 0 < ε) :
    multiGroupSampleLaw ctx
      {D | ∃ θ ∈ 𝓗, ε < |worstGroupEmpRisk ctx D θ - worstGroupRisk ctx θ|} ≤
      ENNReal.ofReal
        (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hsub :
      {D : G → Fin n → X × Y | ∃ θ ∈ 𝓗, ε < |worstGroupEmpRisk ctx D θ - worstGroupRisk ctx θ|} ⊆
      {D : G → Fin n → X × Y |
        ∃ g : G, ∃ θ ∈ 𝓗, ε < |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ|} := by
    rintro D ⟨θ, hθ, hlt⟩
    have hlip : |worstGroupEmpRisk ctx D θ - worstGroupRisk ctx θ| ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun g : G => |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ|) :=
      abs_sup'_sub_sup'_le (fun g => groupEmpRisk ctx (D g) θ) (fun g => groupRisk ctx g θ)
    have hsup_lt : ε < Finset.univ.sup' Finset.univ_nonempty
        (fun g : G => |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ|) :=
      lt_of_lt_of_le hlt hlip
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun g : G => |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ|)
    rw [hg] at hsup_lt
    exact ⟨g, θ, hθ, hsup_lt⟩
  exact (measure_mono hsub).trans
    (multiDist_uniformDeviation_le ctx hiid 𝓗 hrange hmeas hn hε)

/-- **Theorem 3B (Finite-Sample Multi-Group Uniform Control & Group-DRO PAC Bound):**
for any finite nonempty group set `G` (`K = |G|`) and nonempty finite hypothesis class `𝓗` with
measurable `[0, 1]`-valued losses, whenever the per-group sample size satisfies
`n ≥ ⌈log (2 * |G| * |𝓗| / δ) / (2 * ε²)⌉₊` (`0 < ε`, `0 < δ < 1`), with probability at least
`1 - δ` under `multiGroupSampleLaw ctx`:
1. Every group `g ∈ G` and every `θ ∈ 𝓗` simultaneously satisfy `|R̂_g(θ) - R_g(θ)| ≤ ε`;
2. Every `θ ∈ 𝓗` satisfies `|worstGroupEmpRisk D θ - worstGroupRisk θ| ≤ ε`;
3. Every empirical Group-DRO minimizer `θ_hat ∈ 𝓗` achieves worst-group excess risk at most `2 * ε`
   against every comparator `θ ∈ 𝓗`. -/
theorem multiDist_worstGroup_pac_bound [Fintype G] [Nonempty G]
    (ctx : MultiDistContext G X Y O Θ n)
    [∀ g, IsProbabilityMeasure (ctx.populations g)]
    [∀ g, IsMarkovKernel (ctx.tasks g)]
    [∀ g, IsProbabilityMeasure (ctx.samplings g)]
    (hiid : ∀ g : G, Sampling.IID (ctx.groupLaw g) (ctx.samplings g))
    (𝓗 : Finset Θ) (h𝓗 : 𝓗.Nonempty)
    (hrange : ∀ θ ∈ 𝓗, ∀ z : X × Y, groupPointLoss ctx θ z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ θ ∈ 𝓗, Measurable (groupPointLoss ctx θ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hn : ⌈Real.log (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ) / (2 * ε ^ 2)⌉₊ ≤ n) :
    ENNReal.ofReal (1 - δ) ≤
      multiGroupSampleLaw ctx
        {D | (∀ g : G, ∀ θ ∈ 𝓗, |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ| ≤ ε) ∧
             (∀ θ ∈ 𝓗, |worstGroupEmpRisk ctx D θ - worstGroupRisk ctx θ| ≤ ε) ∧
             (∀ θ_hat ∈ 𝓗, (∀ θ ∈ 𝓗, worstGroupEmpRisk ctx D θ_hat ≤ worstGroupEmpRisk ctx D θ) →
                ∀ θ ∈ 𝓗, worstGroupRisk ctx θ_hat ≤ worstGroupRisk ctx θ + 2 * ε)} := by
  have : IsProbabilityMeasure (multiGroupSampleLaw ctx) := by
    unfold multiGroupSampleLaw
    infer_instance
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
    {D | (∀ g : G, ∀ θ ∈ 𝓗, |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ| ≤ ε) ∧
         (∀ θ ∈ 𝓗, |worstGroupEmpRisk ctx D θ - worstGroupRisk ctx θ| ≤ ε) ∧
         (∀ θ_hat ∈ 𝓗, (∀ θ ∈ 𝓗, worstGroupEmpRisk ctx D θ_hat ≤ worstGroupEmpRisk ctx D θ) →
            ∀ θ ∈ 𝓗, worstGroupRisk ctx θ_hat ≤ worstGroupRisk ctx θ + 2 * ε)}
  let Bad : Set (G → Fin n → X × Y) :=
    {D | ∃ g : G, ∃ θ ∈ 𝓗, ε < |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ|}
  have hcompl : Goodᶜ ⊆ Bad := by
    intro D hD
    by_contra hnotBad
    apply hD
    have hall : ∀ g : G, ∀ θ ∈ 𝓗, |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ| ≤ ε := by
      intro g θ hθ
      by_contra hgt
      push Not at hgt
      exact hnotBad ⟨g, θ, hθ, hgt⟩
    have hworst : ∀ θ ∈ 𝓗, |worstGroupEmpRisk ctx D θ - worstGroupRisk ctx θ| ≤ ε := by
      intro θ hθ
      refine (abs_sup'_sub_sup'_le (fun g => groupEmpRisk ctx (D g) θ)
        (fun g => groupRisk ctx g θ)).trans ?_
      exact Finset.sup'_le _ _ fun g _ => hall g θ hθ
    have herm : ∀ θ_hat ∈ 𝓗,
        (∀ θ ∈ 𝓗, worstGroupEmpRisk ctx D θ_hat ≤ worstGroupEmpRisk ctx D θ) →
        ∀ θ ∈ 𝓗, worstGroupRisk ctx θ_hat ≤ worstGroupRisk ctx θ + 2 * ε := by
      intro θ_hat hhat hmin θ hθ
      have h1 := (abs_le.mp (hworst θ_hat hhat)).1
      have h2 := (abs_le.mp (hworst θ hθ)).2
      have h3 := hmin θ hθ
      linarith
    exact ⟨hall, hworst, herm⟩
  have hbad_le : multiGroupSampleLaw ctx Bad ≤ ENNReal.ofReal δ :=
    (multiDist_uniformDeviation_le ctx hiid 𝓗 hrange hmeas hn1 hε).trans
      (ENNReal.ofReal_le_ofReal hbound)
  have hcover : (1 : ℝ≥0∞) ≤ multiGroupSampleLaw ctx Good + multiGroupSampleLaw ctx Goodᶜ := by
    have h := measure_union_le (μ := multiGroupSampleLaw ctx) Good Goodᶜ
    rwa [Set.union_compl_self, measure_univ] at h
  rw [ENNReal.ofReal_sub 1 hδ.le, ENNReal.ofReal_one]
  refine tsub_le_iff_right.mpr ?_
  exact hcover.trans (add_le_add le_rfl ((measure_mono hcompl).trans hbad_le))

end MultiDistGroupDRO

/-! ## Section 4: Concrete Non-Vacuous Witnesses -/

section ConcreteWitnesses

/-- Helper constructing a binary probability measure `p • dirac 0 + (1 - p) • dirac 1` on `ZMod 2`. -/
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

/-- Concrete non-degenerate `ZMod 2` latent-variable generative model:
* `p_data = (3/4, 1/4)`, `p_z = (1/2, 1/2)`;
* Decoder `p_θ(0 | 0) = 3/4, p_θ(0 | 1) = 1/2` giving marginal `p_θ = (5/8, 3/8) ≠ p_data`;
* Amortized encoder `q_φ(0 | x) = 1/2` (uniform, strictly suboptimal w.r.t. exact Bayes posterior). -/
def zmod2LatentContext : GenLatentContext (ZMod 2) (ZMod 2) Unit Unit where
  dataLaw := bernZMod2 (3 / 4)
  latentPrior := bernZMod2 (1 / 2)
  decoder _ := bernZMod2Kernel (fun z => if z = 0 then (3 / 4 : ℝ) else 1 / 2)
  encoder _ := bernZMod2Kernel (fun _ => (1 / 2 : ℝ))

/-- **Witness 1 (Concrete Non-Degenerate Latent ELBO + Pinsker Witness on `ZMod 2`):**
instantiates `elbo_exact_decomposition` and `genLatent_tv_and_expectation_bound` on
`zmod2LatentContext` with explicit `ε = 1 / 2` and test function `f(x) = 1_{x = 0}`, proving:
* exact ELBO decomposition `discreteMarginalKL + discretePosteriorKL = -H(p_data) - ELBO`,
* strict non-degeneracy (`0 < tvDist p_data p_θ` since `p_data(0) = 3/4 ≠ 5/8 = p_θ(0)`),
* joint KL bound `klDiv (jointEnc) (jointGen) ≤ ENNReal.ofReal (1 / 2)`,
* Pinsker TV bound `(tvDist p_data p_θ).toReal ≤ √((1 / 2) / 2) = 1 / 2`, and
* `[0, 1]`-bounded downstream evaluation functional transfer `|E_{p_data}[f] - E_{p_θ}[f]| ≤ 1 / 2`. -/
theorem witness_genLatent_elbo_pinsker_zmod2 :
    ∃ (ctx : GenLatentContext (ZMod 2) (ZMod 2) Unit Unit) (θ φ : Unit) (ε : ℝ)
      (f : ZMod 2 → ℝ),
      0 < ε ∧
      0 < Probability.tvDist ctx.dataLaw (ctx.marginalGen θ) ∧
      discreteMarginalKL ctx θ + discretePosteriorKL ctx θ φ =
        -discreteEntropy ctx - discreteELBO ctx θ φ ∧
      klDiv (jointEnc ctx φ) (jointGen ctx θ) ≤ ENNReal.ofReal ε ∧
      (Probability.tvDist ctx.dataLaw (ctx.marginalGen θ)).toReal ≤ Real.sqrt (ε / 2) ∧
      |∫ x, f x ∂ctx.dataLaw - ∫ x, f x ∂(ctx.marginalGen θ)| ≤ Real.sqrt (ε / 2) := by
  let ctx := zmod2LatentContext
  let f : ZMod 2 → ℝ := fun x => if x = 0 then 1 else 0
  have hprob_data : IsProbabilityMeasure ctx.dataLaw :=
    bernZMod2_isProb (by norm_num) (by norm_num)
  have hprob_prior : IsProbabilityMeasure ctx.latentPrior :=
    bernZMod2_isProb (by norm_num) (by norm_num)
  have hmarkov_dec : IsMarkovKernel (ctx.decoder ()) :=
    isMarkovKernel_bernZMod2Kernel (fun z => by split_ifs <;> norm_num)
      (fun z => by split_ifs <;> norm_num)
  have hmarkov_enc : IsMarkovKernel (ctx.encoder ()) :=
    isMarkovKernel_bernZMod2Kernel (fun _ => by norm_num) (fun _ => by norm_num)
  have hprob_marg : IsProbabilityMeasure (ctx.marginalGen ()) :=
    GenLatentContext.isProbabilityMeasure_marginalGen ctx ()
  have hpos : ∀ x z : ZMod 2, 0 < dataProb ctx x → 0 < encoderProb ctx () x z →
      0 < priorProb ctx z ∧ 0 < decoderProb ctx () z x := by
    intro x z _ _
    constructor
    · rcases zmod2_eq_zero_or_one z with rfl | rfl
      · rw [priorProb, show ctx.latentPrior = bernZMod2 (1 / 2) from rfl,
          bernZMod2_zero_toReal (by norm_num)]; norm_num
      · rw [priorProb, show ctx.latentPrior = bernZMod2 (1 / 2) from rfl,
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
  have helbo_eq := elbo_exact_decomposition ctx () () hpos
  have hmarg0 : marginalGenProb ctx () 0 = 5 / 8 := by
    rw [marginalGenProb_eq_sum ctx () 0, sum_zmod2]
    change (bernZMod2 (1 / 2) {(0 : ZMod 2)}).toReal * (bernZMod2 (3 / 4) {(0 : ZMod 2)}).toReal +
        (bernZMod2 (1 / 2) {(1 : ZMod 2)}).toReal * (bernZMod2 (1 / 2) {(0 : ZMod 2)}).toReal = 5 / 8
    rw [bernZMod2_zero_toReal (by norm_num), bernZMod2_zero_toReal (by norm_num),
      bernZMod2_one_toReal (by norm_num)]
    norm_num
  have hdata0 : dataProb ctx 0 = 3 / 4 := by
    change (bernZMod2 (3 / 4) {(0 : ZMod 2)}).toReal = 3 / 4
    exact bernZMod2_zero_toReal (by norm_num)
  have htv_pos : 0 < Probability.tvDist ctx.dataLaw (ctx.marginalGen ()) := by
    have h0 := abs_measure_real_sub_le_tvDist ctx.dataLaw (ctx.marginalGen ())
      (measurableSet_singleton (0 : ZMod 2))
    have hdiff : |(ctx.dataLaw {(0 : ZMod 2)}).toReal -
        (ctx.marginalGen () {(0 : ZMod 2)}).toReal| = 1 / 8 := by
      change |dataProb ctx 0 - marginalGenProb ctx () 0| = 1 / 8
      rw [hdata0, hmarg0]
      norm_num
    rw [hdiff] at h0
    exact lt_of_lt_of_le (by norm_num) h0
  have hsupp_joint : ∀ p : ZMod 2 × ZMod 2, jointEnc ctx () {p} ≠ 0 → jointGen ctx () {p} ≠ 0 := by
    rintro ⟨x, z⟩ _
    rw [jointGen_singleton ctx () x z]
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;> rcases zmod2_eq_zero_or_one x with rfl | rfl
    · change bernZMod2 (1 / 2) {(0 : ZMod 2)} * bernZMod2 (3 / 4) {(0 : ZMod 2)} ≠ 0
      rw [bernZMod2_zero, bernZMod2_zero]; positivity
    · change bernZMod2 (1 / 2) {(0 : ZMod 2)} * bernZMod2 (3 / 4) {(1 : ZMod 2)} ≠ 0
      rw [bernZMod2_zero, bernZMod2_one]; norm_num
    · change bernZMod2 (1 / 2) {(1 : ZMod 2)} * bernZMod2 (1 / 2) {(0 : ZMod 2)} ≠ 0
      rw [bernZMod2_one, bernZMod2_zero]; norm_num
    · change bernZMod2 (1 / 2) {(1 : ZMod 2)} * bernZMod2 (1 / 2) {(1 : ZMod 2)} ≠ 0
      rw [bernZMod2_one]; norm_num
  have hkl_joint_eq := (klDiv_fintype_eq (jointEnc ctx ()) (jointGen ctx ()) hsupp_joint).1
  have hkl_sum_le :
      ∑ p : ZMod 2 × ZMod 2,
        (jointEnc ctx () {p}).toReal *
          Real.log ((jointEnc ctx () {p}).toReal / (jointGen ctx () {p}).toReal) ≤ 1 / 2 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x z : ZMod 2,
        (jointEnc ctx () {(x, z)}).toReal *
          Real.log ((jointEnc ctx () {(x, z)}).toReal / (jointGen ctx () {(x, z)}).toReal) ≤
        (jointEnc ctx () {(x, z)}).toReal *
          ((jointEnc ctx () {(x, z)}).toReal / (jointGen ctx () {(x, z)}).toReal - 1) := by
      intro x z
      have hratio_pos : 0 < (jointEnc ctx () {(x, z)}).toReal / (jointGen ctx () {(x, z)}).toReal := by
        rw [jointEnc_singleton ctx () x z, jointGen_singleton ctx () x z,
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
            (jointEnc ctx () {(x, z)}).toReal *
              Real.log ((jointEnc ctx () {(x, z)}).toReal / (jointGen ctx () {(x, z)}).toReal)
        ≤ ∑ x : ZMod 2, ∑ z : ZMod 2,
            (jointEnc ctx () {(x, z)}).toReal *
              ((jointEnc ctx () {(x, z)}).toReal / (jointGen ctx () {(x, z)}).toReal - 1) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hterm x z
      _ ≤ 1 / 2 := by
          simp_rw [jointEnc_singleton, jointGen_singleton, ENNReal.toReal_mul]
          rw [sum_zmod2, sum_zmod2, sum_zmod2]
          simp only [ctx, zmod2LatentContext, bernZMod2Kernel, Kernel.coe_mk,
            ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0),
            bernZMod2_zero_toReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
            bernZMod2_zero_toReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
            bernZMod2_one_toReal (by norm_num : (3 / 4 : ℝ) ≤ 1),
            bernZMod2_one_toReal (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          norm_num
  have hkl_le : klDiv (jointEnc ctx ()) (jointGen ctx ()) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hkl_joint_eq]
    exact ENNReal.ofReal_le_ofReal hkl_sum_le
  have hgen_bound := genLatent_tv_and_expectation_bound ctx () () (by norm_num) hkl_le
  have hf_bound : |∫ x, f x ∂ctx.dataLaw - ∫ x, f x ∂(ctx.marginalGen ())| ≤
      Real.sqrt ((1 / 2 : ℝ) / 2) := by
    have h := hgen_bound.2.2 zero_le_one (measurable_of_countable f)
      (fun x => by simp only [f]; split_ifs <;> norm_num)
      (fun x => by simp only [f]; split_ifs <;> norm_num)
    simpa [one_mul] using h
  exact ⟨ctx, (), (), 1 / 2, f, by norm_num, htv_pos, helbo_eq.2.1, hkl_le,
    hgen_bound.2.1, hf_bound⟩

/-- **Witness 2 (Concrete Metric Pushforward `W₁` & 2-Step Reverse-Chain Diffusion Witness):**
simultaneously instantiates:
* `wasserstein1_pushforward_lipschitz_le` with the `2`-Lipschitz decoder `z ↦ 2 * z` on `ℝ`
  mapping `dirac 0` and `dirac 1`, and
* `reverseChain_tvDist_le_sqrt_sum` on a concrete non-degenerate 2-step reverse Markov chain on
  `ZMod 2` with distinct priors `p₀ ≠ q₀` and distinct transitions `pStep ≠ qStep`, certifying
  positive prior/step KL error budgets summing to `ε_prior + ε_0 + ε_1 = 1 / 2` and final TV bound
  `≤ √((1 / 2) / 2) = 1 / 2`. -/
theorem witness_metric_reverseChain_diffusion_zmod2 :
    ∃ (p₀ q₀ : Measure (ZMod 2)) (pStep qStep : ℕ → Kernel (ZMod 2) (ZMod 2))
      (ε_prior : ℝ) (ε_step : ℕ → ℝ),
      IsProbabilityMeasure p₀ ∧
      IsProbabilityMeasure q₀ ∧
      wasserstein1 ((Measure.dirac (0 : ℝ)).map (fun z => (2 : ℝ) * z))
          ((Measure.dirac (1 : ℝ)).map (fun z => (2 : ℝ) * z)) ≤
        ((2 : ℝ≥0) : ℝ≥0∞) * wasserstein1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ∧
      0 < ε_prior ∧
      klDiv (markovChainMarginal p₀ pStep 2) (markovChainMarginal q₀ qStep 2) ≤
        ENNReal.ofReal (ε_prior + ∑ t ∈ Finset.range 2, ε_step t) ∧
      (Probability.tvDist (markovChainMarginal p₀ pStep 2)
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
  have hw_lip : wasserstein1 ((Measure.dirac (0 : ℝ)).map (fun z => (2 : ℝ) * z))
      ((Measure.dirac (1 : ℝ)).map (fun z => (2 : ℝ) * z)) ≤
      ((2 : ℝ≥0) : ℝ≥0∞) * wasserstein1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) := by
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
          rw [hsingle (pStep t) y, hsingle (qStep t) y]
          rw [mul_div_mul_left _ _ (ne_of_gt hμx_pos)]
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

/-- Concrete non-degenerate `Fin 2`-group supervised DRO context on `X = ZMod 2`, `Y = ZMod 2`,
with `2` distinct group distributions (`(3/4, 1/4)` vs `(1/4, 3/4)`), `2` hypotheses
(`θ = 0` identity vs `θ = 1` bit-flip), `0-1` loss, and `n` IID samples per group. -/
def fin2GroupDROContext (n : ℕ) :
    MultiDistContext (Fin 2) (ZMod 2) (ZMod 2) (ZMod 2) (Fin 2) n where
  populations g := if g = 0 then bernZMod2 (3 / 4) else bernZMod2 (1 / 4)
  tasks g := bernZMod2Kernel
    (fun x => if g = 0 then (if x = 0 then 3 / 4 else 1 / 4) else (if x = 0 then 1 / 4 else 3 / 4))
  samplings g := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (if g = 0 then bernZMod2 (3 / 4) else bernZMod2 (1 / 4))
      (bernZMod2Kernel
        (fun x => if g = 0 then (if x = 0 then 3 / 4 else 1 / 4) else (if x = 0 then 1 / 4 else 3 / 4)))) n
  model θ x := if θ = 0 then x else x + 1
  loss o y := if o = y then 0 else 1

instance instIsProbFin2GroupDROPop (n : ℕ) (g : Fin 2) :
    IsProbabilityMeasure ((fin2GroupDROContext n).populations g) := by
  unfold fin2GroupDROContext
  dsimp only
  split_ifs <;> exact bernZMod2_isProb (by norm_num) (by norm_num)

instance instIsMarkovFin2GroupDROTask (n : ℕ) (g : Fin 2) :
    IsMarkovKernel ((fin2GroupDROContext n).tasks g) := by
  unfold fin2GroupDROContext
  dsimp only
  exact isMarkovKernel_bernZMod2Kernel (fun x => by split_ifs <;> norm_num)
    (fun x => by split_ifs <;> norm_num)

instance instIsProbFin2GroupDROSamp (n : ℕ) (g : Fin 2) :
    IsProbabilityMeasure ((fin2GroupDROContext n).samplings g) := by
  unfold fin2GroupDROContext
  dsimp only
  have : IsProbabilityMeasure (if g = 0 then bernZMod2 (3 / 4) else bernZMod2 (1 / 4)) := by
    split_ifs <;> exact bernZMod2_isProb (by norm_num) (by norm_num)
  have : IsMarkovKernel (bernZMod2Kernel
      (fun x => if g = 0 then (if x = 0 then 3 / 4 else 1 / 4) else (if x = 0 then 1 / 4 else 3 / 4))) :=
    isMarkovKernel_bernZMod2Kernel (fun x => by split_ifs <;> norm_num)
      (fun x => by split_ifs <;> norm_num)
  unfold dataLaw
  infer_instance

/-- **Witness 3A (Concrete Factor-`2` ERM-vs-DRO Separation & Exact Mixture Duality Witness):**
instantiates `multiDist_mixture_duality` and `multiDist_erm_vs_dro_factorK_separation` at `K = 2`. -/
theorem witness_multiDist_factorK_sharp_fin2 :
    ∃ (ctx : MultiDistContext (Fin 2) (Fin 2) (ZMod 2) ℝ Bool 1),
      (∀ g : Fin 2, IsProbabilityMeasure (ctx.populations g)) ∧
      (∀ g : Fin 2, IsMarkovKernel (ctx.tasks g)) ∧
      (⨆ (w : Fin 2 → ℝ≥0∞) (_ : IsSimplexWeight w), mixtureEnnRisk ctx w false) =
        ctx.worstGroupEnnRisk false ∧
      ctx.worstGroupEnnRisk false = (2 : ℝ≥0∞) * uniformAvgEnnRisk ctx false ∧
      uniformAvgEnnRisk ctx false < uniformAvgEnnRisk ctx true ∧
      ctx.worstGroupEnnRisk true < ctx.worstGroupEnnRisk false := by
  let ctx := factorKSepContext 2
  have hsep := multiDist_erm_vs_dro_factorK_separation 2 le_rfl
  have hdual := multiDist_mixture_duality ctx false
  have hsharp : ctx.worstGroupEnnRisk false = (2 : ℝ≥0∞) * uniformAvgEnnRisk ctx false := by
    simpa [ctx, Fintype.card_fin] using hsep.2.2.1
  exact ⟨ctx, hsep.1, hsep.2.1, hdual, hsharp, hsep.2.2.2.1, hsep.2.2.2.2⟩

/-- **Witness 3B (Concrete Finite-Sample Multi-Distribution Group-DRO PAC Witness on `Fin 2 × ZMod 2`):**
instantiates `multiDist_worstGroup_pac_bound` on `fin2GroupDROContext 28` (`|G| = 2`, `|𝓗| = 2`,
`ε = 1 / 4`, `δ = 1 / 4`, `n = 28`), certifying:
* explicit sample complexity `⌈log (2 * 2 * 2 / (1 / 4)) / (2 * (1 / 4)²)⌉₊ ≤ 28`, and
* with probability `≥ 3 / 4` under `multiGroupSampleLaw`, EVERY group and EVERY hypothesis satisfy
  `|groupEmpRisk - groupRisk| ≤ 1 / 4`, `|worstGroupEmpRisk - worstGroupRisk| ≤ 1 / 4`, and any
  empirical Group-DRO minimizer has worst-group excess risk `≤ 1 / 2`. -/
theorem witness_multiDist_groupDRO_pac_fin2 :
    ∃ (𝓗 : Finset (Fin 2)) (ε δ : ℝ) (n : ℕ),
      0 < ε ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ⌈Real.log (2 * (Fintype.card (Fin 2) : ℝ) * (𝓗.card : ℝ) / δ) / (2 * ε ^ 2)⌉₊ ≤ n ∧
      (∀ g : Fin 2, Sampling.IID ((fin2GroupDROContext n).groupLaw g)
        ((fin2GroupDROContext n).samplings g)) ∧
      ENNReal.ofReal (1 - δ) ≤
        multiGroupSampleLaw (fin2GroupDROContext n)
          {D | (∀ g : Fin 2, ∀ θ ∈ 𝓗,
                  |groupEmpRisk (fin2GroupDROContext n) (D g) θ -
                    groupRisk (fin2GroupDROContext n) g θ| ≤ ε) ∧
               (∀ θ ∈ 𝓗,
                  |worstGroupEmpRisk (fin2GroupDROContext n) D θ -
                    worstGroupRisk (fin2GroupDROContext n) θ| ≤ ε) ∧
               (∀ θ_hat ∈ 𝓗,
                  (∀ θ ∈ 𝓗,
                    worstGroupEmpRisk (fin2GroupDROContext n) D θ_hat ≤
                      worstGroupEmpRisk (fin2GroupDROContext n) D θ) →
                  ∀ θ ∈ 𝓗,
                    worstGroupRisk (fin2GroupDROContext n) θ_hat ≤
                      worstGroupRisk (fin2GroupDROContext n) θ + 2 * ε)} := by
  let 𝓗 : Finset (Fin 2) := Finset.univ
  have hiid : ∀ g : Fin 2, Sampling.IID ((fin2GroupDROContext 28).groupLaw g)
      ((fin2GroupDROContext 28).samplings g) := fun _ => rfl
  have hrange : ∀ θ ∈ 𝓗, ∀ z : ZMod 2 × ZMod 2,
      groupPointLoss (fin2GroupDROContext 28) θ z ∈ Set.Icc (0 : ℝ) 1 := by
    intro θ _ z
    unfold groupPointLoss fin2GroupDROContext
    dsimp only
    split_ifs <;> norm_num
  have hmeas : ∀ θ ∈ 𝓗, Measurable (groupPointLoss (fin2GroupDROContext 28) θ) :=
    fun _ _ => measurable_of_countable _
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
      simp [𝓗, Fintype.card_fin]
      norm_num
    rw [harg, Real.log_pow]
    have hEq : ((5 : ℕ) : ℝ) * Real.log 2 / (2 * (1 / 4 : ℝ) ^ 2) = 40 * Real.log 2 := by
      norm_num
      ring
    rw [hEq]
    push_cast
    linarith
  have hpac := multiDist_worstGroup_pac_bound (fin2GroupDROContext 28) hiid 𝓗 Finset.univ_nonempty
    hrange hmeas (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hn_bound
  exact ⟨𝓗, 1 / 4, 1 / 4, 28, by norm_num, ⟨by norm_num, by norm_num⟩, hn_bound, hiid, hpac⟩

end ConcreteWitnesses

end OpenTheory.Generative.GenerativeModelingTheory
