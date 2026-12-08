import Foundations.Analysis.BooleanFourier
import Foundations.Optimization.SharpnessDescent
import Objects.Setup
import Objects.Derived
import Objects.Architecture.Feedforward
import Objects.Architecture.Properties
import Objects.Architecture.Attention
import Objects.Optimizer.Spec
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Assumptions.Witnesses
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Identifiability.Core
import Theorems.Bridge.Transfer
import Theorems.Generalization.ConvolutionalGeneralization
import Theorems.Generalization.SurrogateCalibration
import Theorems.Generalization.GenerativeModeling
import Theorems.Optimization.LocalSharpnessDescent
import Theorems.Optimization.PreconditionedDescent
import Theorems.Optimization.InContextRetrieval
import Theorems.Optimization.ICLLinearAttentionGD
import Theorems.Approximation.SequenceArchSeparation
import Theorems.Witnesses.Countermodels

/-! # Deep-Learning Assumption Minimality Countermodels (`Theorems/Witnesses/Minimality.lean`)

Layer 5 (`Theorems.Witnesses.Minimality`) upgrades legacy
`Theory/Generative/MinimalityCountermodels.lean` directly onto the pure Layer 1–5 spine
(`Foundations.*`, `Objects.*`, `Assumptions.*`, `Problems.*`, and `Theorems.*`), **deleting** the
hollow `cm_opNorm_subGaussian_mono_drop_*` countermodels and trivial/non-DL checks, **not
duplicating** `cm_pinsker_drop_prob_*` (already extracted to `Foundations.Probability.Pinsker`) or
`not_identifiable_task_drop_n_pos` (already in `Theorems.Witnesses.Countermodels`), and grounding
all genuine deep-learning drop-one minimality countermodels onto `Problems.NoGo`,
`WellPosedSequentDisproved`, `Problems.TheoremFamily`, and kernel-checked `Problems.Dominates`:

1. **Statistical Learning, Bayes Risk, `ennRisk`, Contamination & Identifiability Minimality**:
   - `cm_bayesRisk_drop_zeroOne` + `noGo_bayesRisk_drop_zeroOne` (`constOneLossSetup`)
   - `cm_ennRisk_drop_nonneg` + `noGo_ennRisk_drop_nonneg` (`signedLossSetup`)
   - `cm_guarded_contaminated_prob_drop_guard` + `noGo_guarded_contaminated_prob_drop_guard`
     (genuine unguarded `Sampling.Contaminated` at `ε = 2` having total mass `2 ≠ 1`)
   - `cm_identifiable_law_drop_n_pos` & `cm_identifiable_population_drop_n_pos` (at `n = 0`)
   - `cm_excessRisk_drop_uniformDev` & `cm_excessRisk_drop_approxERM` (on `Objects.BatchSetup`)
2. **CNN Complexity, Softmax Calibration, `AdamW` Weight Decay & Architecture Homogeneity**:
   - `cm_cnn_sample_ratio_drop_c_pos` & `cm_cnn_sample_ratio_drop_C_axis_gt_one`
   - `cm_softmaxCE_margin_drop_lt_log2` (`SurrogateCalibration`)
   - `cm_adamW_eq_adam_drop_wd_zero` (`Objects.Optimizer.OptimizerSpec.applyOneStep`)
   - `cm_grammar_mlp_posHom_drop_bias1` & `cm_grammar_mlp_posHom_drop_bias2` (`Zoo.mlp`)
3. **Feature Learning, Causal Sequence Attention, ICL & Multi-Distribution Group-DRO**:
   - `cm_mvPolynomial_parity_drop_deg_lt` & `cm_degree_kernel_parity_drop_deg_lt` (`BooleanFourier`)
   - `cm_twoLayerAttn_causal_drop_lt` (`SequenceArchSeparation` + `InContextRetrieval`)
   - `cm_iclPopMSE_gaussian_drop_kurtosis` (reusing `ICLLinearAttentionGD.rademacher1x1ICLMeasure`)
   - `cm_multiDist_erm_vs_dro_drop_ge2` (`GenerativeModeling.factorKSepFamily`)
4. **Local Sharpness & Anisotropic Preconditioned Optimization**:
   - `cm_localSharpness_descent_drop_quad` (`LocalSharpnessDescent`)
   - `cm_precond_anisotropic_drop_quad` & `cm_precond_signGD_beats_sgd_drop_ratio`
     (`PreconditionedDescent`)
5. **Upward `NoGo` `TheoremFamily` Exports & Kernel-Checked `Dominates` Edges**.

Zero `sorry`, zero legacy imports, strictly `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Spec TorchLean
open OpenTheory OpenTheory.Foundations.Analysis.BooleanFourier
open OpenTheory.Foundations.Optimization
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Objects.Architecture OpenTheory.Objects.Architecture.Properties
open OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Learner OpenTheory.Assumptions.Witnesses
open OpenTheory.Problems
open OpenTheory.Theorems.Identifiability
open OpenTheory.Theorems.Bridge
open OpenTheory.Theorems.Generalization.ConvolutionalGeneralization
open OpenTheory.Theorems.Generalization.SurrogateCalibration
open OpenTheory.Theorems.Generalization.GenerativeModeling
open OpenTheory.Theorems.Optimization.LocalSharpnessDescent
open OpenTheory.Theorems.Optimization.PreconditionedDescent
open OpenTheory.Theorems.Optimization.InContextRetrieval
open OpenTheory.Theorems.Optimization.ICLLinearAttentionGD
open OpenTheory.Theorems.Approximation.SequenceArchSeparation
open OpenTheory.Theorems.Witnesses.Countermodels
open scoped BigOperators ENNReal NNReal

namespace OpenTheory.Theorems.Witnesses.Minimality

/-! ## Section 1: Statistical Learning, Bayes Risk, `ennRisk`, Contamination & Identifiability Minimality -/

section StatAndIdentifiabilityMinimality

/-- Well-posed deterministic uniform `Bool` setup with constant loss `1` (violating
`Objective.ZeroOne`): every predictor has `ennRisk = 1`, so `ennBayesRisk = 1 ≠ 0`. -/
def constOneLossSetup : BatchSetup Bool Bool Bool Bool Bool 1 where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic id measurable_id }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) 1
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin 1 → Bool × Bool)
  loss := fun _ _ => (1 : EReal)

theorem constOneLossSetup_wellPosed : constOneLossSetup.WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) :=
    inferInstance
  refine
    { prob_population := by dsimp [constOneLossSetup]; infer_instance
      markov_task := by dsimp [constOneLossSetup]; infer_instance
      prob_sampling := by dsimp [constOneLossSetup]; infer_instance
      prob_init := by dsimp [constOneLossSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_const
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot 1 }

/-- **Drop `Objective.ZeroOne` from zero Bayes risk**: keeping `Population.Uniform` and
`Task.Deterministic id` on well-posed `constOneLossSetup` yields `ennBayesRisk = 1 ≠ 0`. -/
theorem cm_bayesRisk_drop_zeroOne :
    WellPosedSequentDisproved
      ({s : BatchSetup Bool Bool Bool Bool Bool 1 |
        Population.Uniform s.world.population ∧
        Task.Deterministic s.world.task id} : BatchRegion Bool Bool Bool Bool Bool 1)
      (fun s => ennBayesRisk s = 0) := by
  refine ⟨constOneLossSetup, ⟨rfl, fun x => Kernel.deterministic_apply measurable_id x⟩,
    constOneLossSetup_wellPosed, ?_⟩
  have hlaw : IsProbabilityMeasure (dataLaw constOneLossSetup) :=
    constOneLossSetup_wellPosed.isProbabilityMeasure_dataLaw
  have h1 : EReal.toENNReal (1 : EReal) = 1 := by
    rw [← EReal.coe_ennreal_one]
    exact EReal.toENNReal_coe
  have hbayes : ennBayesRisk constOneLossSetup = 1 := by
    unfold ennBayesRisk
    have hconst : ∀ g : {g : Bool → Bool // Measurable g},
        (∫⁻ z, (constOneLossSetup.loss (g.val z.1) z.2).toENNReal ∂dataLaw constOneLossSetup) = 1 := by
      intro g
      change (∫⁻ _ : Bool × Bool, (1 : EReal).toENNReal ∂dataLaw constOneLossSetup) = 1
      rw [h1, lintegral_const, measure_univ, mul_one]
    simp_rw [hconst]
    have hne : Nonempty {g : Bool → Bool // Measurable g} := ⟨⟨id, measurable_id⟩⟩
    exact ciInf_const
  show ennBayesRisk constOneLossSetup ≠ 0
  rw [hbayes]
  exact one_ne_zero

/-- `Problems.NoGo` form of `cm_bayesRisk_drop_zeroOne`. -/
theorem noGo_bayesRisk_drop_zeroOne :
    NoGo
      ({s : BatchSetup Bool Bool Bool Bool Bool 1 |
        Population.Uniform s.world.population ∧
        Task.Deterministic s.world.task id} : BatchRegion Bool Bool Bool Bool Bool 1)
      (fun s => ennBayesRisk s = 0) :=
  (wellPosedSequentDisproved_implies_noGo cm_bayesRisk_drop_zeroOne).1

/-- Well-posed uniform `Bool` setup with signed loss `±1` (integrable, violating `0 ≤ pointLoss`):
`realRisk true = 0` (hence `ENNReal.ofReal (realRisk true) = 0`) while `ennRisk true = 1 / 2 ≠ 0`. -/
def signedLossSetup : BatchSetup Bool Bool Bool Bool Bool 1 where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic id measurable_id }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) 1
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin 1 → Bool × Bool)
  loss := fun _ y => ((if y then (1 : ℝ) else (-1 : ℝ) : ℝ) : EReal)

theorem signedLossSetup_wellPosed : signedLossSetup.WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) :=
    inferInstance
  refine
    { prob_population := by dsimp [signedLossSetup]; infer_instance
      markov_task := by dsimp [signedLossSetup]; infer_instance
      prob_sampling := by dsimp [signedLossSetup]; infer_instance
      prob_init := by dsimp [signedLossSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ y => EReal.coe_ne_bot _ }

/-- **Drop `0 ≤ pointLoss` from `ennRisk_eq_ofReal_realRisk`**: on well-posed `signedLossSetup`,
`pointLossReal true` is integrable and `realRisk true = 0`, yet `ennRisk true = 1 / 2 ≠ 0`. -/
theorem cm_ennRisk_drop_nonneg :
    WellPosedSequentDisproved
      ({s : BatchSetup Bool Bool Bool Bool Bool 1 |
        Integrable (pointLossReal s true) (dataLaw s)} : BatchRegion Bool Bool Bool Bool Bool 1)
      (fun s => ennRisk s true = ENNReal.ofReal (realRisk s true)) := by
  have hwp := signedLossSetup_wellPosed
  have : IsProbabilityMeasure (dataLaw signedLossSetup) := hwp.isProbabilityMeasure_dataLaw
  have : SFinite signedLossSetup.world.population := by dsimp [signedLossSetup]; infer_instance
  have hint : Integrable (pointLossReal signedLossSetup true) (dataLaw signedLossSetup) :=
    Integrable.of_finite
  have hdet : Task.Deterministic signedLossSetup.world.task id :=
    fun x => Kernel.deterministic_apply measurable_id x
  have hrisk : realRisk signedLossSetup true = 0 := by
    rw [realRisk_eq_integral signedLossSetup hdet (measurable_of_countable _)]
    change ∫ x : Bool, (if x then (1 : ℝ) else (-1 : ℝ)) ∂(uniformOn (Set.univ : Set Bool)) = 0
    rw [integral_uniformOn_bool]
    norm_num
  have henn : ennRisk signedLossSetup true = (2 : ℝ≥0∞)⁻¹ := by
    unfold ennRisk pointLossENN pointLoss dataLaw World.dataLaw
    dsimp only [signedLossSetup]
    rw [Measure.lintegral_compProd (measurable_of_countable _)]
    have h1 : (1 : EReal).toENNReal = 1 := by
      rw [← EReal.coe_ennreal_one]
      exact EReal.toENNReal_coe
    have hinner : ∀ x : Bool,
        ∫⁻ y : Bool, (((if y then (1 : ℝ) else (-1 : ℝ) : ℝ) : EReal)).toENNReal
          ∂(Kernel.deterministic id measurable_id x) =
          if x then (1 : ℝ≥0∞) else 0 := fun x => by
      rw [Kernel.deterministic_apply, lintegral_dirac' _ (measurable_of_countable _)]
      cases x
      · simp
      · simpa using h1
    simp_rw [hinner]
    rw [lintegral_fintype, Fintype.sum_bool]
    simpa using uniformOn_bool_singleton true
  refine ⟨signedLossSetup, hint, hwp, ?_⟩
  show ennRisk signedLossSetup true ≠ ENNReal.ofReal (realRisk signedLossSetup true)
  rw [hrisk, henn, ENNReal.ofReal_zero]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top

/-- `Problems.NoGo` form of `cm_ennRisk_drop_nonneg`. -/
theorem noGo_ennRisk_drop_nonneg :
    NoGo
      ({s : BatchSetup Bool Bool Bool Bool Bool 1 |
        Integrable (pointLossReal s true) (dataLaw s)} : BatchRegion Bool Bool Bool Bool Bool 1)
      (fun s => ennRisk s true = ENNReal.ofReal (realRisk s true)) :=
  (wellPosedSequentDisproved_implies_noGo cm_ennRisk_drop_nonneg).1

/-- **Drop `ε ≤ 1` from `Sampling.GuardedContaminated.isProbabilityMeasure`**: keeping BOTH
probability components `ρ = dirac (false, false)`, `Q = dirac (true, true)` and genuine unguarded
`Sampling.Contaminated ρ Q 2 S`, setting `ε = 2 > 1` yields total mass `S Set.univ = 2 ≠ 1`,
refuting `IsProbabilityMeasure S`. -/
theorem cm_guarded_contaminated_prob_drop_guard :
    ∃ (ρ Q : Measure (Bool × Bool)) (ε : ℝ≥0∞) (S : BatchSampling Bool Bool 1),
      IsProbabilityMeasure ρ ∧ IsProbabilityMeasure Q ∧
      Sampling.Contaminated ρ Q ε S ∧ ¬ Sampling.GuardedContaminated ρ Q ε S ∧
      ¬ IsProbabilityMeasure S := by
  let ρ : Measure (Bool × Bool) := Measure.dirac (false, false)
  let Q : Measure (Bool × Bool) := Measure.dirac (true, true)
  let μ : Measure (Bool × Bool) := ((1 : ℝ≥0∞) - 2) • ρ + (2 : ℝ≥0∞) • Q
  let S : BatchSampling Bool Bool 1 := StatLean.StatisticalLearning.sampleLaw μ 1
  have hμ_univ : μ Set.univ = 2 := by
    have hsub : (1 : ℝ≥0∞) - 2 = 0 := tsub_eq_zero_of_le (by norm_num)
    simp [μ, hsub, Q]
  have hS_univ : S Set.univ = 2 := by
    have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofNat_lt_top⟩
    have hpi : (Measure.pi fun _ : Fin 1 => μ) Set.univ = ∏ _ : Fin 1, μ Set.univ := by
      have huniv : (Set.univ : Set (Fin 1 → Bool × Bool)) = Set.univ.pi fun _ => Set.univ := by
        ext f; simp
      rw [huniv, Measure.pi_pi]
    change (Measure.pi fun _ : Fin 1 => μ) Set.univ = 2
    rw [hpi, Finset.prod_const, Finset.card_fin, pow_one, hμ_univ]
  refine ⟨ρ, Q, 2, S, inferInstance, inferInstance, rfl, ?_, ?_⟩
  · intro hg
    have hle := hg.eps_le_one
    norm_num at hle
  · intro hp
    have h1 := hp.measure_univ
    rw [hS_univ] at h1
    norm_num at h1

/-- `Problems.NoGo` form of `cm_guarded_contaminated_prob_drop_guard`. -/
theorem noGo_guarded_contaminated_prob_drop_guard :
    NoGo
      ({t : Measure (Bool × Bool) × Measure (Bool × Bool) × ℝ≥0∞ × BatchSampling Bool Bool 1 |
        IsProbabilityMeasure t.1 ∧ IsProbabilityMeasure t.2.1 ∧
        Sampling.Contaminated t.1 t.2.1 t.2.2.1 t.2.2.2})
      (fun t => IsProbabilityMeasure t.2.2.2) := by
  obtain ⟨ρ, Q, ε, S, hρ, hQ, hcont, _, hnot⟩ := cm_guarded_contaminated_prob_drop_guard
  exact NoGo.of_counterexample (s := (ρ, Q, ε, S)) ⟨hρ, hQ, hcont⟩ hnot

private lemma sampleLaw_zero_eq_dirac {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] :
    StatLean.StatisticalLearning.sampleLaw ρ 0 = Measure.dirac Fin.elim0 := by
  unfold StatLean.StatisticalLearning.sampleLaw
  ext s hs
  by_cases hmem : (Fin.elim0 : Fin 0 → Z) ∈ s
  · have huniv : s = Set.univ := by
      ext f
      have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
      simpa [hf] using hmem
    rw [huniv, measure_univ, measure_univ]
  · have hemp : s = ∅ := by
      ext f
      have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
      simpa [hf] using hmem
    rw [hemp, measure_empty, measure_empty]

/-- **Drop `0 < n` from `Theorems.Identifiability.identifiable_law_family`**: at `n = 0`, two
distinct well-posed IID probability setups have identical 0-sample law `dirac Fin.elim0`,
directly refuting `Problems.Identifiable _ dataLaw`. -/
theorem cm_identifiable_law_drop_n_pos :
    ¬ Identifiable (iidProbMarkovRegion Bool Bool Bool Bool Bool 0) dataLaw := by
  let s₁ : BatchSetup Bool Bool Bool Bool Bool 0 :=
    { world :=
        { population := Measure.dirac false
          task := Kernel.deterministic (fun _ => false) measurable_const }
      sampling := StatLean.StatisticalLearning.sampleLaw
        ((Measure.dirac false) ⊗ₘ Kernel.deterministic (fun _ => false) measurable_const) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm (Fin 0 → Bool × Bool)
      loss := stdBoolZeroOneLoss }
  let s₂ : BatchSetup Bool Bool Bool Bool Bool 0 :=
    { world :=
        { population := Measure.dirac true
          task := Kernel.deterministic (fun _ => true) measurable_const }
      sampling := StatLean.StatisticalLearning.sampleLaw
        ((Measure.dirac true) ⊗ₘ Kernel.deterministic (fun _ => true) measurable_const) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm (Fin 0 → Bool × Bool)
      loss := stdBoolZeroOneLoss }
  have hprob₁ : IsProbabilityMeasure (dataLaw s₁) := by
    dsimp [s₁, dataLaw, World.dataLaw]; infer_instance
  have hprob₂ : IsProbabilityMeasure (dataLaw s₂) := by
    dsimp [s₂, dataLaw, World.dataLaw]; infer_instance
  intro hid
  have hsamp : s₁.sampling = s₂.sampling := by
    change StatLean.StatisticalLearning.sampleLaw (dataLaw s₁) 0 =
      StatLean.StatisticalLearning.sampleLaw (dataLaw s₂) 0
    rw [sampleLaw_zero_eq_dirac (dataLaw s₁), sampleLaw_zero_eq_dirac (dataLaw s₂)]
  have hlaw_eq : dataLaw s₁ = dataLaw s₂ :=
    hid s₁ ⟨rfl, show IsProbabilityMeasure (Measure.dirac false) from inferInstance,
            by dsimp [s₁]; infer_instance⟩
        s₂ ⟨rfl, show IsProbabilityMeasure (Measure.dirac true) from inferInstance,
            by dsimp [s₂]; infer_instance⟩ hsamp
  have hfst : s₁.world.population = s₂.world.population := by
    have h1 := congrArg Measure.fst hlaw_eq
    have h1' : Measure.fst (dataLaw s₁) = s₁.world.population :=
      Measure.fst_compProd s₁.world.population s₁.world.task
    have h2' : Measure.fst (dataLaw s₂) = s₂.world.population :=
      Measure.fst_compProd s₂.world.population s₂.world.task
    rw [← h1', h1, h2']
  have hval := congrArg (fun μ : Measure Bool => μ {false}) hfst
  simp [s₁, s₂] at hval

/-- **Drop `0 < n` from `Theorems.Identifiability.identifiable_population_family`**: at `n = 0`,
distinct Dirac populations `dirac false ≠ dirac true` yield identical 0-sample IID laws, directly
refuting `Problems.Identifiable _ (fun s => s.world.population)`. -/
theorem cm_identifiable_population_drop_n_pos :
    ¬ Identifiable (iidProbMarkovRegion Bool Bool Bool Bool Bool 0) (fun s => s.world.population) := by
  let s₁ : BatchSetup Bool Bool Bool Bool Bool 0 :=
    { world :=
        { population := Measure.dirac false
          task := Kernel.deterministic id measurable_id }
      sampling := StatLean.StatisticalLearning.sampleLaw
        ((Measure.dirac false) ⊗ₘ Kernel.deterministic id measurable_id) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm (Fin 0 → Bool × Bool)
      loss := stdBoolZeroOneLoss }
  let s₂ : BatchSetup Bool Bool Bool Bool Bool 0 :=
    { world :=
        { population := Measure.dirac true
          task := Kernel.deterministic id measurable_id }
      sampling := StatLean.StatisticalLearning.sampleLaw
        ((Measure.dirac true) ⊗ₘ Kernel.deterministic id measurable_id) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm (Fin 0 → Bool × Bool)
      loss := stdBoolZeroOneLoss }
  have hprob₁ : IsProbabilityMeasure (dataLaw s₁) := by
    dsimp [s₁, dataLaw, World.dataLaw]; infer_instance
  have hprob₂ : IsProbabilityMeasure (dataLaw s₂) := by
    dsimp [s₂, dataLaw, World.dataLaw]; infer_instance
  intro hid
  have hsamp : s₁.sampling = s₂.sampling := by
    change StatLean.StatisticalLearning.sampleLaw (dataLaw s₁) 0 =
      StatLean.StatisticalLearning.sampleLaw (dataLaw s₂) 0
    rw [sampleLaw_zero_eq_dirac (dataLaw s₁), sampleLaw_zero_eq_dirac (dataLaw s₂)]
  have hpop_eq : s₁.world.population = s₂.world.population :=
    hid s₁ ⟨rfl, show IsProbabilityMeasure (Measure.dirac false) from inferInstance,
            by dsimp [s₁]; infer_instance⟩
        s₂ ⟨rfl, show IsProbabilityMeasure (Measure.dirac true) from inferInstance,
            by dsimp [s₂]; infer_instance⟩ hsamp
  have hval := congrArg (fun μ : Measure Bool => μ {false}) hpop_eq
  simp [s₁, s₂] at hval

/-- Canonical well-posed `Bool → ℝ` batch setup used to certify necessity of BOTH uniform deviation
and approximate ERM for excess-risk control (`realRisk trained - realRisk comparator ≤ 2ε + η`). -/
def excessRiskMinimalitySetup : BatchSetup Bool ℝ ℝ Bool Bool 1 where
  world :=
    { population := Measure.dirac true
      task := Kernel.deterministic (fun _ : Bool => (1 : ℝ)) measurable_const }
  sampling := Measure.dirac (fun _ : Fin 1 => (false, (0 : ℝ)))
  model := fun h _ => if h then 1 else 0
  algorithm := stdBoolAlgorithm (Fin 1 → Bool × ℝ)
  loss := fun o y => (((o - y) ^ 2 : ℝ) : EReal)

theorem excessRiskMinimalitySetup_wellPosed : excessRiskMinimalitySetup.WellPosed :=
  { prob_population := by dsimp [excessRiskMinimalitySetup]; infer_instance
    markov_task := by dsimp [excessRiskMinimalitySetup]; infer_instance
    prob_sampling := by dsimp [excessRiskMinimalitySetup]; infer_instance
    prob_init := by dsimp [excessRiskMinimalitySetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
    prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
    meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
    meas_params := measurable_id
    nonempty_params := ⟨true⟩
    meas_pointLoss := by
      dsimp [excessRiskMinimalitySetup]
      refine continuous_coe_real_ereal.measurable.comp ?_
      have h1 : Measurable (fun p : Bool × (Bool × ℝ) => (if p.1 then (1 : ℝ) else 0) - p.2.2) :=
        (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0) |>.comp measurable_fst).sub
          (measurable_snd.comp measurable_snd)
      exact h1.pow_const 2
    loss_ne_bot := fun o y => EReal.coe_ne_bot ((o - y) ^ 2) }

private lemma excessRiskMinimalitySetup_realRisk (h : Bool) :
    realRisk excessRiskMinimalitySetup h = if h then 0 else 1 := by
  have hdet : Task.Deterministic excessRiskMinimalitySetup.world.task (fun _ : Bool => (1 : ℝ)) :=
    fun x => Kernel.deterministic_apply measurable_const x
  have hsf : SFinite excessRiskMinimalitySetup.world.population := by
    dsimp [excessRiskMinimalitySetup]; infer_instance
  have hmeas : Measurable (pointLossReal excessRiskMinimalitySetup h) := by
    dsimp [pointLossReal, pointLoss, excessRiskMinimalitySetup]
    refine continuous_const.sub continuous_snd |>.pow 2 |>.measurable
  rw [realRisk_eq_integral excessRiskMinimalitySetup hdet hmeas]
  change ∫ _ : Bool, (((if h then (1 : ℝ) else 0) - 1) ^ 2 : ℝ) ∂(Measure.dirac true) =
    if h then 0 else 1
  rw [integral_dirac]
  cases h <;> norm_num

/-- **Drop uniform deviation from excess-risk control**: keeping exact ERM (`η = 0`) on shifted
1-point dataset `d = [(false, 0)]` vs `world = dirac (true, 1)` at `ε = 0` yields population excess
risk `realRisk false - realRisk true = 1 > 2 * 0 + 0`. -/
theorem cm_excessRisk_drop_uniformDev :
    ∃ (s : BatchSetup Bool ℝ ℝ Bool Bool 1) (d : Fin 1 → Bool × ℝ) (trained comparator : Bool)
      (η ε : ℝ),
      s.WellPosed ∧
      (∀ h, realEmpRisk s d trained ≤ realEmpRisk s d h + η) ∧
      ¬ (∀ h, |realEmpRisk s d h - realRisk s h| ≤ ε) ∧
      ¬ (realRisk s trained - realRisk s comparator ≤ 2 * ε + η) := by
  let d : Fin 1 → Bool × ℝ := fun _ => (false, (0 : ℝ))
  have hemp : ∀ h : Bool, realEmpRisk excessRiskMinimalitySetup d h = if h then 1 else 0 := by
    intro h
    unfold realEmpRisk StatLean.StatisticalLearning.empRisk pointLossReal pointLoss
    simp only [excessRiskMinimalitySetup, d, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one,
      EReal.toReal_coe]
    cases h <;> norm_num
  refine ⟨excessRiskMinimalitySetup, d, false, true, 0, 0,
    excessRiskMinimalitySetup_wellPosed, ?_, ?_, ?_⟩
  · intro h
    rw [hemp false, hemp h]
    cases h <;> norm_num
  · intro hdev
    have h0 := hdev false
    rw [hemp false, excessRiskMinimalitySetup_realRisk false] at h0
    norm_num at h0
  · rw [excessRiskMinimalitySetup_realRisk false, excessRiskMinimalitySetup_realRisk true]
    norm_num

/-- `Problems.NoGo` form of `cm_excessRisk_drop_uniformDev`. -/
theorem noGo_excessRisk_drop_uniformDev :
    NoGo
      ({t : BatchSetup Bool ℝ ℝ Bool Bool 1 × (Fin 1 → Bool × ℝ) × Bool × Bool × ℝ × ℝ |
        t.1.WellPosed ∧
        ∀ h, realEmpRisk t.1 t.2.1 t.2.2.1 ≤ realEmpRisk t.1 t.2.1 h + t.2.2.2.2.1})
      (fun t => realRisk t.1 t.2.2.1 - realRisk t.1 t.2.2.2.1 ≤
        2 * t.2.2.2.2.2 + t.2.2.2.2.1) := by
  obtain ⟨s, d, tr, comp, η, ε, hwp, herm, _, hnot⟩ := cm_excessRisk_drop_uniformDev
  exact NoGo.of_counterexample (s := (s, d, tr, comp, η, ε)) ⟨hwp, herm⟩ hnot

/-- **Drop approximate ERM from excess-risk control**: keeping exact uniform deviation (`ε = 0`)
on matched dataset `d = [(true, 1)]` while picking suboptimal `trained = false` at `η = 0` yields
population excess risk `1 > 2 * 0 + 0`. -/
theorem cm_excessRisk_drop_approxERM :
    ∃ (s : BatchSetup Bool ℝ ℝ Bool Bool 1) (d : Fin 1 → Bool × ℝ) (trained comparator : Bool)
      (η ε : ℝ),
      s.WellPosed ∧
      (∀ h, |realEmpRisk s d h - realRisk s h| ≤ ε) ∧
      ¬ (∀ h, realEmpRisk s d trained ≤ realEmpRisk s d h + η) ∧
      ¬ (realRisk s trained - realRisk s comparator ≤ 2 * ε + η) := by
  let d : Fin 1 → Bool × ℝ := fun _ => (true, (1 : ℝ))
  have hemp : ∀ h : Bool, realEmpRisk excessRiskMinimalitySetup d h = if h then 0 else 1 := by
    intro h
    unfold realEmpRisk StatLean.StatisticalLearning.empRisk pointLossReal pointLoss
    simp only [excessRiskMinimalitySetup, d, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one,
      EReal.toReal_coe]
    cases h <;> norm_num
  refine ⟨excessRiskMinimalitySetup, d, false, true, 0, 0,
    excessRiskMinimalitySetup_wellPosed, ?_, ?_, ?_⟩
  · intro h
    rw [hemp h, excessRiskMinimalitySetup_realRisk h]
    cases h <;> norm_num
  · intro herm
    have h0 := herm true
    rw [hemp false, hemp true] at h0
    norm_num at h0
  · rw [excessRiskMinimalitySetup_realRisk false, excessRiskMinimalitySetup_realRisk true]
    norm_num

/-- `Problems.NoGo` form of `cm_excessRisk_drop_approxERM`. -/
theorem noGo_excessRisk_drop_approxERM :
    NoGo
      ({t : BatchSetup Bool ℝ ℝ Bool Bool 1 × (Fin 1 → Bool × ℝ) × Bool × Bool × ℝ × ℝ |
        t.1.WellPosed ∧
        ∀ h, |realEmpRisk t.1 t.2.1 h - realRisk t.1 h| ≤ t.2.2.2.2.2})
      (fun t => realRisk t.1 t.2.2.1 - realRisk t.1 t.2.2.2.1 ≤
        2 * t.2.2.2.2.2 + t.2.2.2.2.1) := by
  obtain ⟨s, d, tr, comp, η, ε, hwp, hdev, _, hnot⟩ := cm_excessRisk_drop_approxERM
  exact NoGo.of_counterexample (s := (s, d, tr, comp, η, ε)) ⟨hwp, hdev⟩ hnot

end StatAndIdentifiabilityMinimality

/-! ## Section 2: CNN Complexity, Softmax Calibration, `AdamW` & Architecture Homogeneity Minimality -/

section CNNCalibrationOptimizerArchMinimality

/-- **Drop `0 < c` from CNN-vs-MLP sample-complexity ratio**: at `c = 0, k = 1, d = 2, C_axis = 2`,
`k < d` and `1 < C_axis` hold, yet `archComplexity (0 * 1) 2 / archComplexity (0 * 2) 2 = 0 ≠ 1 / 2`. -/
theorem cm_cnn_sample_ratio_drop_c_pos :
    ∃ (c k d : ℕ) (C_axis : ℝ),
      ¬ (0 < c) ∧ 0 < k ∧ k < d ∧ 1 < C_axis ∧
      ¬ (archComplexity (c * k) C_axis / archComplexity (c * d) C_axis = (k : ℝ) / (d : ℝ) ∧
        (k : ℝ) / (d : ℝ) < 1) := by
  refine ⟨0, 1, 2, 2, by omega, by omega, by omega, by norm_num, ?_⟩
  intro h
  have h0 := h.1
  simp [archComplexity] at h0

/-- `Problems.NoGo` form of `cm_cnn_sample_ratio_drop_c_pos`. -/
theorem noGo_cnn_sample_ratio_drop_c_pos :
    NoGo
      ({t : ℕ × ℕ × ℕ × ℝ | 0 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ 1 < t.2.2.2})
      (fun t => archComplexity (t.1 * t.2.1) t.2.2.2 / archComplexity (t.1 * t.2.2.1) t.2.2.2 =
        (t.2.1 : ℝ) / (t.2.2.1 : ℝ) ∧ (t.2.1 : ℝ) / (t.2.2.1 : ℝ) < 1) := by
  obtain ⟨c, k, d, C_axis, _, hk, hkd, hC, hnot⟩ := cm_cnn_sample_ratio_drop_c_pos
  exact NoGo.of_counterexample (s := (c, k, d, C_axis)) ⟨hk, hkd, hC⟩ hnot

/-- **Drop `1 < C_axis` from CNN-vs-MLP sample-complexity ratio**: at `c = 1, k = 1, d = 2,
C_axis = 1`, `Real.log 1 = 0` collapses the `archComplexity` ratio to `0 ≠ 1 / 2`. -/
theorem cm_cnn_sample_ratio_drop_C_axis_gt_one :
    ∃ (c k d : ℕ) (C_axis : ℝ),
      0 < c ∧ 0 < k ∧ k < d ∧ ¬ (1 < C_axis) ∧
      ¬ (archComplexity (c * k) C_axis / archComplexity (c * d) C_axis = (k : ℝ) / (d : ℝ) ∧
        (k : ℝ) / (d : ℝ) < 1) := by
  refine ⟨1, 1, 2, 1, by omega, by omega, by omega, by norm_num, ?_⟩
  intro h
  have h0 := h.1
  simp [archComplexity] at h0

/-- `Problems.NoGo` form of `cm_cnn_sample_ratio_drop_C_axis_gt_one`. -/
theorem noGo_cnn_sample_ratio_drop_C_axis_gt_one :
    NoGo
      ({t : ℕ × ℕ × ℕ × ℝ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.2.1 < t.2.2.1})
      (fun t => archComplexity (t.1 * t.2.1) t.2.2.2 / archComplexity (t.1 * t.2.2.1) t.2.2.2 =
        (t.2.1 : ℝ) / (t.2.2.1 : ℝ) ∧ (t.2.1 : ℝ) / (t.2.2.1 : ℝ) < 1) := by
  obtain ⟨c, k, d, C_axis, hc, hk, hkd, _, hnot⟩ := cm_cnn_sample_ratio_drop_C_axis_gt_one
  exact NoGo.of_counterexample (s := (c, k, d, C_axis)) ⟨hc, hk, hkd⟩ hnot

/-- **Drop `softmaxCELoss z y < Real.log 2` from `SurrogateCalibration.softmaxCE_controls_zeroOne_margin`**:
uniform logits `z = 0` on `Bool` have `softmaxCELoss z false = Real.log 2`, `softmaxProb z false = 1 / 2`,
and zero logit margin (`z true = z false`), refuting strict margin certification. -/
theorem cm_softmaxCE_margin_drop_lt_log2 :
    ∃ (z : Bool → ℝ) (y : Bool),
      ¬ (softmaxCELoss z y < Real.log 2) ∧
      ¬ ((1 / 2 : ℝ) < softmaxProb z y ∧
        (∀ c : Bool, c ≠ y → z c < z y) ∧
        strictZeroOneLoss z y = 0) := by
  refine ⟨fun _ => 0, false, ?_, ?_⟩
  · unfold softmaxCELoss
    simp
  · intro h
    have hlt := h.2.1 true (by decide)
    exact lt_irrefl _ hlt

/-- `Problems.NoGo` form of `cm_softmaxCE_margin_drop_lt_log2`. -/
theorem noGo_softmaxCE_margin_drop_lt_log2 :
    NoGo
      ({p : (Bool → ℝ) × Bool | softmaxCELoss p.1 p.2 ≤ Real.log 2})
      (fun p => (1 / 2 : ℝ) < softmaxProb p.1 p.2 ∧
        (∀ c : Bool, c ≠ p.2 → p.1 c < p.1 p.2) ∧
        strictZeroOneLoss p.1 p.2 = 0) := by
  refine NoGo.of_counterexample (s := (fun _ : Bool => (0 : ℝ), false)) ?_ ?_
  · unfold softmaxCELoss
    simp
    norm_num
  · intro h
    exact lt_irrefl _ (h.2.1 true (by decide))

/-- **Drop `weightDecay = 0` from `Objects.Optimizer.evalDiscrete_adamW_zero_wd_eq_adam`**:
with `weightDecay = 1 ≠ 0`, `lr = 1`, `grad = 0`, and unit parameter tensor `1`, one `.adamW` step
decays the parameter to `0` whereas `.adam` leaves it at `1`. -/
theorem cm_adamW_eq_adam_drop_wd_zero :
    ∃ (cfgW : UpdateConfig .adamW [[1]]) (cfgA : UpdateConfig .adam [[1]])
      (u : PackStep (Optim.AdamW.State ℝ) [[1]]) (g : TensorPack ℝ [[1]]),
      cfgW.baseLrPack = cfgA.baseLrPack ∧
      cfgW.trainableMask = cfgA.trainableMask ∧
      (u.1.get ⟨0, by decide⟩).weightDecay ≠ 0 ∧
      (applyOneStep
          { init := .zero, batch := .fullBatch, update := .adamW,
            schedule := .constant, modifier := .none, horizon := .fixedSteps 1 }
          cfgW 0 u g).2 ≠
        (applyOneStep
          { init := .zero, batch := .fullBatch, update := .adam,
            schedule := .constant, modifier := .none, horizon := .fixedSteps 1 }
          cfgA 0 (adamWToAdamPack u.1, u.2) g).2 := by
  let p0 : Tensor ℝ [1] := Tensor.full [1] (1 : ℝ)
  let stW : Optim.AdamW.State ℝ [1] :=
    { learningRate := 1
      weightDecay := 1
      beta1 := 0
      beta2 := 0
      epsilon := 1
      firstMoment := 0
      secondMoment := 0
      stepCount := 0 }
  let cfgW : UpdateConfig .adamW [[1]] :=
    { lr := 1, beta1 := 0, beta2 := 0, eps := 1, weightDecay := 1 }
  let cfgA : UpdateConfig .adam [[1]] :=
    { lr := 1, beta1 := 0, beta2 := 0, eps := 1, weightDecay := 0 }
  let u : PackStep (Optim.AdamW.State ℝ) [[1]] :=
    (.cons stW .nil, .cons p0 .nil)
  let g : TensorPack ℝ [[1]] := .cons (0 : Tensor ℝ [1]) .nil
  refine ⟨cfgW, cfgA, u, g, rfl, rfl, ?_, ?_⟩
  · show (1 : ℝ) ≠ 0
    norm_num
  · intro heq
    let coord : Fin 1 × PUnit := (⟨0, by decide⟩, PUnit.unit)
    have hhead :
        (match (applyOneStep
            { init := .zero, batch := .fullBatch, update := .adamW,
              schedule := .constant, modifier := .none, horizon := .fixedSteps 1 }
            cfgW 0 u g).2 with
          | .cons t _ => t coord) =
        (match (applyOneStep
            { init := .zero, batch := .fullBatch, update := .adam,
              schedule := .constant, modifier := .none, horizon := .fixedSteps 1 }
            cfgA 0 (adamWToAdamPack u.1, u.2) g).2 with
          | .cons t _ => t coord) := congrArg (fun tp => match tp with | .cons t _ => t coord) heq
    let stA : Optim.Adam.State ℝ [1] :=
      { learningRate := 1
        beta1 := 0
        beta2 := 0
        epsilon := 1
        firstMoment := 0
        secondMoment := 0
        stepCount := 0 }
    have hW_val :
        (match (applyOneStep
            { init := .zero, batch := .fullBatch, update := .adamW,
              schedule := .constant, modifier := .none, horizon := .fixedSteps 1 }
            cfgW 0 u g).2 with
          | .cons t _ => t coord) = 0 := by
      change (Optim.AdamW.update stW p0 0).parameters coord = 0
      simp [Optim.AdamW.update, Optim.Adam.update, Tensor.subSpec, Tensor.scaleSpec, Tensor.map,
        Tensor.addSpec, Tensor.mulSpec, Tensor.map2Spec, stW, p0, coord, Tensor.full]
    have hA_val :
        (match (applyOneStep
            { init := .zero, batch := .fullBatch, update := .adam,
              schedule := .constant, modifier := .none, horizon := .fixedSteps 1 }
            cfgA 0 (adamWToAdamPack u.1, u.2) g).2 with
          | .cons t _ => t coord) = 1 := by
      change (Optim.Adam.update stA p0 0).parameters coord = 1
      simp [Optim.Adam.update, Tensor.subSpec, Tensor.scaleSpec, Tensor.map, Tensor.addSpec,
        Tensor.mulSpec, Tensor.map2Spec, stA, p0, coord, Tensor.full]
    rw [hW_val, hA_val] at hhead
    norm_num at hhead

/-- **Drop `b₁ = 0` from `Objects.Architecture.Properties.grammarMlp_positivelyHomogeneous`**:
a 1-hidden-unit `Zoo.mlp 1 1 1` with `w₁ = 0, b₁ = 1, w₂ = 1, b₂ = 0` outputs `1 ≠ 0` at input `0`,
violating positive homogeneity `f (2 • 0) = 2 • f 0`. -/
theorem cm_grammar_mlp_posHom_drop_bias1 :
    ∃ (w₁ : Tensor ℝ [1, 1]) (b₁ : Tensor ℝ [1])
      (w₂ : Tensor ℝ [1, 1]) (b₂ : Tensor ℝ [1]),
      b₁ ≠ 0 ∧ b₂ = 0 ∧
      ¬ IsPositivelyHomogeneous
        ((Zoo.mlp 1 1 1).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) := by
  let w₁ : Tensor ℝ [1, 1] := 0
  let b₁ : Tensor ℝ [1] := Tensor.full [1] (1 : ℝ)
  let w₂ : Tensor ℝ [1, 1] := Tensor.full [1, 1] (1 : ℝ)
  let b₂ : Tensor ℝ [1] := 0
  let coord : Fin 1 × PUnit := (⟨0, by decide⟩, PUnit.unit)
  refine ⟨w₁, b₁, w₂, b₂, ?_, rfl, ?_⟩
  · intro h
    have h0 := congrArg (fun t : Tensor ℝ [1] => t coord) h
    simp [b₁] at h0
  · intro hhom
    have h2 := hhom 2 (0 : Tensor ℝ [1]) (by norm_num)
    have hval := congrArg (fun t : Tensor ℝ [1] => t coord) h2
    have hsmul0 : ((2 : ℝ) • (0 : Tensor ℝ [1])) = 0 := smul_zero (2 : ℝ)
    rw [hsmul0] at hval
    have hf0 : ((Zoo.mlp 1 1 1).apply
        (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : Tensor ℝ [1]) coord = 1 := by
      change (Torch.MLP.forward ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ (0 : Tensor ℝ [1])) coord = 1
      simp [Torch.MLP.forward, Spec.linearSpec, Activation.reluSpec, Tensor.addSpec,
        Tensor.matVecMulSpec, List.finRange_succ, Spec.get2, Spec.get,
        Tensor.getScalar, Tensor.item, Tensor.unstack, Tensor.map, Tensor.map2Spec, Tensor.full,
        w₁, b₁, w₂, b₂, coord]
    have hsmul_apply :
        (((2 : ℝ) • ((Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : Tensor ℝ [1])) coord) =
        2 * (((Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : Tensor ℝ [1]) coord) := rfl
    rw [hsmul_apply, hf0] at hval
    norm_num at hval

/-- **Drop `b₂ = 0` from `Objects.Architecture.Properties.grammarMlp_positivelyHomogeneous`**:
a 1-hidden-unit `Zoo.mlp 1 1 1` with `w₁ = 0, b₁ = 0, w₂ = 0, b₂ = 1` outputs `1 ≠ 0` at input `0`,
violating positive homogeneity. -/
theorem cm_grammar_mlp_posHom_drop_bias2 :
    ∃ (w₁ : Tensor ℝ [1, 1]) (b₁ : Tensor ℝ [1])
      (w₂ : Tensor ℝ [1, 1]) (b₂ : Tensor ℝ [1]),
      b₁ = 0 ∧ b₂ ≠ 0 ∧
      ¬ IsPositivelyHomogeneous
        ((Zoo.mlp 1 1 1).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) := by
  let w₁ : Tensor ℝ [1, 1] := 0
  let b₁ : Tensor ℝ [1] := 0
  let w₂ : Tensor ℝ [1, 1] := 0
  let b₂ : Tensor ℝ [1] := Tensor.full [1] (1 : ℝ)
  let coord : Fin 1 × PUnit := (⟨0, by decide⟩, PUnit.unit)
  refine ⟨w₁, b₁, w₂, b₂, rfl, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun t : Tensor ℝ [1] => t coord) h
    simp [b₂] at h0
  · intro hhom
    have h2 := hhom 2 (0 : Tensor ℝ [1]) (by norm_num)
    have hval := congrArg (fun t : Tensor ℝ [1] => t coord) h2
    have hsmul0 : ((2 : ℝ) • (0 : Tensor ℝ [1])) = 0 := smul_zero (2 : ℝ)
    rw [hsmul0] at hval
    have hf0 : ((Zoo.mlp 1 1 1).apply
        (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : Tensor ℝ [1]) coord = 1 := by
      change (Torch.MLP.forward ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ (0 : Tensor ℝ [1])) coord = 1
      simp [Torch.MLP.forward, Spec.linearSpec, Activation.reluSpec, Tensor.addSpec,
        Tensor.matVecMulSpec, List.finRange_succ, Spec.get2, Spec.get,
        Tensor.getScalar, Tensor.item, Tensor.unstack, Tensor.map, Tensor.map2Spec, Tensor.full,
        w₁, b₁, w₂, b₂, coord]
    have hsmul_apply :
        (((2 : ℝ) • ((Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : Tensor ℝ [1])) coord) =
        2 * (((Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : Tensor ℝ [1]) coord) := rfl
    rw [hsmul_apply, hf0] at hval
    norm_num at hval

/-- `Problems.NoGo` certificate for dropping zero-bias requirements in `Zoo.mlp` positive homogeneity. -/
theorem noGo_grammar_mlp_posHom_drop_bias1 :
    NoGo
      ({t : Tensor ℝ [1, 1] × Tensor ℝ [1] × Tensor ℝ [1, 1] × Tensor ℝ [1] | t.2.2.2 = 0})
      (fun t => IsPositivelyHomogeneous
        ((Zoo.mlp 1 1 1).apply (.cons t.1 (.cons t.2.1 (.cons t.2.2.1 (.cons t.2.2.2 .nil)))))) := by
  obtain ⟨w₁, b₁, w₂, b₂, _, hb2, hnot⟩ := cm_grammar_mlp_posHom_drop_bias1
  exact NoGo.of_counterexample (s := (w₁, b₁, w₂, b₂)) hb2 hnot

end CNNCalibrationOptimizerArchMinimality

/-! ## Section 3: Feature Learning, Sequence Attention, ICL & Multi-Distribution Group-DRO Minimality -/

section FeatureSequenceICLDROMinimality

/-- **Drop `p.totalDegree < S.card` from `BooleanFourier.mvPolynomial_lt_parity_mse_lower_bound`**:
for `d = 1`, `S = {0}`, and `p = MvPolynomial.X 0` (`totalDegree = 1 = S.card`),
`eval (embedBool x) p = walshChar S x` identically, giving `cubeMSE = 0 < 1`. -/
theorem cm_mvPolynomial_parity_drop_deg_lt :
    ∃ (S : Finset (Fin 1)) (p : MvPolynomial (Fin 1) ℝ),
      ¬ (p.totalDegree < S.card) ∧
      ¬ (cubeMSE (fun x => MvPolynomial.eval (embedBool x) p) (walshChar S) =
          cubeExpect (fun x => (MvPolynomial.eval (embedBool x) p) ^ 2) + 1 ∧
        1 ≤ cubeMSE (fun x => MvPolynomial.eval (embedBool x) p) (walshChar S)) := by
  let S : Finset (Fin 1) := {0}
  let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  refine ⟨S, p, ?_, ?_⟩
  · simp [S, p, MvPolynomial.totalDegree_X]
  · intro h
    have hle := h.2
    have hzero : cubeMSE (fun x => MvPolynomial.eval (embedBool x) p) (walshChar S) = 0 := by
      unfold cubeMSE cubeExpect
      have hpt : ∀ x : Fin 1 → ZMod 2,
          (MvPolynomial.eval (embedBool x) p - walshChar S x) ^ 2 = 0 := by
        intro x
        simp [p, S, walshChar, embedBool]
      simp [hpt]
    rw [hzero] at hle
    norm_num at hle

/-- `Problems.NoGo` form of `cm_mvPolynomial_parity_drop_deg_lt`. -/
theorem noGo_mvPolynomial_parity_drop_deg_lt :
    NoGo
      ({t : Finset (Fin 1) × MvPolynomial (Fin 1) ℝ | t.2.totalDegree ≤ t.1.card})
      (fun t => 1 ≤ cubeMSE (fun x => MvPolynomial.eval (embedBool x) t.2) (walshChar t.1)) := by
  refine NoGo.of_counterexample (s := ({0}, MvPolynomial.X 0)) ?_ ?_
  · simp [MvPolynomial.totalDegree_X]
  · intro hle
    have hzero : cubeMSE (fun x => MvPolynomial.eval (embedBool x) (MvPolynomial.X 0))
        (walshChar ({0} : Finset (Fin 1))) = 0 := by
      unfold cubeMSE cubeExpect
      simp [walshChar]
    rw [hzero] at hle
    norm_num at hle

/-- **Drop `∀ u ∈ U, (K u).totalDegree < S.card` from `degree_lt_kernel_parity_mse_lower_bound`**:
with `d = 1, S = {0}, U = {()}, c () = 1, K () = MvPolynomial.X 0`, `cubeMSE = 0 < 1`. -/
theorem cm_degree_kernel_parity_drop_deg_lt :
    ∃ (S : Finset (Fin 1)) (U : Finset Unit) (c : Unit → ℝ)
      (K : Unit → MvPolynomial (Fin 1) ℝ),
      ¬ (∀ u ∈ U, (K u).totalDegree < S.card) ∧
      ¬ (1 ≤ cubeMSE
          (fun x => ∑ u ∈ U, c u * MvPolynomial.eval (embedBool x) (K u))
          (walshChar S)) := by
  let S : Finset (Fin 1) := {0}
  let U : Finset Unit := {()}
  let c : Unit → ℝ := fun _ => 1
  let K : Unit → MvPolynomial (Fin 1) ℝ := fun _ => MvPolynomial.X 0
  refine ⟨S, U, c, K, ?_, ?_⟩
  · intro h
    have h0 := h () (Finset.mem_singleton_self ())
    simp [S, K, MvPolynomial.totalDegree_X] at h0
  · have hzero : cubeMSE
        (fun x => ∑ u ∈ U, c u * MvPolynomial.eval (embedBool x) (K u))
        (walshChar S) = 0 := by
      unfold cubeMSE cubeExpect
      have hpt : ∀ x : Fin 1 → ZMod 2,
          ((∑ u ∈ U, c u * MvPolynomial.eval (embedBool x) (K u)) - walshChar S x) ^ 2 = 0 := by
        intro x
        simp [U, c, K, S, walshChar, embedBool]
      simp [hpt]
    rw [hzero]
    norm_num

/-- **Drop `t.val < s.val` from `SequenceArchSeparation.twoLayerAttn_strictly_causal`**:
at `L = 1, t = s = 0`, `causalMaskRow 0 0 = true` so `iclRowWeights` puts weight `1 ≠ 0` on
position `0`. -/
theorem cm_twoLayerAttn_causal_drop_lt :
    ∃ (θ : TwoLayerCausalAttention 1 1 1 1) (seq : Fin 1 → Fin 1) (t s : Fin 1),
      ¬ (t.val < s.val) ∧
      ¬ (iclRowWeights (layer1Score θ seq t) (causalMaskRow t) s = 0 ∧
        iclRowWeights (layer2Score θ seq t) (causalMaskRow t) s = 0) := by
  let θ : TwoLayerCausalAttention 1 1 1 1 :=
    { E := fun _ _ => 0
      posEmb := fun _ _ => 0
      WQ₁ := fun _ _ => 0
      WK₁ := fun _ _ => 0
      WV₁ := fun _ _ => 0
      β₁ := 0
      WQ₂ := fun _ _ => 0
      WK₂ := fun _ _ => 0
      WV₂ := fun _ _ => 0
      β₂ := 0 }
  refine ⟨θ, fun _ => 0, 0, 0, by omega, ?_⟩
  intro h
  have h1 := h.1
  have hw : iclRowWeights (layer1Score θ (fun _ => 0) 0) (causalMaskRow (0 : Fin 1)) 0 = 1 := by
    have hsum := Objects.Architecture.Attention.weights_sum_one
      (scoreTensor (layer1Score θ (fun _ => 0) 0))
      (maskTensor (causalMaskRow (0 : Fin 1)))
      ⟨0, by simp [getScalar_maskTensor, causalMaskRow]⟩
    simpa [iclRowWeights, Fin.sum_univ_one] using hsum
  rw [hw] at h1
  norm_num at h1

/-- **Drop `R.κ₄ = 3` from `ICLLinearAttentionGD.iclPopMSE_gaussian_kurtosis_minimizer`**:
reusing `ICLLinearAttentionGD.rademacher1x1ICLMeasure` (`d = 1, N = 1, κ₄ = 1 ≠ 3, σ² = 0`, zero
code duplication), `WStar = (1 / 1) • 1 = 1` whereas the Gaussian formula gives `(1 / 3) • 1 ≠ 1`. -/
theorem cm_iclPopMSE_gaussian_drop_kurtosis :
    ∃ (c : ICLPopMSECarrier),
      c.R.κ₄ ≠ 3 ∧
      ¬ iclGaussianKurtosisMinimizer_theoremFamily.conclusion c := by
  let c : ICLPopMSECarrier :=
    { R := ⟨1, 1, 1, 0, le_rfl, le_rfl, le_rfl, le_rfl⟩
      M := rademacher1x1ICLMeasure
      W := 0 }
  refine ⟨c, by norm_num [c], ?_⟩
  intro h
  have h00 := congrFun (congrFun h.1 ⟨0, by decide⟩) ⟨0, by decide⟩
  simp only [ICLRegime.WStar, ICLRegime.alphaStar, c,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- `Problems.NoGo` certificate for dropping `κ₄ = 3` in `ICLLinearAttentionGD`. -/
theorem noGo_iclPopMSE_gaussian_drop_kurtosis :
    NoGo
      (Set.univ : Set ICLPopMSECarrier)
      iclGaussianKurtosisMinimizer_theoremFamily.conclusion := by
  obtain ⟨c, _, hnot⟩ := cm_iclPopMSE_gaussian_drop_kurtosis
  exact NoGo.of_counterexample (Set.mem_univ c) hnot

/-- **Drop `2 ≤ K` from `GenerativeModeling.familySetup_erm_vs_dro_factorK_separation`**:
at `K = 1` (`¬ 2 ≤ 1`), worst-group risk equals uniform-average risk on `factorKSepFamily 1`,
refuting strict ERM-vs-DRO separation. -/
theorem cm_multiDist_erm_vs_dro_drop_ge2 :
    ∃ (K : ℕ) (_ : NeZero K),
      ¬ (2 ≤ K) ∧
      ¬ ((∀ g : Fin K, IsProbabilityMeasure (factorKSepFamily K g).world.population) ∧
         (∀ g : Fin K, IsMarkovKernel (factorKSepFamily K g).world.task) ∧
         worstGroupEnnRisk (factorKSepFamily K) false =
           (Fintype.card (Fin K) : ℝ≥0∞) * uniformAvgEnnRisk (factorKSepFamily K) false ∧
         uniformAvgEnnRisk (factorKSepFamily K) false <
           uniformAvgEnnRisk (factorKSepFamily K) true ∧
         worstGroupEnnRisk (factorKSepFamily K) true <
           worstGroupEnnRisk (factorKSepFamily K) false) := by
  refine ⟨1, inferInstance, by omega, ?_⟩
  intro h
  have h1 := h.2.2.2.1
  have h2 := h.2.2.2.2
  have havg_eq_worst : ∀ θ : Bool,
      uniformAvgEnnRisk (factorKSepFamily 1) θ = worstGroupEnnRisk (factorKSepFamily 1) θ := by
    intro θ
    unfold uniformAvgEnnRisk worstGroupEnnRisk
    simp
  rw [havg_eq_worst false, havg_eq_worst true] at h1
  exact lt_asymm h1 h2

end FeatureSequenceICLDROMinimality

/-! ## Section 4: Local Sharpness & Anisotropic Preconditioned Optimization Minimality -/

section OptimizationMinimality

/-- **Drop local quadratic upper bound from `LocalSharpnessDescent.localSharpnessDescentFamily`**:
on `L : Parameters 1 → ℝ` with `L 0 = 0` and `L u = 10` for `u ≠ 0` at `u = 0, g = ![1], η = 1,
S_loc = 1`, `quadStepProgress = 1 / 2` while `L (u - η • g) = 10 > -1 / 2`. -/
theorem cm_localSharpness_descent_drop_quad :
    ∃ s : LocalSharpnessStepInstance 1,
      s ∉ localSharpnessStepRegion 1 ∧
      ¬ (localSharpnessDescentFamily 1).conclusion s := by
  let L : Parameters 1 → ℝ := fun x => if x = 0 then 0 else 10
  let g : Parameters 1 := WithLp.toLp 2 ![1]
  let s : LocalSharpnessStepInstance 1 :=
    { L := L, u := 0, g := g, η := 1, S_loc := 1 }
  have hstep_ne : s.u - s.η • s.g ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Parameters 1 => v.ofLp 0) h
    simp [s, g] at h0
  have hgnorm : ‖s.g‖ ^ 2 = 1 := by
    simp [s, g, EuclideanSpace.norm_eq]
  refine ⟨s, ?_, ?_⟩
  · change ¬ (L (s.u - s.η • s.g) ≤ L 0 - 1 * ‖s.g‖ ^ 2 + (1 / 2) * 1 ^ 2 * ‖s.g‖ ^ 2)
    rw [hgnorm]
    simp [L, hstep_ne]
    norm_num
  · change ¬ (L (s.u - s.η • s.g) ≤ L 0 - quadStepProgress 1 1 s.g)
    unfold quadStepProgress
    rw [hgnorm]
    simp [L, hstep_ne]
    norm_num

/-- `Problems.NoGo` certificate for dropping the local quadratic upper bound in
`LocalSharpnessDescent`. -/
theorem noGo_localSharpness_descent_drop_quad :
    NoGo
      (Set.univ : Set (LocalSharpnessStepInstance 1))
      (localSharpnessDescentFamily 1).conclusion := by
  obtain ⟨s, _, hnot⟩ := cm_localSharpness_descent_drop_quad
  exact NoGo.of_counterexample (Set.mem_univ s) hnot

/-- **Drop anisotropic quadratic upper bound from `PreconditionedDescent.optimalDiagonalDescentFamily`**:
on `L : Parameters 1 → ℝ` with `L 0 = 0` and `L u = 10` for `u ≠ 0` at `u = 0, g = ![1], S = ![1]`,
dropping the quadratic upper bound breaks `optimal_diagonal_descent_drop`. -/
theorem cm_precond_anisotropic_drop_quad :
    ∃ s : DiagonalDescentInstance 1,
      (∀ i, 0 < s.S i) ∧
      s ∉ diagonalDescentRegion 1 ∧
      ¬ (optimalDiagonalDescentFamily 1).conclusion s := by
  let L : Parameters 1 → ℝ := fun x => if x = 0 then 0 else 10
  let g : Parameters 1 := WithLp.toLp 2 ![1]
  let s : DiagonalDescentInstance 1 :=
    { L := L, u := 0, g := g, S := fun _ => 1 }
  have hstep_ne : preconditionedStep (optimalDiagStep s.S) s.u s.g ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Parameters 1 => v.ofLp 0) h
    simp [preconditionedStep, optimalDiagStep, s, g] at h0
  refine ⟨s, fun _ => zero_lt_one, ?_, ?_⟩
  · intro hmem
    have hq := hmem.2
    simp [L, hstep_ne, s, g, optimalDiagStep] at hq
    norm_num at hq
  · change ¬ (L (preconditionedStep (optimalDiagStep s.S) s.u s.g) ≤
      L 0 - ∑ i : Fin 1, (g i) ^ 2 / (2 * s.S i))
    simp [L, hstep_ne, s, g]
    norm_num

/-- `Problems.NoGo` certificate for dropping the anisotropic quadratic upper bound in
`PreconditionedDescent`. -/
theorem noGo_precond_anisotropic_drop_quad :
    NoGo
      ({s : DiagonalDescentInstance 1 | ∀ i, 0 < s.S i})
      (optimalDiagonalDescentFamily 1).conclusion := by
  obtain ⟨s, hS, _, hnot⟩ := cm_precond_anisotropic_drop_quad
  exact NoGo.of_counterexample hS hnot

/-- **Drop strict density ratio `‖g‖² / S_max < (l1GradNorm g)² / sharpnessL1 S` from
`PreconditionedDescent.signGD_strictly_beats_scalar_sgd`**: in isotropic 1D (`S = ![1], S_max = 1,
g = ![1]`), both sides equal `1 / 2`, refuting strict `<`. -/
theorem cm_precond_signGD_beats_sgd_drop_ratio :
    ∃ (S : Fin 1 → ℝ) (S_max : ℝ) (g : Parameters 1),
      (∀ i, 0 < S i) ∧ (∀ i, S i ≤ S_max) ∧
      ¬ (‖g‖ ^ 2 / S_max < (l1GradNorm (fun i => g i)) ^ 2 / sharpnessL1 S) ∧
      ¬ (scalarMaxProgress S_max g < (l1GradNorm (fun i => g i)) ^ 2 / (2 * sharpnessL1 S)) := by
  let S : Fin 1 → ℝ := fun _ => 1
  let g : Parameters 1 := WithLp.toLp 2 ![1]
  have hg_norm : ‖g‖ ^ 2 = 1 := by simp [g, EuclideanSpace.norm_eq]
  refine ⟨S, 1, g, fun _ => zero_lt_one, fun _ => le_rfl, ?_, ?_⟩
  · unfold l1GradNorm sharpnessL1
    rw [hg_norm]
    simp [S, g]
  · unfold scalarMaxProgress l1GradNorm sharpnessL1
    simp [S, g]

/-- `Problems.NoGo` certificate for dropping strict gradient density in `signGD_strictly_beats_scalar_sgd`. -/
theorem noGo_precond_signGD_beats_sgd_drop_ratio :
    NoGo
      ({t : (Fin 1 → ℝ) × ℝ × Parameters 1 |
        (∀ i, 0 < t.1 i) ∧ (∀ i, t.1 i ≤ t.2.1)})
      (fun t => scalarMaxProgress t.2.1 t.2.2 <
        (l1GradNorm (fun i => t.2.2 i)) ^ 2 / (2 * sharpnessL1 t.1)) := by
  obtain ⟨S, S_max, g, hS, hle, _, hnot⟩ := cm_precond_signGD_beats_sgd_drop_ratio
  exact NoGo.of_counterexample (s := (S, S_max, g)) ⟨hS, hle⟩ hnot

end OptimizationMinimality

/-! ## Section 5: Exported Upward `NoGo` `TheoremFamily`s & Kernel-Checked `Dominates` Edges -/

section FamiliesAndDominance

/-- Upward `NoGo` `TheoremFamily`: dropping `Objective.ZeroOne` breaks `ennBayesRisk = 0` on every
region extending `{Uniform ∧ Deterministic id}`. -/
def bayesRiskDropZeroOne_noGoFamily :
    TheoremFamily (BatchRegion Bool Bool Bool Bool Bool 1) :=
  noGoUpwardFamily
    {s | Population.Uniform s.world.population ∧ Task.Deterministic s.world.task id}
    (fun s => ennBayesRisk s = 0)
    noGo_bayesRisk_drop_zeroOne .generalization

/-- Upward `NoGo` `TheoremFamily`: dropping `0 ≤ pointLoss` breaks `ennRisk = ofReal realRisk` on
every region extending `{Integrable (pointLossReal · true)}`. -/
def ennRiskDropNonneg_noGoFamily :
    TheoremFamily (BatchRegion Bool Bool Bool Bool Bool 1) :=
  noGoUpwardFamily
    {s | Integrable (pointLossReal s true) (dataLaw s)}
    (fun s => ennRisk s true = ENNReal.ofReal (realRisk s true))
    noGo_ennRisk_drop_nonneg .generalization

/-- Upward `NoGo` `TheoremFamily`: dropping `κ₄ = 3` breaks the Gaussian-kurtosis ICL minimizer
formula on every region containing `Set.univ`. -/
def iclGaussianDropKurtosis_noGoFamily :
    TheoremFamily (Set ICLPopMSECarrier) :=
  noGoUpwardFamily
    (Set.univ : Set ICLPopMSECarrier)
    iclGaussianKurtosisMinimizer_theoremFamily.conclusion
    noGo_iclPopMSE_gaussian_drop_kurtosis .optimization

/-- Upward `NoGo` `TheoremFamily`: dropping the anisotropic quadratic upper bound breaks
`optimalDiagonalDescentFamily 1` on every region extending `{∀ i, 0 < S i}`. -/
def precondAnisotropicDropQuad_noGoFamily :
    TheoremFamily (Set (DiagonalDescentInstance 1)) :=
  noGoUpwardFamily
    {s : DiagonalDescentInstance 1 | ∀ i, 0 < s.S i}
    (optimalDiagonalDescentFamily 1).conclusion
    noGo_precond_anisotropic_drop_quad .optimization

/-- **Kernel-checked upward dominance**: dropping ONLY `Objective.ZeroOne` on
`{Uniform ∧ Deterministic id}` strictly dominates dropping BOTH `Objective.ZeroOne` and
`Population.Uniform` (`{Deterministic id}`). -/
theorem bayesRiskDropZeroOne_dominates_dropZeroOneAndUniform :
    Dominates
      bayesRiskDropZeroOne_noGoFamily.toClaimSpec
      (noGoUpwardFamily
        ({s : BatchSetup Bool Bool Bool Bool Bool 1 | Task.Deterministic s.world.task id} :
          BatchRegion Bool Bool Bool Bool Bool 1)
        (fun s => ennBayesRisk s = 0)
        (noGo_bayesRisk_drop_zeroOne.mono fun _ h => h.2)
        .generalization).toClaimSpec :=
  noGoUpwardFamily_dominates_of_subset
    (fun _ h => h.2) noGo_bayesRisk_drop_zeroOne .generalization

/-- **Kernel-checked upward dominance**: dropping ONLY the anisotropic quadratic upper bound while
retaining `∀ i, 0 < S i` dominates the refutation on `Set.univ` (dropping both positivity and the
quadratic bound). -/
theorem precondAnisotropicDropQuad_dominates_univ :
    Dominates
      precondAnisotropicDropQuad_noGoFamily.toClaimSpec
      (noGoUpwardFamily
        (Set.univ : Set (DiagonalDescentInstance 1))
        (optimalDiagonalDescentFamily 1).conclusion
        (noGo_precond_anisotropic_drop_quad.mono fun _ _ => Set.mem_univ _)
        .optimization).toClaimSpec :=
  noGoUpwardFamily_dominates_of_subset
    (fun _ _ => Set.mem_univ _) noGo_precond_anisotropic_drop_quad .optimization

end FamiliesAndDominance

end OpenTheory.Theorems.Witnesses.Minimality
