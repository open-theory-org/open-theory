import Foundations.Probability.Pinsker
import Models.Grammar.Properties
import Assumptions.Generative.Guarded
import Assumptions.Generative.Optimizers
import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Theory.Regions.ZeroOne
import Theory.Regions.Identifiability
import Theory.Regions.Statistics
import Theory.Learning.StatisticalBridge
import Theory.Learning.ConvolutionalGeneralization
import Theory.Learning.OperatorNorm
import Theory.Training.Dynamics.LocalSharpnessDescent
import Theory.Training.Dynamics.PreconditionedDescent
import Theory.Generative.Countermodels
import Theory.Generative.CoupledStabilityAndRobustness
import Theory.Generative.SparseParityFeatureLearning
import Theory.Generative.SequenceArchSeparation
import Theory.Generative.ICLLinearAttentionGD
import Theory.Generative.ModArithSOTAArchs
import Theory.Generative.GenerativeModelingTheory

/-! # Assumption Minimality Drop-One Countermodels (`Theory/Generative/MinimalityCountermodels.lean`)

Provides genuine, domain-matched, zero-`sorry` drop-one countermodels certifying permanent
subset minimality (`proved_subset_minimal = true` in `atlas/graph.json`) across OpenTheory's
core statistical learning, probability, information theory, optimization, deep-learning dynamics,
feature learning, sequence/ICL, modular arithmetic, SOTA architecture, and DRO stacks:

1. **Completing existing partial-minimality sequents:**
   - `cm_bayesRisk_drop_zeroOne` (completes `nseq_bayesRisk_le_zero`)
   - `cm_ennRisk_drop_nonneg` (completes `nseq_ennRisk_eq_ofReal_risk`)
   - `cm_folded_not_isAddHom_drop_q_lt_p` (completes `nseq_folded_not_isAddHom`)
   - `cm_guarded_contaminated_prob_drop_guard` (completes `nseq_guarded_contaminated_prob`)
   - `cm_cnn_sample_ratio_drop_c_pos` & `cm_cnn_sample_ratio_drop_C_axis_gt_one`
     (completes `native_cnn_vs_mlp_sample_ratio`)
2. **Core Probability, Information Theory & Statistical Learning:**
   - `cm_pinsker_drop_prob` (`nseq_pinsker_ineq`)
   - `cm_law_prob_drop_pop_prob` & `cm_law_prob_drop_markov` (`nseq_isProbabilityMeasure_law`)
   - `cm_identifiable_law_drop_n_pos`, `cm_identifiable_population_drop_n_pos`,
     `cm_identifiable_task_uniform_drop_n_pos` (`nseq_identifiable_*`)
   - `cm_statBridge_excessRisk_drop_dev` & `cm_statBridge_excessRisk_drop_erm`
     (`native_statBridge_excessRisk`)
   - `cm_lipschitz_continuous_drop_lip` (`native_lipschitz_implies_continuous`)
   - `cm_zeroOne_bounded01_drop_zeroOne` (`nseq_zeroOne_bounded01`)
   - `cm_bounded01_nonneg_drop_bounded01` (`nseq_bounded01_nonneg`)
3. **Coupled Stability, Softmax Calibration, Modular Arithmetic & Optimizers:**
   - `cm_softmaxCE_margin_drop_lt_log2` (`native_softmaxCE_controls_margin`)
   - `cm_relabel_not_identifiable_perm_drop_ge3` (`nseq_relabel_not_identifiable_perm`)
   - `cm_folded_aperiodic_drop_not_dvd` (`nseq_folded_aperiodic`)
   - `cm_adamW_eq_adam_drop_wd_zero` (`nseq_adamW_zero_wd_eq_adam`)
   - `cm_grammar_mlp_posHom_drop_bias_zero` (`native_grammar_mlp_posHom`)
4. **Feature Learning, Sequence/ICL, SOTA Architectures & DRO:**
   - `cm_mvPolynomial_parity_drop_deg_lt` (`native_r2_mvPolynomial_lt_parity_lb`)
   - `cm_degree_kernel_parity_drop_deg_lt` (`native_r2_degree_lt_kernel_parity_lb`)
   - `cm_twoLayerAttn_causal_drop_lt` (`native_r3_twoLayerAttn_strictly_causal`)
   - `cm_iclPopMSE_gaussian_drop_kurtosis` (`native_r3_iclPopMSE_gaussian_min`)
   - `cm_circularConv_relabel_drop_ge4` (`nseq_sota_circularConv_cannot_relabel`)
   - `cm_multiDist_erm_vs_dro_drop_ge2` (`native_r5_multiDist_erm_vs_dro_sep`)
5. **Training Dynamics & Optimization:**
   - `cm_localSharpness_descent_drop_quad` (`native_localSharpness_descent`)
   - `cm_precond_anisotropic_drop_quad` (`native_precond_anisotropic_descent`)
   - `cm_precond_signGD_beats_sgd_drop_ratio` (`native_precond_signGD_beats_sgd`)
   - `cm_opNorm_subGaussian_mono_drop_nonneg` & `cm_opNorm_subGaussian_mono_drop_le`
     (`native_opNorm_subGaussian_mono`)

Zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open OpenTheory OpenTheory.Assumptions OpenTheory.Regions OpenTheory.Generative
open scoped ENNReal NNReal BigOperators

namespace OpenTheory.Generative.MinimalityCountermodels

/-! ## 1. Completing Existing Partial-Minimality Sequents -/

/-- Well-posed deterministic uniform `Bool` setting with constant loss `1` (violating
`Objective.ZeroOne`): every parameter has risk `1`, so `bayesRisk = 1 > 0`. -/
def constOneLossSetting : Setting Bool Bool Bool Bool Bool 1 where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic id measurable_id
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) 1
  model := stdBoolModel
  algorithm := stdBoolAlgorithm 1
  loss := fun _ _ => (1 : ℝ)

theorem constOneLossSetting_wellPosed : WellPosedSetting constOneLossSetting := by
  have hlawProb : IsProbabilityMeasure
      (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) := by
    unfold dataLaw
    infer_instance
  refine
    { prob_population := by dsimp [constOneLossSetting]; infer_instance
      markov_task := by dsimp [constOneLossSetting]; infer_instance
      prob_sampling := by dsimp [constOneLossSetting]; infer_instance
      prob_init := by dsimp [constOneLossSetting, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [constOneLossSetting, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_const }

/-- **Drop `Objective.ZeroOne` from `nseq_bayesRisk_le_zero`**: keeping `Task.Deterministic`
on a well-posed uniform `Bool` setting with constant loss `1` yields `s.bayesRisk = 1 > 0`. -/
theorem cm_bayesRisk_drop_zeroOne :
    NativeSequentDisproved
      ({s : Setting Bool Bool Bool Bool Bool 1 |
        Task.Deterministic s.task id} : Region Bool Bool Bool Bool Bool 1)
      (fun s => s.bayesRisk ≤ 0) := by
  refine ⟨constOneLossSetting, constOneLossSetting_wellPosed,
    fun x => Kernel.deterministic_apply measurable_id x, ?_⟩
  have hlaw : IsProbabilityMeasure constOneLossSetting.law :=
    constOneLossSetting_wellPosed.isProbabilityMeasure_law
  have hbayes : constOneLossSetting.bayesRisk = 1 := by
    unfold Setting.bayesRisk StatLean.StatisticalLearning.bestRisk
    have hfun : ∀ f : {f : Bool → Bool | Measurable f},
        StatLean.StatisticalLearning.risk constOneLossSetting.law
          (fun (g : Bool → Bool) (z : Bool × Bool) => constOneLossSetting.loss (g z.1) z.2) f.1 = 1 := by
      intro f
      unfold StatLean.StatisticalLearning.risk
      change ∫ _ : Bool × Bool, (1 : ℝ) ∂constOneLossSetting.law = 1
      rw [integral_const, probReal_univ, one_smul]
    have hset : (fun (f : Bool → Bool) =>
        StatLean.StatisticalLearning.risk constOneLossSetting.law
          (fun (g : Bool → Bool) (z : Bool × Bool) => constOneLossSetting.loss (g z.1) z.2) f) ''
        {f : Bool → Bool | Measurable f} = {(1 : ℝ)} := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact hfun ⟨f, hf⟩
      · rintro rfl
        exact ⟨id, measurable_id, hfun ⟨id, measurable_id⟩⟩
    rw [hset, csInf_singleton]
  show ¬ (constOneLossSetting.bayesRisk ≤ 0)
  rw [hbayes]
  norm_num

/-- Well-posed uniform `Bool` setting with signed loss `±1` (integrable, violating `0 ≤ pointLoss`):
`s.risk θ = 0` (hence `ENNReal.ofReal (s.risk θ) = 0`) while `ennRisk s θ = 1 / 2 ≠ 0`. -/
def signedLossSetting : Setting Bool Bool Bool Bool Bool 1 where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic id measurable_id
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) 1
  model := stdBoolModel
  algorithm := stdBoolAlgorithm 1
  loss := fun _ y => if y then (1 : ℝ) else (-1 : ℝ)

theorem signedLossSetting_wellPosed : WellPosedSetting signedLossSetting := by
  have hlawProb : IsProbabilityMeasure
      (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) := by
    unfold dataLaw
    infer_instance
  refine
    { prob_population := by dsimp [signedLossSetting]; infer_instance
      markov_task := by dsimp [signedLossSetting]; infer_instance
      prob_sampling := by dsimp [signedLossSetting]; infer_instance
      prob_init := by dsimp [signedLossSetting, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [signedLossSetting, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

/-- **Drop `∀ z, 0 ≤ s.pointLoss θ z` from `nseq_ennRisk_eq_ofReal_risk`**: on `signedLossSetting`,
`s.pointLoss true` is integrable against `s.law`, `s.risk true = 0`, yet `ennRisk s true = 1 / 2 ≠ 0`. -/
theorem cm_ennRisk_drop_nonneg :
    ∃ (s : Setting Bool Bool Bool Bool Bool 1) (θ : Bool),
      WellPosedSetting s ∧
      Integrable (s.pointLoss θ) s.law ∧
      ¬ (∀ z : Bool × Bool, 0 ≤ s.pointLoss θ z) ∧
      ennRisk s θ ≠ ENNReal.ofReal (s.risk θ) := by
  have hwp := signedLossSetting_wellPosed
  have : IsProbabilityMeasure signedLossSetting.law := hwp.isProbabilityMeasure_law
  have : IsFiniteMeasure signedLossSetting.population := by
    dsimp [signedLossSetting]; infer_instance
  have hint : Integrable (signedLossSetting.pointLoss true) signedLossSetting.law :=
    Integrable.of_finite
  have hnotnn : ¬ (∀ z : Bool × Bool, 0 ≤ signedLossSetting.pointLoss true z) := by
    intro h
    have h0 := h (false, false)
    simp [Setting.pointLoss, signedLossSetting] at h0
    linarith
  have hdet : Task.Deterministic signedLossSetting.task id :=
    fun x => Kernel.deterministic_apply measurable_id x
  have hrisk : signedLossSetting.risk true = 0 := by
    rw [signedLossSetting.risk_eq_integral hdet (measurable_of_countable _)]
    change ∫ x : Bool, (if x then (1 : ℝ) else (-1 : ℝ)) ∂(uniformOn (Set.univ : Set Bool)) = 0
    rw [integral_uniformOn_bool]
    norm_num
  have henn : ennRisk signedLossSetting true = (2 : ℝ≥0∞)⁻¹ := by
    unfold ennRisk Setting.law dataLaw
    have : IsSFiniteKernel signedLossSetting.task := by
      dsimp [signedLossSetting]; infer_instance
    let g : Bool × Bool → ℝ≥0∞ := fun z => ENNReal.ofReal (if z.2 then (1 : ℝ) else (-1 : ℝ))
    change ∫⁻ z : Bool × Bool, g z ∂(signedLossSetting.population.compProd signedLossSetting.task) =
      (2 : ℝ≥0∞)⁻¹
    rw [Measure.lintegral_compProd (measurable_of_countable g)]
    have hinner : ∀ x : Bool,
        ∫⁻ y : Bool, g (x, y) ∂(signedLossSetting.task x) =
        if x then (1 : ℝ≥0∞) else 0 := by
      intro x
      change ∫⁻ y : Bool, g (x, y) ∂(Kernel.deterministic id measurable_id x) =
        if x then (1 : ℝ≥0∞) else 0
      rw [Kernel.deterministic_apply, lintegral_dirac' _ (measurable_of_countable _)]
      cases x <;> simp [g]
    simp_rw [hinner]
    change ∫⁻ x : Bool, (if x then (1 : ℝ≥0∞) else 0) ∂(uniformOn (Set.univ : Set Bool)) =
      (2 : ℝ≥0∞)⁻¹
    rw [lintegral_fintype, Fintype.sum_bool]
    simpa using uniformOn_bool_singleton true
  refine ⟨signedLossSetting, true, hwp, hint, hnotnn, ?_⟩
  rw [hrisk, henn, ENNReal.ofReal_zero]
  exact ENNReal.inv_ne_zero.mpr (by simp)

/-- **Drop `q < p` from `nseq_folded_not_isAddHom`**: for primes `p = 3, q = 3` (`¬ (3 < 3)`),
`foldMod 3 3 = id` and `foldedModAdd 3 3` is exact addition on `ZMod 3`, which IS an `AddHom`. -/
theorem cm_folded_not_isAddHom_drop_q_lt_p :
    ∃ (p q : ℕ) (_ : NeZero p) (_ : NeZero q),
      Nat.Prime p ∧ Nat.Prime q ∧ ¬ (q < p) ∧
      Task.IsAddHom (Assumptions.Instances.FoldedModularAddition.foldedModAdd p q) := by
  refine ⟨3, 3, inferInstance, inferInstance, by decide, by decide, by omega, ?_⟩
  refine ⟨{
    toFun := fun x => x.1 + x.2
    map_zero' := by simp
    map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel
  }, ?_⟩
  funext x
  have hfold : ∀ s : ZMod 3,
      Assumptions.Instances.FoldedModularAddition.foldMod 3 3 s = s := by
    intro s
    unfold Assumptions.Instances.FoldedModularAddition.foldMod
    exact ZMod.natCast_zmod_val s
  unfold Assumptions.Instances.FoldedModularAddition.foldedModAdd
  exact (hfold (x.1 + x.2)).symm

/-- **Drop `GuardedContaminated` from `nseq_guarded_contaminated_prob`**: without the guard
`ε ≤ 1` (e.g., `ε = 2` on `Sampling.Contaminated`, or the zero dataset measure `S = 0`),
`S` is not a probability measure. -/
theorem cm_guarded_contaminated_prob_drop_guard :
    ∃ (ρ Q : Measure (Bool × Bool)) (ε : ℝ≥0∞) (S : Measure (Fin 1 → Bool × Bool)),
      ¬ GuardedContaminated ρ Q ε S ∧ ¬ IsProbabilityMeasure S := by
  refine ⟨Measure.dirac (false, false), Measure.dirac (true, true), 2, 0, ?_, ?_⟩
  · intro hg
    have hle := hg.eps_le_one
    norm_num at hle
  · intro hp
    have h1 : (0 : Measure (Fin 1 → Bool × Bool)) Set.univ = 1 := hp.measure_univ
    rw [Measure.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1

/-- **Drop `0 < c` from `native_cnn_vs_mlp_sample_ratio`**: at `c = 0, k = 1, d = 2, C_axis = 2`,
`k < d` and `1 < C_axis` hold, yet `archComplexity (0 * 1) 2 / archComplexity (0 * 2) 2 = 0 ≠ 1 / 2`. -/
theorem cm_cnn_sample_ratio_drop_c_pos :
    ∃ (c k d : ℕ) (C_axis : ℝ),
      ¬ (0 < c) ∧ 0 < k ∧ k < d ∧ 1 < C_axis ∧
      ¬ (ConvolutionalGeneralization.archComplexity (c * k) C_axis /
          ConvolutionalGeneralization.archComplexity (c * d) C_axis = (k : ℝ) / (d : ℝ) ∧
        (k : ℝ) / (d : ℝ) < 1) := by
  refine ⟨0, 1, 2, 2, by omega, by omega, by omega, by norm_num, ?_⟩
  intro h
  have h0 := h.1
  simp [ConvolutionalGeneralization.archComplexity] at h0

/-- **Drop `1 < C_axis` from `native_cnn_vs_mlp_sample_ratio`**: at `c = 1, k = 1, d = 2, C_axis = 1`,
`0 < c`, `0 < k`, and `k < d` hold, yet `Real.log 1 = 0` collapses `archComplexity` ratio to `0 ≠ 1 / 2`. -/
theorem cm_cnn_sample_ratio_drop_C_axis_gt_one :
    ∃ (c k d : ℕ) (C_axis : ℝ),
      0 < c ∧ 0 < k ∧ k < d ∧ ¬ (1 < C_axis) ∧
      ¬ (ConvolutionalGeneralization.archComplexity (c * k) C_axis /
          ConvolutionalGeneralization.archComplexity (c * d) C_axis = (k : ℝ) / (d : ℝ) ∧
        (k : ℝ) / (d : ℝ) < 1) := by
  refine ⟨1, 1, 2, 1, by omega, by omega, by omega, by norm_num, ?_⟩
  intro h
  have h0 := h.1
  simp [ConvolutionalGeneralization.archComplexity] at h0

/-! ## 2. Core Probability, Information Theory & Statistical Learning -/

/-- **Drop `IsProbabilityMeasure` from `nseq_pinsker_ineq`**: taking `μ = 0` and
`ν = 2 • dirac true` on `Bool` gives `tvDist μ ν = 2` (`2 * tvDist^2 = 8`) while
`klDiv 0 ν = ν Set.univ = 2 < 8`, strictly refuting Pinsker's inequality. -/
theorem cm_pinsker_drop_prob :
    ∃ (μ ν : Measure Bool),
      ¬ IsProbabilityMeasure μ ∧ ¬ IsProbabilityMeasure ν ∧
      ¬ (ENNReal.ofReal (2 * (OpenTheory.Probability.tvDist μ ν).toReal ^ 2) ≤
          InformationTheory.klDiv μ ν) := by
  let μ : Measure Bool := 0
  let ν : Measure Bool := (2 : ℝ≥0∞) • Measure.dirac true
  have hμ_not : ¬ IsProbabilityMeasure μ := by
    intro h; have h1 := h.measure_univ; simp [μ] at h1
  have hν_not : ¬ IsProbabilityMeasure ν := by
    intro h; have h1 := h.measure_univ
    simp [ν] at h1
  have hν_univ : ν Set.univ = 2 := by simp [ν]
  have hν_fin : IsFiniteMeasure ν := by
    constructor; rw [hν_univ]; exact ENNReal.ofNat_lt_top
  have htv_ge : (2 : ℝ≥0∞) ≤ OpenTheory.Probability.tvDist μ ν := by
    have h := OpenTheory.Probability.abs_measure_real_sub_le_tvDist μ ν MeasurableSet.univ
    rw [hν_univ] at h
    simpa [μ] using h
  have htv_le : OpenTheory.Probability.tvDist μ ν ≤ 2 := by
    have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have h := OpenTheory.Probability.tvDist_le_max_univ μ ν
    rw [hν_univ] at h
    simpa [μ] using h
  have htv_eq : OpenTheory.Probability.tvDist μ ν = 2 := le_antisymm htv_le htv_ge
  have hkl : InformationTheory.klDiv μ ν = 2 := by
    rw [show μ = 0 from rfl, InformationTheory.klDiv_zero_left, hν_univ]
  refine ⟨μ, ν, hμ_not, hν_not, ?_⟩
  rw [htv_eq, hkl]
  norm_num

/-- **Drop ONLY `IsProbabilityMeasure μ` from `nseq_pinsker_ineq` (keeping `IsProbabilityMeasure ν`)**:
taking `μ = 0` and `ν = dirac true` on `Bool` keeps `IsProbabilityMeasure ν` while giving
`tvDist μ ν = 1` (`2 * tvDist^2 = 2`) and `klDiv 0 ν = ν Set.univ = 1 < 2`. -/
theorem cm_pinsker_drop_prob_left :
    ∃ (μ ν : Measure Bool),
      ¬ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ (ENNReal.ofReal (2 * (OpenTheory.Probability.tvDist μ ν).toReal ^ 2) ≤
          InformationTheory.klDiv μ ν) := by
  let μ : Measure Bool := 0
  let ν : Measure Bool := Measure.dirac true
  have hμ_not : ¬ IsProbabilityMeasure μ := by
    intro h; have h1 := h.measure_univ; simp [μ] at h1
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have htv_ge : (1 : ℝ≥0∞) ≤ OpenTheory.Probability.tvDist μ ν := by
    have h := OpenTheory.Probability.abs_measure_real_sub_le_tvDist μ ν MeasurableSet.univ
    simpa [μ, ν] using h
  have htv_le : OpenTheory.Probability.tvDist μ ν ≤ 1 := by
    have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have h := OpenTheory.Probability.tvDist_le_max_univ μ ν
    simpa [μ, ν] using h
  have htv_eq : OpenTheory.Probability.tvDist μ ν = 1 := le_antisymm htv_le htv_ge
  have hkl : InformationTheory.klDiv μ ν = 1 := by
    rw [show μ = 0 from rfl, InformationTheory.klDiv_zero_left]
    simp [ν]
  refine ⟨μ, ν, hμ_not, hν_prob, ?_⟩
  rw [htv_eq, hkl]
  norm_num

/-- **Drop ONLY `IsProbabilityMeasure ν` from `nseq_pinsker_ineq` (keeping `IsProbabilityMeasure μ`)**:
taking `μ = dirac true` and `ν = (2 : ℝ≥0) • dirac true` on `Bool` keeps `IsProbabilityMeasure μ`
while giving `tvDist μ ν ≥ 1` (`2 * tvDist^2 ≥ 2`) and `(klDiv μ ν).toReal = 1 - log 2 < 2`. -/
theorem cm_pinsker_drop_prob_right :
    ∃ (μ ν : Measure Bool),
      IsProbabilityMeasure μ ∧ ¬ IsProbabilityMeasure ν ∧
      ¬ (ENNReal.ofReal (2 * (OpenTheory.Probability.tvDist μ ν).toReal ^ 2) ≤
          InformationTheory.klDiv μ ν) := by
  let μ : Measure Bool := Measure.dirac true
  let ν : Measure Bool := (2 : ℝ≥0) • μ
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hν_univ : ν Set.univ = 2 := by
    simp [ν, μ]
  have hν_not : ¬ IsProbabilityMeasure ν := by
    intro h; have h1 := h.measure_univ; rw [hν_univ] at h1; norm_num at h1
  have hν_fin : IsFiniteMeasure ν := by
    constructor; rw [hν_univ]; exact ENNReal.ofNat_lt_top
  have htv_ge : (1 : ℝ≥0∞) ≤ OpenTheory.Probability.tvDist μ ν := by
    have h := OpenTheory.Probability.abs_measure_real_sub_le_tvDist μ ν MeasurableSet.univ
    have hμu : μ Set.univ = 1 := by simp [μ]
    rw [hμu, hν_univ] at h
    norm_num at h
    exact h
  have htv_ne_top : OpenTheory.Probability.tvDist μ ν ≠ ⊤ := by
    have h := OpenTheory.Probability.tvDist_le_max_univ μ ν
    have hmax : max (μ Set.univ) (ν Set.univ) ≠ ⊤ := by
      rw [show μ Set.univ = 1 by simp [μ], hν_univ]
      norm_num
    exact ne_top_of_le_ne_top hmax h
  have htv_real_ge : (1 : ℝ) ≤ (OpenTheory.Probability.tvDist μ ν).toReal := by
    have h := ENNReal.toReal_mono htv_ne_top htv_ge
    simpa using h
  have hμν : μ ≪ ν := by
    intro s hs
    have h2ne : ((2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
    change ((2 : ℝ≥0) : ℝ≥0∞) * μ s = 0 at hs
    exact (mul_eq_zero.mp hs).resolve_left h2ne
  have hkl_ne_top : InformationTheory.klDiv μ ν ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hμν (Integrable.of_finite)
  have hkl_toReal : (InformationTheory.klDiv μ ν).toReal = 1 - Real.log 2 := by
    have h := InformationTheory.toReal_klDiv_smul_right
      (μ := μ) (ν := μ) Measure.AbsolutelyContinuous.rfl Integrable.of_finite
      (c := (2 : ℝ≥0)) (by norm_num)
    simp only [InformationTheory.klDiv_self, ENNReal.toReal_zero, zero_add, NNReal.coe_ofNat] at h
    have hμr : μ.real Set.univ = 1 := by simp [Measure.real, μ]
    rw [hμr] at h
    linarith
  refine ⟨μ, ν, hμ_prob, hν_not, ?_⟩
  intro hle
  have hle_real := ENNReal.toReal_mono hkl_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity), hkl_toReal] at hle_real
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- **Drop `Population.Probability` from `nseq_isProbabilityMeasure_law`**: keeping a Markov
deterministic task kernel with `population = 0` yields `s.law = 0`, not a probability measure. -/
theorem cm_law_prob_drop_pop_prob :
    ∃ (s : Setting Bool Bool Bool Bool Bool 1),
      ¬ Population.Probability s.population ∧
      IsMarkovKernel s.task ∧
      ¬ IsProbabilityMeasure s.law := by
  let s : Setting Bool Bool Bool Bool Bool 1 :=
    { population := 0
      task := Kernel.deterministic id measurable_id
      sampling := Measure.dirac (fun _ => (false, false))
      model := stdBoolModel
      algorithm := stdBoolAlgorithm 1
      loss := stdBoolZeroOneLoss }
  refine ⟨s, ?_, by dsimp [s]; infer_instance, ?_⟩
  · intro hp; have h1 := hp.measure_univ; simp [s] at h1
  · intro hp
    have h1 := hp.measure_univ
    simp [s, Setting.law, dataLaw] at h1

/-- **Drop `IsMarkovKernel s.task` from `nseq_isProbabilityMeasure_law`**: keeping a probability
population `dirac true` with the zero kernel `task = 0` yields `s.law = 0`, not a probability measure. -/
theorem cm_law_prob_drop_markov :
    ∃ (s : Setting Bool Bool Bool Bool Bool 1),
      Population.Probability s.population ∧
      ¬ IsMarkovKernel s.task ∧
      ¬ IsProbabilityMeasure s.law := by
  let s : Setting Bool Bool Bool Bool Bool 1 :=
    { population := Measure.dirac true
      task := 0
      sampling := Measure.dirac (fun _ => (false, false))
      model := stdBoolModel
      algorithm := stdBoolAlgorithm 1
      loss := stdBoolZeroOneLoss }
  refine ⟨s, show IsProbabilityMeasure (Measure.dirac true) from inferInstance, ?_, ?_⟩
  · intro hm; have h1 := (hm.isProbabilityMeasure true).measure_univ; simp [s] at h1
  · intro hp
    have h1 := hp.measure_univ
    simp [s, Setting.law, dataLaw] at h1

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

/-- **Drop `0 < n` from `nseq_identifiable_law`**: at `n = 0`, two distinct IID probability laws
on `Bool × Bool` have identical 0-sample law `dirac Fin.elim0`, directly refuting `Identifiable`. -/
theorem cm_identifiable_law_drop_n_pos :
    ¬ Pillars.Identifiable
      {s : Setting Bool Bool Bool Bool Bool 0 |
        Sampling.IID s.law s.sampling ∧ IsProbabilityMeasure s.law}
      (fun s => s.law) := by
  let s₁ : Setting Bool Bool Bool Bool Bool 0 :=
    { population := Measure.dirac false
      task := Kernel.deterministic (fun _ => false) measurable_const
      sampling := StatLean.StatisticalLearning.sampleLaw
        (dataLaw (Measure.dirac false) (Kernel.deterministic (fun _ => false) measurable_const)) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm 0
      loss := stdBoolZeroOneLoss }
  let s₂ : Setting Bool Bool Bool Bool Bool 0 :=
    { population := Measure.dirac true
      task := Kernel.deterministic (fun _ => true) measurable_const
      sampling := StatLean.StatisticalLearning.sampleLaw
        (dataLaw (Measure.dirac true) (Kernel.deterministic (fun _ => true) measurable_const)) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm 0
      loss := stdBoolZeroOneLoss }
  have hprob₁ : IsProbabilityMeasure s₁.law := by
    dsimp [s₁, Setting.law, dataLaw]; infer_instance
  have hprob₂ : IsProbabilityMeasure s₂.law := by
    dsimp [s₂, Setting.law, dataLaw]; infer_instance
  intro hid
  have hsamp : s₁.sampling = s₂.sampling := by
    change StatLean.StatisticalLearning.sampleLaw s₁.law 0 =
      StatLean.StatisticalLearning.sampleLaw s₂.law 0
    rw [sampleLaw_zero_eq_dirac s₁.law, sampleLaw_zero_eq_dirac s₂.law]
  have hlaw_eq : s₁.law = s₂.law := hid s₁ ⟨rfl, hprob₁⟩ s₂ ⟨rfl, hprob₂⟩ hsamp
  have hfst : s₁.population = s₂.population := by
    have h1 := congrArg Measure.fst hlaw_eq
    have h1' : Measure.fst s₁.law = s₁.population := by
      change Measure.fst (s₁.population ⊗ₘ s₁.task) = s₁.population
      exact Measure.fst_compProd s₁.population s₁.task
    have h2' : Measure.fst s₂.law = s₂.population := by
      change Measure.fst (s₂.population ⊗ₘ s₂.task) = s₂.population
      exact Measure.fst_compProd s₂.population s₂.task
    rw [← h1', h1, h2']
  have hval := congrArg (fun μ : Measure Bool => μ {false}) hfst
  simp [s₁, s₂] at hval

/-- **Drop `0 < n` from `nseq_identifiable_population`**: at `n = 0`, distinct Dirac populations
`dirac false ≠ dirac true` yield identical 0-sample IID laws, directly refuting `Identifiable`. -/
theorem cm_identifiable_population_drop_n_pos :
    ¬ Pillars.Identifiable
      {s : Setting Bool Bool Bool Bool Bool 0 |
        Sampling.IID s.law s.sampling ∧
        Population.Probability s.population ∧ IsMarkovKernel s.task}
      (fun s => s.population) := by
  let s₁ : Setting Bool Bool Bool Bool Bool 0 :=
    { population := Measure.dirac false
      task := Kernel.deterministic id measurable_id
      sampling := StatLean.StatisticalLearning.sampleLaw
        (dataLaw (Measure.dirac false) (Kernel.deterministic id measurable_id)) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm 0
      loss := stdBoolZeroOneLoss }
  let s₂ : Setting Bool Bool Bool Bool Bool 0 :=
    { population := Measure.dirac true
      task := Kernel.deterministic id measurable_id
      sampling := StatLean.StatisticalLearning.sampleLaw
        (dataLaw (Measure.dirac true) (Kernel.deterministic id measurable_id)) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm 0
      loss := stdBoolZeroOneLoss }
  have hprob₁ : IsProbabilityMeasure s₁.law := by
    dsimp [s₁, Setting.law, dataLaw]; infer_instance
  have hprob₂ : IsProbabilityMeasure s₂.law := by
    dsimp [s₂, Setting.law, dataLaw]; infer_instance
  intro hid
  have hsamp : s₁.sampling = s₂.sampling := by
    change StatLean.StatisticalLearning.sampleLaw s₁.law 0 =
      StatLean.StatisticalLearning.sampleLaw s₂.law 0
    rw [sampleLaw_zero_eq_dirac s₁.law, sampleLaw_zero_eq_dirac s₂.law]
  have hpop_eq : s₁.population = s₂.population :=
    hid s₁ ⟨rfl, show IsProbabilityMeasure (Measure.dirac false) from inferInstance,
            by dsimp [s₁]; infer_instance⟩
        s₂ ⟨rfl, show IsProbabilityMeasure (Measure.dirac true) from inferInstance,
            by dsimp [s₂]; infer_instance⟩ hsamp
  have hval := congrArg (fun μ : Measure Bool => μ {false}) hpop_eq
  simp [s₁, s₂] at hval

/-- **Drop `0 < n` from `nseq_identifiable_task_of_uniform`**: at `n = 0`, two distinct
deterministic tasks on uniform `Bool` have identical 0-sample IID laws, refuting `Identifiable`. -/
theorem cm_identifiable_task_uniform_drop_n_pos :
    ¬ Pillars.Identifiable
      {s : Setting Bool Bool Bool Bool Bool 0 |
        Sampling.IID s.law s.sampling ∧
        Population.Uniform s.population ∧ IsMarkovKernel s.task}
      (fun s => s.task) := by
  let s₁ : Setting Bool Bool Bool Bool Bool 0 :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic (fun _ => false) measurable_const
      sampling := StatLean.StatisticalLearning.sampleLaw
        (dataLaw (uniformOn (Set.univ : Set Bool))
          (Kernel.deterministic (fun _ => false) measurable_const)) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm 0
      loss := stdBoolZeroOneLoss }
  let s₂ : Setting Bool Bool Bool Bool Bool 0 :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic (fun _ => true) measurable_const
      sampling := StatLean.StatisticalLearning.sampleLaw
        (dataLaw (uniformOn (Set.univ : Set Bool))
          (Kernel.deterministic (fun _ => true) measurable_const)) 0
      model := stdBoolModel
      algorithm := stdBoolAlgorithm 0
      loss := stdBoolZeroOneLoss }
  have hprob₁ : IsProbabilityMeasure s₁.law := by
    dsimp [s₁, Setting.law, dataLaw]; infer_instance
  have hprob₂ : IsProbabilityMeasure s₂.law := by
    dsimp [s₂, Setting.law, dataLaw]; infer_instance
  intro hid
  have hsamp : s₁.sampling = s₂.sampling := by
    change StatLean.StatisticalLearning.sampleLaw s₁.law 0 =
      StatLean.StatisticalLearning.sampleLaw s₂.law 0
    rw [sampleLaw_zero_eq_dirac s₁.law, sampleLaw_zero_eq_dirac s₂.law]
  have htask_eq : s₁.task = s₂.task :=
    hid s₁ ⟨rfl, rfl, by dsimp [s₁]; infer_instance⟩
        s₂ ⟨rfl, rfl, by dsimp [s₂]; infer_instance⟩ hsamp
  have hval := congrArg (fun κ : Kernel Bool Bool => κ false {false}) htask_eq
  simp [s₁, s₂, Kernel.deterministic_apply] at hval

/-- **Drop uniform deviation from `native_statBridge_excessRisk`**: keeping exact ERM (`η = 0`)
on a shifted 1-point dataset `D = [(false, 0)]` vs `P = dirac (true, 1)` with `ε = 0` yields
population excess risk `1 > 2 * 0 + 0`. -/
theorem cm_statBridge_excessRisk_drop_dev :
    ∃ (P : OpenTheory.Population (Bool × ℝ)) (D : OpenTheory.Dataset Bool ℝ 1)
      (F : Bool → Bool → ℝ) (loss : ℝ → ℝ → ℝ) (trained comparator : Bool) (η ε : ℝ),
      (∀ h, D.empiricalRisk (F trained) loss ≤ D.empiricalRisk (F h) loss + η) ∧
      ¬ (∀ h, |D.empiricalRisk (F h) loss - P.risk (supervisedLossClass F loss h)| ≤ ε) ∧
      ¬ (P.risk (supervisedLossClass F loss trained) -
          P.risk (supervisedLossClass F loss comparator) ≤ 2 * ε + η) := by
  let P : OpenTheory.Population (Bool × ℝ) :=
    { law := Measure.dirac (true, (1 : ℝ))
      probability := inferInstance }
  let D : OpenTheory.Dataset Bool ℝ 1 := fun _ => (false, (0 : ℝ))
  let F : Bool → Bool → ℝ := fun h _ => if h then 1 else 0
  let loss : ℝ → ℝ → ℝ := fun a b => (a - b) ^ 2
  have hrisk_f : P.risk (supervisedLossClass F loss false) = 1 := by
    unfold OpenTheory.Population.risk supervisedLossClass
    rw [integral_dirac]
    simp [F, loss]
  have hrisk_t : P.risk (supervisedLossClass F loss true) = 0 := by
    unfold OpenTheory.Population.risk supervisedLossClass
    rw [integral_dirac]
    simp [F, loss]
  have hemp_f : D.empiricalRisk (F false) loss = 0 := by
    simp [OpenTheory.Dataset.empiricalRisk, D, F, loss]
  have hemp_t : D.empiricalRisk (F true) loss = 1 := by
    simp [OpenTheory.Dataset.empiricalRisk, D, F, loss]
  refine ⟨P, D, F, loss, false, true, 0, 0, ?_, ?_, ?_⟩
  · intro h
    cases h <;> simp [hemp_f, hemp_t]
  · intro hdev
    have h0 := hdev false
    rw [hemp_f, hrisk_f] at h0
    norm_num at h0
  · rw [hrisk_f, hrisk_t]
    norm_num

/-- **Drop approximate ERM from `native_statBridge_excessRisk`**: keeping exact uniform deviation
`ε = 0` (`D = [(true, 1)]`, `P = dirac (true, 1)`) while picking a suboptimal `trained = false`
at `η = 0` gives population excess risk `1 > 2 * 0 + 0`. -/
theorem cm_statBridge_excessRisk_drop_erm :
    ∃ (P : OpenTheory.Population (Bool × ℝ)) (D : OpenTheory.Dataset Bool ℝ 1)
      (F : Bool → Bool → ℝ) (loss : ℝ → ℝ → ℝ) (trained comparator : Bool) (η ε : ℝ),
      (∀ h, |D.empiricalRisk (F h) loss - P.risk (supervisedLossClass F loss h)| ≤ ε) ∧
      ¬ (∀ h, D.empiricalRisk (F trained) loss ≤ D.empiricalRisk (F h) loss + η) ∧
      ¬ (P.risk (supervisedLossClass F loss trained) -
          P.risk (supervisedLossClass F loss comparator) ≤ 2 * ε + η) := by
  let P : OpenTheory.Population (Bool × ℝ) :=
    { law := Measure.dirac (true, (1 : ℝ))
      probability := inferInstance }
  let D : OpenTheory.Dataset Bool ℝ 1 := fun _ => (true, (1 : ℝ))
  let F : Bool → Bool → ℝ := fun h _ => if h then 1 else 0
  let loss : ℝ → ℝ → ℝ := fun a b => (a - b) ^ 2
  have hrisk_f : P.risk (supervisedLossClass F loss false) = 1 := by
    unfold OpenTheory.Population.risk supervisedLossClass
    rw [integral_dirac]
    simp [F, loss]
  have hrisk_t : P.risk (supervisedLossClass F loss true) = 0 := by
    unfold OpenTheory.Population.risk supervisedLossClass
    rw [integral_dirac]
    simp [F, loss]
  have hemp_f : D.empiricalRisk (F false) loss = 1 := by
    simp [OpenTheory.Dataset.empiricalRisk, D, F, loss]
  have hemp_t : D.empiricalRisk (F true) loss = 0 := by
    simp [OpenTheory.Dataset.empiricalRisk, D, F, loss]
  refine ⟨P, D, F, loss, false, true, 0, 0, ?_, ?_, ?_⟩
  · intro h
    cases h <;> simp [hemp_f, hemp_t, hrisk_f, hrisk_t]
  · intro herm
    have h0 := herm true
    rw [hemp_f, hemp_t] at h0
    norm_num at h0
  · rw [hrisk_f, hrisk_t]
    norm_num

/-- **Drop `LipschitzWith` from `native_lipschitz_implies_continuous`**: the point indicator
`Set.indicator {0} 1 : ℝ → ℝ` fails `Continuous`. -/
theorem cm_lipschitz_continuous_drop_lip :
    ∃ (f : ℝ → ℝ), (∀ K : ℝ≥0, ¬ LipschitzWith K f) ∧ ¬ Continuous f := by
  let g : ℝ → ℝ := Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ))
  have hnot : ¬ Continuous g := by
    intro hcont
    have hopen : IsOpen (g ⁻¹' Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi.preimage hcont
    have hpre : g ⁻¹' Set.Ioi (1 / 2 : ℝ) = {0} := by
      ext x
      by_cases hx : x = 0
      · subst hx
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, g, Set.indicator_singleton]
        norm_num
      · simp [g, hx]
    rw [hpre] at hopen
    have hnhds : ({0} : Set ℝ) ∈ nhds (0 : ℝ) := hopen.mem_nhds rfl
    rw [Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε, hball⟩
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hzero : ε / 2 = 0 := by simpa using hball hmem
    linarith
  exact ⟨g, fun _ hL => hnot hL.continuous, hnot⟩

/-- **Drop `Objective.ZeroOne` from `nseq_zeroOne_bounded01`**: constant loss `2` on `Bool`
violates `Objective.Bounded01`. -/
theorem cm_zeroOne_bounded01_drop_zeroOne :
    ∃ (loss : Bool → Bool → ℝ), ¬ Objective.ZeroOne loss ∧ ¬ Objective.Bounded01 loss := by
  refine ⟨fun _ _ => 2, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h false) false
    simp at h0
  · intro h
    have h0 := (h false false).2
    norm_num at h0

/-- **Drop `Objective.Bounded01` from `nseq_bounded01_nonneg`**: constant loss `-1` on `Bool`
violates `Objective.Nonneg`. -/
theorem cm_bounded01_nonneg_drop_bounded01 :
    ∃ (loss : Bool → Bool → ℝ), ¬ Objective.Bounded01 loss ∧ ¬ Objective.Nonneg loss := by
  refine ⟨fun _ _ => -1, ?_, ?_⟩
  · intro h
    have h0 := (h false false).1
    norm_num at h0
  · intro h
    have h0 := h false false
    norm_num at h0

/-! ## 3. Coupled Stability, Softmax Calibration, Modular Arithmetic & Optimizers -/

/-- **Drop `softmaxCELoss z y < Real.log 2` from `native_softmaxCE_controls_margin`**: uniform
logits `z = 0` on `Bool` have `softmaxCELoss z false = Real.log 2`, `softmaxProb z false = 1 / 2`,
and zero logit margin (`z true = z false`), refuting strict margin certification. -/
theorem cm_softmaxCE_margin_drop_lt_log2 :
    ∃ (z : Bool → ℝ) (y : Bool),
      ¬ (CoupledStabilityAndRobustness.softmaxCELoss z y < Real.log 2) ∧
      ¬ ((1 / 2 : ℝ) < CoupledStabilityAndRobustness.softmaxProb z y ∧
        (∀ c : Bool, c ≠ y → z c < z y) ∧
        CoupledStabilityAndRobustness.strictZeroOneLoss z y = 0) := by
  refine ⟨fun _ => 0, false, ?_, ?_⟩
  · unfold CoupledStabilityAndRobustness.softmaxCELoss
    simp
  · intro h
    have hlt := h.2.1 true (by decide)
    exact lt_irrefl _ hlt

/-- **Drop `3 ≤ p` from `nseq_relabel_not_identifiable_perm`**: at `p = 2`, the only two
permutations on `ZMod 2` (`1` and `Equiv.swap 0 1`) induce distinct `relabelTarget` functions
(`relabelTarget 1 (0, 0) = 0 ≠ 1 = relabelTarget (swap 0 1) (0, 0)`). -/
theorem cm_relabel_not_identifiable_perm_drop_ge3 :
    ∃ (p : ℕ) (_ : NeZero p),
      ¬ (3 ≤ p) ∧
      ¬ (∃ π₁ π₂ : Equiv.Perm (ZMod p), π₁ ≠ π₂ ∧
        Assumptions.Instances.RelabelledModularAddition.relabelTarget π₁ =
          Assumptions.Instances.RelabelledModularAddition.relabelTarget π₂) := by
  refine ⟨2, inferInstance, by omega, ?_⟩
  rintro ⟨π₁, π₂, hne, heq⟩
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcase : ∀ π : Equiv.Perm (ZMod 2), π = 1 ∨ π = Equiv.swap (0 : ZMod 2) 1 := by
    intro π
    by_cases h0 : π 0 = 0
    · left
      ext x
      fin_cases x
      · exact h0
      · have h1 : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
        change π 1 = 1
        rcases hz2 (π 1) with h | h
        · exact absurd h h1
        · exact h
    · right
      have h0' : π 0 = 1 := by
        rcases hz2 (π 0) with h | h
        · exact absurd h h0
        · exact h
      ext x
      fin_cases x
      · change π 0 = (Equiv.swap (0 : ZMod 2) 1) 0
        rw [h0', Equiv.swap_apply_left]
      · have h1 : π 1 ≠ 1 := fun h => absurd (π.injective (h.trans h0'.symm)) (by decide)
        have h1' : π 1 = 0 := by
          rcases hz2 (π 1) with h | h
          · exact h
          · exact absurd h h1
        change π 1 = (Equiv.swap (0 : ZMod 2) 1) 1
        rw [h1', Equiv.swap_apply_right]
  have hval := congrFun heq (0, 0)
  have h1_00 : Assumptions.Instances.RelabelledModularAddition.relabelTarget
      (1 : Equiv.Perm (ZMod 2)) (0, 0) = 0 := by
    unfold Assumptions.Instances.RelabelledModularAddition.relabelTarget
    decide
  have hsw_00 : Assumptions.Instances.RelabelledModularAddition.relabelTarget
      (Equiv.swap (0 : ZMod 2) 1) (0, 0) = 1 := by
    unfold Assumptions.Instances.RelabelledModularAddition.relabelTarget
    simp only [Equiv.symm_swap, Equiv.swap_apply_left]
    decide
  rcases hcase π₁ with rfl | rfl <;> rcases hcase π₂ with rfl | rfl
  · exact hne rfl
  · rw [h1_00, hsw_00] at hval; exact absurd hval (by decide)
  · rw [hsw_00, h1_00] at hval; exact absurd hval (by decide)
  · exact hne rfl

/-- **Drop `¬ q ∣ p` from `nseq_folded_aperiodic`**: for `p = 6, q = 3` (`3 ∣ 6`), the nonzero
shift `d = 3 : ZMod 6` satisfies `∀ s, foldMod 6 3 (s + 3) = foldMod 6 3 s`, refuting the
aperiodicity equivalence `∀ d, (∀ s, foldMod p q (s + d) = foldMod p q s) ↔ d = 0`. -/
theorem cm_folded_aperiodic_drop_not_dvd :
    ∃ (p q : ℕ) (_ : NeZero p) (_ : NeZero q),
      q ∣ p ∧
      ¬ (∀ d : ZMod p,
          (∀ s : ZMod p, Assumptions.Instances.FoldedModularAddition.foldMod p q (s + d) =
            Assumptions.Instances.FoldedModularAddition.foldMod p q s) ↔ d = 0) := by
  refine ⟨6, 3, inferInstance, inferInstance, by decide, ?_⟩
  intro haper
  have hshift : ∀ s : ZMod 6,
      Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (s + (3 : ZMod 6)) =
        Assumptions.Instances.FoldedModularAddition.foldMod 6 3 s := by
    intro s
    fin_cases s <;> decide
  have hzero : (3 : ZMod 6) = 0 := (haper (3 : ZMod 6)).mp hshift
  exact absurd hzero (by decide)

/-- **Drop `weightDecay = 0` from `nseq_adamW_zero_wd_eq_adam`**: with `weightDecay = 1`,
`learningRate = 1`, `grad = 0`, and parameter `1`, `adamWStep` decays the parameter to `0`
whereas `adamStep` leaves it at `1`. -/
theorem cm_adamW_eq_adam_drop_wd_zero :
    ∃ (grad : ℕ → Unit → TorchLean.Tensor ℝ [1] → TorchLean.Tensor ℝ [1])
      (t : ℕ) (d : Unit) (u : AdamWState [1]),
      u.optimizerState.weightDecay ≠ 0 ∧
      (adamWStep grad t d u).parameters ≠
        (adamStep grad t d
          ⟨{ learningRate := u.optimizerState.learningRate
             beta1 := u.optimizerState.beta1
             beta2 := u.optimizerState.beta2
             epsilon := u.optimizerState.epsilon
             firstMoment := u.optimizerState.firstMoment
             secondMoment := u.optimizerState.secondMoment
             stepCount := u.optimizerState.stepCount }, u.parameters⟩).parameters := by
  let p0 : TorchLean.Tensor ℝ [1] := TorchLean.Tensor.full [1] (1 : ℝ)
  let grad : ℕ → Unit → TorchLean.Tensor ℝ [1] → TorchLean.Tensor ℝ [1] := fun _ _ _ => 0
  let u : AdamWState [1] :=
    ⟨{ learningRate := 1
       weightDecay := 1
       beta1 := 0
       beta2 := 0
       epsilon := 1
       firstMoment := 0
       secondMoment := 0
       stepCount := 0 }, p0⟩
  refine ⟨grad, 0, (), u, by simp [u], ?_⟩
  intro heq
  let coord : Fin 1 × PUnit := (⟨0, by omega⟩, PUnit.unit)
  have h0 := congrArg (fun t : TorchLean.Tensor ℝ [1] => t coord) heq
  simp only [adamWStep, adamStep, Optim.AdamW.update, Optim.Adam.update,
    TorchLean.Tensor.subSpec, TorchLean.Tensor.scaleSpec, TorchLean.Tensor.map,
    TorchLean.Tensor.addSpec, TorchLean.Tensor.mulSpec, u, p0, grad] at h0
  norm_num at h0

/-- **Drop `b₁ = 0` from `native_grammar_mlp_posHom`**: a 1-hidden-unit MLP with `w₁ = 0, b₁ = 1,
w₂ = 1, b₂ = 0` outputs `1 ≠ 0` at input `0`, violating positive homogeneity `f (2 • 0) = 2 • f 0`. -/
theorem cm_grammar_mlp_posHom_drop_bias_zero :
    ∃ (w₁ : TorchLean.Tensor ℝ [1, 1]) (b₁ : TorchLean.Tensor ℝ [1])
      (w₂ : TorchLean.Tensor ℝ [1, 1]) (b₂ : TorchLean.Tensor ℝ [1]),
      b₁ ≠ 0 ∧ b₂ = 0 ∧
      ¬ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous
        ((OpenTheory.Grammar.Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) := by
  let w₁ : TorchLean.Tensor ℝ [1, 1] := 0
  let b₁ : TorchLean.Tensor ℝ [1] := TorchLean.Tensor.full [1] (1 : ℝ)
  let w₂ : TorchLean.Tensor ℝ [1, 1] := TorchLean.Tensor.full [1, 1] (1 : ℝ)
  let b₂ : TorchLean.Tensor ℝ [1] := 0
  let coord : Fin 1 × PUnit := (⟨0, by omega⟩, PUnit.unit)
  refine ⟨w₁, b₁, w₂, b₂, ?_, rfl, ?_⟩
  · intro h
    have h0 := congrArg (fun t : TorchLean.Tensor ℝ [1] => t coord) h
    simp [b₁] at h0
  · intro hhom
    have h2 := hhom 2 (0 : TorchLean.Tensor ℝ [1]) (by norm_num)
    have hval := congrArg (fun t : TorchLean.Tensor ℝ [1] => t coord) h2
    have hsmul0 : ((2 : ℝ) • (0 : TorchLean.Tensor ℝ [1])) = 0 := smul_zero (2 : ℝ)
    rw [hsmul0] at hval
    have hf0 : ((OpenTheory.Grammar.Zoo.mlp 1 1 1).apply
        (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : TorchLean.Tensor ℝ [1]) coord = 1 := by
      change (Torch.MLP.forward ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ (0 : TorchLean.Tensor ℝ [1])) coord = 1
      simp [Torch.MLP.forward, Spec.linearSpec, Activation.reluSpec, TorchLean.Tensor.addSpec,
        TorchLean.Tensor.matVecMulSpec, List.finRange_succ, Spec.get2, Spec.get,
        TorchLean.Tensor.getScalar, TorchLean.Tensor.item, TorchLean.Tensor.unstack,
        TorchLean.Tensor.map, TorchLean.Tensor.map2Spec, TorchLean.Tensor.full,
        w₁, b₁, w₂, b₂, coord]
    have hsmul_apply :
        (((2 : ℝ) • ((OpenTheory.Grammar.Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : TorchLean.Tensor ℝ [1])) coord) =
        2 * (((OpenTheory.Grammar.Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : TorchLean.Tensor ℝ [1]) coord) := rfl
    rw [hsmul_apply, hf0] at hval
    norm_num at hval

/-- **Drop `b₂ = 0` from `native_grammar_mlp_posHom`**: a 1-hidden-unit MLP with `w₁ = 0, b₁ = 0,
w₂ = 0, b₂ = 1` outputs `1 ≠ 0` at input `0`, violating positive homogeneity `f (2 • 0) = 2 • f 0`. -/
theorem cm_grammar_mlp_posHom_drop_bias2 :
    ∃ (w₁ : TorchLean.Tensor ℝ [1, 1]) (b₁ : TorchLean.Tensor ℝ [1])
      (w₂ : TorchLean.Tensor ℝ [1, 1]) (b₂ : TorchLean.Tensor ℝ [1]),
      b₁ = 0 ∧ b₂ ≠ 0 ∧
      ¬ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous
        ((OpenTheory.Grammar.Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) := by
  let w₁ : TorchLean.Tensor ℝ [1, 1] := 0
  let b₁ : TorchLean.Tensor ℝ [1] := 0
  let w₂ : TorchLean.Tensor ℝ [1, 1] := 0
  let b₂ : TorchLean.Tensor ℝ [1] := TorchLean.Tensor.full [1] (1 : ℝ)
  let coord : Fin 1 × PUnit := (⟨0, by omega⟩, PUnit.unit)
  refine ⟨w₁, b₁, w₂, b₂, rfl, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun t : TorchLean.Tensor ℝ [1] => t coord) h
    simp [b₂] at h0
  · intro hhom
    have h2 := hhom 2 (0 : TorchLean.Tensor ℝ [1]) (by norm_num)
    have hval := congrArg (fun t : TorchLean.Tensor ℝ [1] => t coord) h2
    have hsmul0 : ((2 : ℝ) • (0 : TorchLean.Tensor ℝ [1])) = 0 := smul_zero (2 : ℝ)
    rw [hsmul0] at hval
    have hf0 : ((OpenTheory.Grammar.Zoo.mlp 1 1 1).apply
        (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : TorchLean.Tensor ℝ [1]) coord = 1 := by
      change (Torch.MLP.forward ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ (0 : TorchLean.Tensor ℝ [1])) coord = 1
      simp [Torch.MLP.forward, Spec.linearSpec, Activation.reluSpec, TorchLean.Tensor.addSpec,
        TorchLean.Tensor.matVecMulSpec, List.finRange_succ, Spec.get2, Spec.get,
        TorchLean.Tensor.getScalar, TorchLean.Tensor.item, TorchLean.Tensor.unstack,
        TorchLean.Tensor.map, TorchLean.Tensor.map2Spec, TorchLean.Tensor.full,
        w₁, b₁, w₂, b₂, coord]
    have hsmul_apply :
        (((2 : ℝ) • ((OpenTheory.Grammar.Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : TorchLean.Tensor ℝ [1])) coord) =
        2 * (((OpenTheory.Grammar.Zoo.mlp 1 1 1).apply
          (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) (0 : TorchLean.Tensor ℝ [1]) coord) := rfl
    rw [hsmul_apply, hf0] at hval
    norm_num at hval

/-! ## 4. Feature Learning, Sequence/ICL, SOTA Architectures & DRO -/

/-- **Drop `p.totalDegree < S.card` from `native_r2_mvPolynomial_lt_parity_lb`**: for `d = 1`,
`S = {0}`, and `p = MvPolynomial.X 0` (`totalDegree = 1 = S.card`), `eval (embedBool x) p =
walshChar S x` identically, giving `popMSE = 0 < 1`. -/
theorem cm_mvPolynomial_parity_drop_deg_lt :
    ∃ (S : Finset (Fin 1)) (p : MvPolynomial (Fin 1) ℝ),
      ¬ (p.totalDegree < S.card) ∧
      ¬ (SparseParityFeatureLearning.popMSE
          (fun x => MvPolynomial.eval (SparseParityFeatureLearning.embedBool x) p)
          (SparseParityFeatureLearning.walshChar S) =
        SparseParityFeatureLearning.cubeExpect
          (fun x => (MvPolynomial.eval (SparseParityFeatureLearning.embedBool x) p) ^ 2) + 1 ∧
        1 ≤ SparseParityFeatureLearning.popMSE
          (fun x => MvPolynomial.eval (SparseParityFeatureLearning.embedBool x) p)
          (SparseParityFeatureLearning.walshChar S)) := by
  let S : Finset (Fin 1) := {0}
  let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  refine ⟨S, p, ?_, ?_⟩
  · simp [S, p, MvPolynomial.totalDegree_X]
  · intro h
    have hle := h.2
    have hzero : SparseParityFeatureLearning.popMSE
        (fun x => MvPolynomial.eval (SparseParityFeatureLearning.embedBool x) p)
        (SparseParityFeatureLearning.walshChar S) = 0 := by
      unfold SparseParityFeatureLearning.popMSE SparseParityFeatureLearning.cubeExpect
      have hpt : ∀ x : Fin 1 → ZMod 2,
          (MvPolynomial.eval (SparseParityFeatureLearning.embedBool x) p -
            SparseParityFeatureLearning.walshChar S x) ^ 2 = 0 := by
        intro x
        simp [p, S, SparseParityFeatureLearning.walshChar, SparseParityFeatureLearning.embedBool]
      simp [hpt]
    rw [hzero] at hle
    norm_num at hle

/-- **Drop `∀ u ∈ U, (K u).totalDegree < S.card` from `native_r2_degree_lt_kernel_parity_lb`**:
with `d = 1, S = {0}, U = {()}, c () = 1, K () = MvPolynomial.X 0`, `popMSE = 0 < 1`. -/
theorem cm_degree_kernel_parity_drop_deg_lt :
    ∃ (S : Finset (Fin 1)) (U : Finset Unit) (c : Unit → ℝ)
      (K : Unit → MvPolynomial (Fin 1) ℝ),
      ¬ (∀ u ∈ U, (K u).totalDegree < S.card) ∧
      ¬ (1 ≤ SparseParityFeatureLearning.popMSE
          (fun x => ∑ u ∈ U, c u * MvPolynomial.eval (SparseParityFeatureLearning.embedBool x) (K u))
          (SparseParityFeatureLearning.walshChar S)) := by
  let S : Finset (Fin 1) := {0}
  let U : Finset Unit := {()}
  let c : Unit → ℝ := fun _ => 1
  let K : Unit → MvPolynomial (Fin 1) ℝ := fun _ => MvPolynomial.X 0
  refine ⟨S, U, c, K, ?_, ?_⟩
  · intro h
    have h0 := h () (Finset.mem_singleton_self ())
    simp [S, K, MvPolynomial.totalDegree_X] at h0
  · have hzero : SparseParityFeatureLearning.popMSE
        (fun x => ∑ u ∈ U, c u * MvPolynomial.eval (SparseParityFeatureLearning.embedBool x) (K u))
        (SparseParityFeatureLearning.walshChar S) = 0 := by
      unfold SparseParityFeatureLearning.popMSE SparseParityFeatureLearning.cubeExpect
      have hpt : ∀ x : Fin 1 → ZMod 2,
          ((∑ u ∈ U, c u * MvPolynomial.eval (SparseParityFeatureLearning.embedBool x) (K u)) -
            SparseParityFeatureLearning.walshChar S x) ^ 2 = 0 := by
        intro x
        simp [U, c, K, S, SparseParityFeatureLearning.walshChar,
          SparseParityFeatureLearning.embedBool]
      simp [hpt]
    rw [hzero]
    norm_num

/-- **Drop `t.val < s.val` from `native_r3_twoLayerAttn_strictly_causal`**: at `L = 1, t = s = 0`,
`causalMaskRow 0 0 = true` so `iclRowWeights` puts weight `1 ≠ 0` on position `0`. -/
theorem cm_twoLayerAttn_causal_drop_lt :
    ∃ (θ : SequenceArchSeparation.TwoLayerCausalAttention 1 1 1 1)
      (seq : Fin 1 → Fin 1) (t s : Fin 1),
      ¬ (t.val < s.val) ∧
      ¬ (InContextRetrieval.iclRowWeights (SequenceArchSeparation.layer1Score θ seq t)
          (SequenceArchSeparation.causalMaskRow t) s = 0 ∧
        InContextRetrieval.iclRowWeights (SequenceArchSeparation.layer2Score θ seq t)
          (SequenceArchSeparation.causalMaskRow t) s = 0) := by
  let θ : SequenceArchSeparation.TwoLayerCausalAttention 1 1 1 1 :=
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
  have hw : InContextRetrieval.iclRowWeights (SequenceArchSeparation.layer1Score θ (fun _ => 0) 0)
      (SequenceArchSeparation.causalMaskRow (0 : Fin 1)) 0 = 1 := by
    have hsum := Attention.weights_sum_one
      (InContextRetrieval.scoreTensor (SequenceArchSeparation.layer1Score θ (fun _ => 0) 0))
      (InContextRetrieval.maskTensor (SequenceArchSeparation.causalMaskRow (0 : Fin 1)))
      ⟨0, by simp [InContextRetrieval.getScalar_maskTensor, SequenceArchSeparation.causalMaskRow]⟩
    simpa [InContextRetrieval.iclRowWeights, Fin.sum_univ_one] using hsum
  rw [hw] at h1
  norm_num at h1

/-- Concrete 1D centered Rademacher (`{±1}`, kurtosis `κ₄ = 1 ≠ 3`, `σ² = 0`) `IsotropicICLMeasure`. -/
private abbrev rademacher1DRegime : ICLLinearAttentionGD.ICLRegime where
  d := 1
  N := 1
  κ₄ := 1
  σ₂ := 0
  hd := le_rfl
  hN := le_rfl
  hκ := le_rfl
  hσ := le_rfl

private def radSignMeasure : Measure (Fin 1 → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ => (1 : ℝ)) +
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ => (-1 : ℝ))

private lemma radSignMeasure_prob : IsProbabilityMeasure radSignMeasure := by
  constructor
  simp only [radSignMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma half_ne_top : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)

private lemma integrable_radSignMeasure (f : (Fin 1 → ℝ) → ℝ) :
    Integrable f radSignMeasure :=
  Integrable.add_measure
    ((integrable_dirac enorm_lt_top).smul_measure half_ne_top)
    ((integrable_dirac enorm_lt_top).smul_measure half_ne_top)

private lemma integral_radSignMeasure (f : (Fin 1 → ℝ) → ℝ) :
    ∫ x, f x ∂radSignMeasure = (f (fun _ => 1) + f (fun _ => -1)) / 2 := by
  have h1 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ : Fin 1 => (1 : ℝ))) :=
    (integrable_dirac enorm_lt_top).smul_measure half_ne_top
  have h2 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ : Fin 1 => (-1 : ℝ))) :=
    (integrable_dirac enorm_lt_top).smul_measure half_ne_top
  rw [radSignMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def radMat1DMeasure : Measure (Fin 1 → Fin 1 → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ _ => (1 : ℝ)) +
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ _ => (-1 : ℝ))

private lemma radMat1DMeasure_prob : IsProbabilityMeasure radMat1DMeasure := by
  constructor
  simp only [radMat1DMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma integrable_radMat1DMeasure (f : (Fin 1 → Fin 1 → ℝ) → ℝ) :
    Integrable f radMat1DMeasure :=
  Integrable.add_measure
    ((integrable_dirac enorm_lt_top).smul_measure half_ne_top)
    ((integrable_dirac enorm_lt_top).smul_measure half_ne_top)

private lemma integral_radMat1DMeasure (f : (Fin 1 → Fin 1 → ℝ) → ℝ) :
    ∫ X, f X ∂radMat1DMeasure = (f (fun _ _ => 1) + f (fun _ _ => -1)) / 2 := by
  have h1 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ _ : Fin 1 => (1 : ℝ))) :=
    (integrable_dirac enorm_lt_top).smul_measure half_ne_top
  have h2 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (fun _ _ : Fin 1 => (-1 : ℝ))) :=
    (integrable_dirac enorm_lt_top).smul_measure half_ne_top
  rw [radMat1DMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def rademacher1DICLMeasure :
    ICLLinearAttentionGD.IsotropicICLMeasure rademacher1DRegime where
  μ_w := radSignMeasure
  μ_X := radMat1DMeasure
  μ_ξ := Measure.dirac 0
  μ_q := radSignMeasure
  prob_w := radSignMeasure_prob
  prob_X := radMat1DMeasure_prob
  prob_ξ := inferInstance
  prob_q := radSignMeasure_prob
  int_w1 := fun _ => integrable_radSignMeasure _
  int_w2 := fun _ _ => integrable_radSignMeasure _
  int_q2 := fun _ _ => integrable_radSignMeasure _
  int_ξ1 := fun _ => integrable_dirac enorm_lt_top
  int_ξ2 := fun _ _ => integrable_dirac enorm_lt_top
  int_X1 := fun _ _ => integrable_radMat1DMeasure _
  int_X2 := fun _ _ _ => integrable_radMat1DMeasure _
  int_X3 := fun _ _ _ _ _ => integrable_radMat1DMeasure _
  int_X4 := fun _ _ _ _ _ _ => integrable_radMat1DMeasure _
  cov_w := fun c₁ c₂ => by
    fin_cases c₁; fin_cases c₂
    change ∫ x, x 0 * x 0 ∂radSignMeasure = 1
    rw [integral_radSignMeasure]; norm_num
  cov_q := fun a₁ a₂ => by
    fin_cases a₁; fin_cases a₂
    change ∫ x, x 0 * x 0 ∂radSignMeasure = 1
    rw [integral_radSignMeasure]; norm_num
  mean_ξ := fun i => by fin_cases i; simp [integral_dirac]
  cov_ξ := fun i₁ i₂ => by fin_cases i₁; fin_cases i₂; rw [integral_dirac]; simp [rademacher1DRegime]
  cov_X := fun i b₁ b₂ => by
    fin_cases i; fin_cases b₁; fin_cases b₂
    change ∫ X, X 0 0 * X 0 0 ∂radMat1DMeasure = 1
    rw [integral_radMat1DMeasure]; norm_num
  fourth_X := fun i j b₁ b₂ => by
    fin_cases i; fin_cases j; fin_cases b₁; fin_cases b₂
    dsimp only [rademacher1DRegime]
    simp only [↓reduceIte, Fin.sum_univ_one]
    rw [integral_radMat1DMeasure]
    norm_num

/-- **Drop `R.κ₄ = 3` from `native_r3_iclPopMSE_gaussian_min`**: for centered 1D Rademacher
`IsotropicICLMeasure` (`d = 1, N = 1, κ₄ = 1 ≠ 3, σ² = 0`), `R.WStar = (1 / 1) • 1 = 1` whereas
the Gaussian formula gives `(1 / 3) • 1 ≠ 1`. -/
theorem cm_iclPopMSE_gaussian_drop_kurtosis :
    ∃ (R : ICLLinearAttentionGD.ICLRegime) (M : ICLLinearAttentionGD.IsotropicICLMeasure R),
      R.κ₄ ≠ 3 ∧
      ¬ (R.WStar = (((R.N : ℝ) / ((R.N : ℝ) + (R.d : ℝ) + 1 + R.σ₂)) •
          (1 : Matrix (Fin R.d) (Fin R.d) ℝ)) ∧
        ICLLinearAttentionGD.iclPopMSE M R.WStar =
          (R.d : ℝ) * ((R.d : ℝ) + 1 + R.σ₂) / ((R.N : ℝ) + (R.d : ℝ) + 1 + R.σ₂)) := by
  refine ⟨rademacher1DRegime, rademacher1DICLMeasure, by norm_num [rademacher1DRegime], ?_⟩
  intro h
  have h00 := congrFun (congrFun h.1 ⟨0, by decide⟩) ⟨0, by decide⟩
  simp only [ICLLinearAttentionGD.ICLRegime.WStar, ICLLinearAttentionGD.ICLRegime.alphaStar,
    rademacher1DRegime, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

/-- **Drop `4 ≤ p` from `nseq_sota_circularConv_cannot_relabel`**: at `p = 2` (`¬ 4 ≤ 2`),
BOTH permutations on `ZMod 2` (`1` and `Equiv.swap 0 1`) are solved with strict argmax margin by
an explicit `CircularConvNet 2` (filter `oneHot 0` for `1`, filter `oneHot 1` for `swap 0 1`). -/
theorem cm_circularConv_relabel_drop_ge4 :
    ∃ (p : ℕ) (_ : NeZero p),
      ¬ (4 ≤ p) ∧
      ¬ (∃ π : Equiv.Perm (ZMod p),
        ∀ θ : ModArithSOTAArchs.CircularConvNet p,
          ¬ (∀ a b c : ZMod p,
            c ≠ Assumptions.Instances.RelabelledModularAddition.relabelTarget π (a, b) →
            ModArithSOTAArchs.circConvNetLogits θ (a, b) c <
              ModArithSOTAArchs.circConvNetLogits θ (a, b)
                (Assumptions.Instances.RelabelledModularAddition.relabelTarget π (a, b)))) := by
  refine ⟨2, inferInstance, by omega, ?_⟩
  rintro ⟨π, hno⟩
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases h0 : π 0 = 0
  · have hπ : π = 1 := by
      ext x; fin_cases x
      · exact h0
      · have h1 : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
        change π 1 = 1
        rcases hz2 (π 1) with h | h
        · exact absurd h h1
        · exact h
    subst hπ
    apply hno (ModArithSOTAArchs.canonicalConvNet 2)
    intro a b c hc
    rw [ModArithSOTAArchs.circularConvNet_exact_task1, ModArithSOTAArchs.circularConvNet_exact_task1]
    have hrel : Assumptions.Instances.RelabelledModularAddition.relabelTarget
        (1 : Equiv.Perm (ZMod 2)) (a, b) =
        Assumptions.Instances.FoldedModularAddition.addMod 2 (a, b) := rfl
    rw [hrel] at hc ⊢
    simp [hc]
  · have hπ : π = Equiv.swap (0 : ZMod 2) 1 := by
      have h0' : π 0 = 1 := by
        rcases hz2 (π 0) with h | h
        · exact absurd h h0
        · exact h
      ext x; fin_cases x
      · change π 0 = (Equiv.swap (0 : ZMod 2) 1) 0
        rw [h0', Equiv.swap_apply_left]
      · have h1 : π 1 ≠ 1 := fun h => absurd (π.injective (h.trans h0'.symm)) (by decide)
        have h1' : π 1 = 0 := by
          rcases hz2 (π 1) with h | h
          · exact h
          · exact absurd h h1
        change π 1 = (Equiv.swap (0 : ZMod 2) 1) 1
        rw [h1', Equiv.swap_apply_right]
    subst hπ
    let θ_sw : ModArithSOTAArchs.CircularConvNet 2 :=
      { filter := RelabelledModAddNeural.oneHot (1 : ZMod 2) }
    have hsw_eq : ∀ a b : ZMod 2,
        Assumptions.Instances.RelabelledModularAddition.relabelTarget
          (Equiv.swap (0 : ZMod 2) 1) (a, b) = a + b + 1 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [Assumptions.Instances.RelabelledModularAddition.relabelTarget] <;> decide
    apply hno θ_sw
    intro a b c hc
    rw [hsw_eq] at hc ⊢
    rw [ModArithSOTAArchs.circConvNetLogits_eq, ModArithSOTAArchs.circConvNetLogits_eq]
    have hsub1 : (a + b + 1) - (a + b) = (1 : ZMod 2) := by ring
    have hsubc : c - (a + b) ≠ (1 : ZMod 2) := by
      intro heq
      apply hc
      calc c = (c - (a + b)) + (a + b) := by ring
        _ = 1 + (a + b) := by rw [heq]
        _ = a + b + 1 := by ring
    simp [θ_sw, RelabelledModAddNeural.oneHot, hsub1, hsubc]

/-- **Drop `2 ≤ K` from `native_r5_multiDist_erm_vs_dro_sep`**: at `K = 1` (`¬ 2 ≤ 1`),
worst-group risk equals uniform-average risk, so strict ERM-vs-DRO separation fails. -/
theorem cm_multiDist_erm_vs_dro_drop_ge2 :
    ∃ (K : ℕ) (_ : NeZero K),
      ¬ (2 ≤ K) ∧
      ¬ ((∀ g : Fin K, IsProbabilityMeasure
            ((GenerativeModelingTheory.factorKSepContext K).populations g)) ∧
         (∀ g : Fin K, IsMarkovKernel
            ((GenerativeModelingTheory.factorKSepContext K).tasks g)) ∧
         (GenerativeModelingTheory.factorKSepContext K).worstGroupEnnRisk false =
           (Fintype.card (Fin K) : ℝ≥0∞) *
             GenerativeModelingTheory.uniformAvgEnnRisk
               (GenerativeModelingTheory.factorKSepContext K) false ∧
         GenerativeModelingTheory.uniformAvgEnnRisk
           (GenerativeModelingTheory.factorKSepContext K) false <
           GenerativeModelingTheory.uniformAvgEnnRisk
             (GenerativeModelingTheory.factorKSepContext K) true ∧
         (GenerativeModelingTheory.factorKSepContext K).worstGroupEnnRisk true <
           (GenerativeModelingTheory.factorKSepContext K).worstGroupEnnRisk false) := by
  refine ⟨1, inferInstance, by omega, ?_⟩
  intro h
  have h1 := h.2.2.2.1
  have h2 := h.2.2.2.2
  have havg_eq_worst : ∀ θ : Bool,
      GenerativeModelingTheory.uniformAvgEnnRisk
        (GenerativeModelingTheory.factorKSepContext 1) θ =
      (GenerativeModelingTheory.factorKSepContext 1).worstGroupEnnRisk θ := by
    intro θ
    unfold GenerativeModelingTheory.uniformAvgEnnRisk MultiDistContext.worstGroupEnnRisk
    simp
  rw [havg_eq_worst false, havg_eq_worst true] at h1
  exact lt_asymm h1 h2

/-! ## 5. Training Dynamics & Optimization -/

/-- **Drop local quadratic upper bound from `native_localSharpness_descent`**: on `L : ℝ → ℝ`
with `L 0 = 0` and `L (-1) = 10` at `u = 0, g = 1, η = 1, S_loc = 1`, `stepProgress = 1 / 2`
while `L (-1) = 10 > -1 / 2`. -/
theorem cm_localSharpness_descent_drop_quad :
    ∃ (L : ℝ → ℝ) (u g η S_loc : ℝ),
      ¬ (L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2 * η ^ 2 * ‖g‖ ^ 2) ∧
      ¬ (L (u - η • g) ≤ L u - LocalSharpnessDescent.stepProgress η S_loc (‖g‖ ^ 2)) := by
  let L : ℝ → ℝ := fun x => if x = 0 then 0 else 10
  refine ⟨L, 0, 1, 1, 1, ?_, ?_⟩
  · simp [L]; norm_num
  · unfold LocalSharpnessDescent.stepProgress; simp [L]; norm_num

/-- **Drop anisotropic quadratic upper bound from `native_precond_anisotropic_descent`**:
on `L : Parameters 1 → ℝ` with `L 0 = 0` and `L u = 10` for `u ≠ 0` at `u = 0, g = ![1],
η = ![1], S = ![1]`, `coordProgress = 1 / 2` while `L (step) = 10 > -1 / 2`. -/
theorem cm_precond_anisotropic_drop_quad :
    ∃ (L : Parameters 1 → ℝ) (u g : Parameters 1) (η S : Fin 1 → ℝ),
      ¬ (L (PreconditionedDescent.preconditionedStep η u g) ≤
          L u - ∑ i : Fin 1, η i * g.ofLp i ^ 2 +
            (1 / 2) * ∑ i : Fin 1, S i * η i ^ 2 * g.ofLp i ^ 2) ∧
      ¬ (L (PreconditionedDescent.preconditionedStep η u g) ≤
          L u - PreconditionedDescent.coordProgress η S g) := by
  let L : Parameters 1 → ℝ := fun x => if x = 0 then 0 else 10
  let u : Parameters 1 := 0
  let g : Parameters 1 := WithLp.toLp 2 ![1]
  let η : Fin 1 → ℝ := fun _ => 1
  let S : Fin 1 → ℝ := fun _ => 1
  have hstep_ne : PreconditionedDescent.preconditionedStep η u g ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Parameters 1 => v.ofLp 0) h
    simp [PreconditionedDescent.preconditionedStep, u, g, η] at h0
  refine ⟨L, u, g, η, S, ?_, ?_⟩
  · simp [L, hstep_ne, u, g, η, S]; norm_num
  · unfold PreconditionedDescent.coordProgress
    simp [L, hstep_ne, u, g, η, S]; norm_num

/-- **Drop strict `‖g‖² / S_max < l1Norm g ^ 2 / sharpnessL1 S` from `native_precond_signGD_beats_sgd`**:
in isotropic 1D (`p = 1, S = ![1], S_max = 1, g = ![1]`), both sides equal `1 / 2`, refuting `<`. -/
theorem cm_precond_signGD_beats_sgd_drop_ratio :
    ∃ (S : Fin 1 → ℝ) (S_max : ℝ) (g : Parameters 1),
      ¬ (‖g‖ ^ 2 / S_max <
          PreconditionedDescent.l1Norm g ^ 2 / PreconditionedDescent.sharpnessL1 S) ∧
      ¬ (PreconditionedDescent.scalarMaxProgress S_max g <
          PreconditionedDescent.l1Norm g ^ 2 / (2 * PreconditionedDescent.sharpnessL1 S)) := by
  let S : Fin 1 → ℝ := fun _ => 1
  let g : Parameters 1 := WithLp.toLp 2 ![1]
  have hg_norm : ‖g‖ ^ 2 = 1 := by simp [g, EuclideanSpace.norm_eq]
  refine ⟨S, 1, g, ?_, ?_⟩
  · unfold PreconditionedDescent.l1Norm PreconditionedDescent.sharpnessL1
    rw [hg_norm]
    simp [S, g]
  · unfold PreconditionedDescent.scalarMaxProgress PreconditionedDescent.l1Norm
      PreconditionedDescent.sharpnessL1
    simp [S, g]

/-- **Drop `0 ≤ t₁` from `native_opNorm_subGaussian_mono`**: for `t₁ = -2 ≤ t₂ = -1`,
`t₁² = 4 > 1 = t₂²` reverses the Gaussian tail so `subGaussianOpTail (-2) > subGaussianOpTail (-1)`. -/
theorem cm_opNorm_subGaussian_mono_drop_nonneg :
    ∃ (t₁ t₂ : ℝ), ¬ (0 ≤ t₁) ∧ t₁ ≤ t₂ ∧
      ¬ (OpenTheory.subGaussianOpTail t₁ ≤ OpenTheory.subGaussianOpTail t₂) := by
  refine ⟨-2, -1, by norm_num, by norm_num, ?_⟩
  unfold OpenTheory.subGaussianOpTail
  have hlt : Real.exp (-(-2 : ℝ) ^ 2 / 2) < Real.exp (-(-1 : ℝ) ^ 2 / 2) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- **Drop `t₁ ≤ t₂` from `native_opNorm_subGaussian_mono`**: for `0 ≤ t₁ = 2` and `t₂ = 1`,
`subGaussianOpTail 2 > subGaussianOpTail 1`. -/
theorem cm_opNorm_subGaussian_mono_drop_le :
    ∃ (t₁ t₂ : ℝ), 0 ≤ t₁ ∧ ¬ (t₁ ≤ t₂) ∧
      ¬ (OpenTheory.subGaussianOpTail t₁ ≤ OpenTheory.subGaussianOpTail t₂) := by
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  unfold OpenTheory.subGaussianOpTail
  have hlt : Real.exp (-(2 : ℝ) ^ 2 / 2) < Real.exp (-(1 : ℝ) ^ 2 / 2) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

end OpenTheory.Generative.MinimalityCountermodels
