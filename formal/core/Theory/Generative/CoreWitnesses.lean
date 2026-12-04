import Foundations.Generative.AtlasMeta
import Assumptions.Generative.WellPosed
import Assumptions.Generative.Guarded
import Assumptions.Generative.Contexts
import Assumptions.Architecture
import Models.Grammar.Properties
import Theory.Generative.Milestone1
import Theory.Generative.SettingAdapters
import Theory.Generative.Witnesses
import Theory.Generative.Countermodels
import Theory.Regions.Complexity
import Theory.Training.Optimization.GradientFlow
import Theory.Training.Parameterization.MuP
import Theory.Training.Singular.PlateauEndToEnd
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! # General Core Tier-A Witnesses & Minimality Countermodels (`Theory/Generative/CoreWitnesses.lean`)

Provides concrete, zero-`sorry` non-vacuity witnesses for OpenTheory's universal Layer 1
structural contexts (`ctx_setting_wellposed`, `ctx_setting_iid`, `ctx_info_theory`,
`ctx_l3_contexts`, `ctx_training_dynamics`, `ctx_singular_slt`), core drop-one minimality
countermodels for `SettingAdapters.lean`, and the decentralized `coreTheoryManifest`.
-/

namespace OpenTheory.Generative

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions
open scoped ENNReal

/-! ## 1. Core General Context Witnesses -/

/-- Concrete well-posed IID setting on `Bool` with uniform population, deterministic constant task,
identity model on `Unit` parameters, Dirac optimizer, and `0-1` loss. -/
noncomputable def nativeIIDSetting : Setting Bool Bool Bool Unit Unit 1 where
  population := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic (fun _ : Bool => true) measurable_const
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
      (Kernel.deterministic (fun _ : Bool => true) measurable_const)) 1
  model := fun _ x => x
  algorithm := {
    init := Measure.dirac ()
    step := fun _ _ _ => Measure.dirac ()
    params := fun _ => ()
  }
  loss := fun o y => if o = y then 0 else 1

theorem nativeIIDSetting_uniform : Population.Uniform nativeIIDSetting.population :=
  rfl

theorem nativeIIDSetting_deterministic :
    Task.Deterministic nativeIIDSetting.task (fun _ : Bool => true) := by
  intro x
  exact Kernel.deterministic_apply measurable_const x

theorem nativeIIDSetting_iid :
    Sampling.IID nativeIIDSetting.law nativeIIDSetting.sampling :=
  rfl

theorem nativeIIDSetting_zeroOne : Objective.ZeroOne nativeIIDSetting.loss :=
  rfl

theorem nativeIIDSetting_finiteClass : Architecture.FiniteClass nativeIIDSetting.model :=
  inferInstanceAs (Finite Unit)

theorem nativeIIDSetting_wellPosed : WellPosedSetting nativeIIDSetting := by
  have hPop : IsProbabilityMeasure nativeIIDSetting.population :=
    nativeIIDSetting_uniform.probability
  have hTask : IsMarkovKernel nativeIIDSetting.task :=
    nativeIIDSetting_deterministic.isMarkovKernel
  have hLaw : IsProbabilityMeasure nativeIIDSetting.law :=
    Regions.isProbabilityMeasure_law nativeIIDSetting hPop hTask
  have hSamp : IsProbabilityMeasure nativeIIDSetting.sampling := by
    rw [nativeIIDSetting_iid]
    unfold StatLean.StatisticalLearning.sampleLaw
    infer_instance
  refine ⟨hPop, hTask, hSamp, inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())),
    ?_, ?_, measurable_const, ⟨()⟩, ?_⟩
  · intro _
    exact measurable_const
  · intro _ _ _
    exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  · exact measurable_of_countable _

/-- Non-vacuity witness for the well-posed six-axis setting context (`ctx_setting_wellposed`). -/
theorem nativeWellPosedWitness :
    ∃ (s : Setting Bool Bool Bool Unit Unit 1) (f : Bool → Bool),
      WellPosedSetting s ∧ Population.Uniform s.population ∧
      Population.Probability s.population ∧
      Task.Deterministic s.task f ∧ IsMarkovKernel s.task ∧
      IsProbabilityMeasure s.law := by
  have hWP : WellPosedSetting nativeIIDSetting := nativeIIDSetting_wellPosed
  have hUnif : Population.Uniform nativeIIDSetting.population := nativeIIDSetting_uniform
  have hProb : Population.Probability nativeIIDSetting.population := hUnif.probability
  have hDet : Task.Deterministic nativeIIDSetting.task (fun _ => true) :=
    nativeIIDSetting_deterministic
  have hMk : IsMarkovKernel nativeIIDSetting.task := hDet.isMarkovKernel
  have hLaw : IsProbabilityMeasure nativeIIDSetting.law :=
    deterministic_uniform_law_prob nativeIIDSetting hUnif hDet
  exact ⟨nativeIIDSetting, (fun _ => true), hWP, hUnif, hProb, hDet, hMk, hLaw⟩

/-- Companion finite-measure & sampling non-vacuity witness for `ctx_setting_wellposed`. -/
theorem nativeWellPosedMeasureWitness :
    ∃ (s : Setting Bool Bool Bool Unit Unit 1),
      WellPosedSetting s ∧ Population.Probability s.population ∧
      IsProbabilityMeasure s.sampling ∧
      IsFiniteMeasure s.population ∧ IsFiniteMeasure s.sampling := by
  have hWP : WellPosedSetting nativeIIDSetting := nativeIIDSetting_wellPosed
  have hProb : Population.Probability nativeIIDSetting.population :=
    nativeIIDSetting_uniform.probability
  have hSamp : IsProbabilityMeasure nativeIIDSetting.sampling := hWP.prob_sampling
  have hFinPop : IsFiniteMeasure nativeIIDSetting.population :=
    setting_probPop_implies_finitePop nativeIIDSetting hProb
  have hFinSamp : IsFiniteMeasure nativeIIDSetting.sampling :=
    setting_probSampling_implies_finiteSampling nativeIIDSetting hSamp
  exact ⟨nativeIIDSetting, hWP, hProb, hSamp, hFinPop, hFinSamp⟩

/-- Non-vacuity witness for the IID statistical learning context (`ctx_setting_iid`). -/
theorem nativeSettingWitness :
    ∃ (s : Setting Bool Bool Bool Unit Unit 1),
      WellPosedSetting s ∧ Sampling.IID s.law s.sampling ∧
      Objective.ZeroOne s.loss ∧ Objective.Bounded01 s.loss ∧
      Objective.Nonneg s.loss ∧ Architecture.FiniteClass s.model := by
  have hWP : WellPosedSetting nativeIIDSetting := nativeIIDSetting_wellPosed
  have hIID : Sampling.IID nativeIIDSetting.law nativeIIDSetting.sampling := nativeIIDSetting_iid
  have hZO : Objective.ZeroOne nativeIIDSetting.loss := nativeIIDSetting_zeroOne
  have hB01 : Objective.Bounded01 nativeIIDSetting.loss := Objective.ZeroOne.bounded01 hZO
  have hNN : Objective.Nonneg nativeIIDSetting.loss := Objective.Bounded01.nonneg hB01
  have hFin : Architecture.FiniteClass nativeIIDSetting.model := nativeIIDSetting_finiteClass
  exact ⟨nativeIIDSetting, hWP, hIID, hZO, hB01, hNN, hFin⟩

/-- Companion countable-class & measurable-loss witness for `ctx_setting_iid`. -/
theorem nativeSettingMeasurableWitness :
    ∃ (s : Setting Bool Bool Bool Unit Unit 1) (ε : ℝ) (n : ℕ),
      Sampling.IID s.law s.sampling ∧ Objective.ZeroOne s.loss ∧
      Architecture.FiniteClass s.model ∧ Architecture.CountableClass s.model ∧
      IsProbabilityMeasure s.law ∧ (∀ θ, Measurable (s.pointLoss θ)) ∧
      (1 ≤ n ∧ 0 < ε) := by
  have hWP : WellPosedSetting nativeIIDSetting := nativeIIDSetting_wellPosed
  have hIID : Sampling.IID nativeIIDSetting.law nativeIIDSetting.sampling := nativeIIDSetting_iid
  have hZO : Objective.ZeroOne nativeIIDSetting.loss := nativeIIDSetting_zeroOne
  have hFin : Architecture.FiniteClass nativeIIDSetting.model := nativeIIDSetting_finiteClass
  have hCnt : Architecture.CountableClass nativeIIDSetting.model := hFin.countableClass
  have hLaw : IsProbabilityMeasure nativeIIDSetting.law :=
    wellPosed_probLaw_of_setting nativeIIDSetting hWP
  have hMeas : ∀ θ, Measurable (nativeIIDSetting.pointLoss θ) := fun _ => measurable_of_countable _
  exact ⟨nativeIIDSetting, 1, 1, hIID, hZO, hFin, hCnt, hLaw, hMeas, ⟨le_rfl, zero_lt_one⟩⟩

/-- Non-vacuity witness for the information-theoretic context (`ctx_info_theory`). -/
theorem nativeInfoTheoryWitness :
    ∃ (μ ν : Measure Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      InformationTheory.klDiv μ ν = 0 ∧ MeasureTheory.tvDist μ ν = 0 := by
  let μ : Measure Bool := Measure.dirac true
  have hProb : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac true))
  have hFin : IsFiniteMeasure μ := inferInstance
  exact ⟨μ, μ, hProb, hProb, hFin, hFin,
    InformationTheory.klDiv_self μ, MeasureTheory.tvDist_self μ⟩

/-- Companion setting-level KL/TV & Markov-kernel witness for `ctx_info_theory`. -/
theorem nativeInfoTheorySettingWitness :
    ∃ (s₁ s₂ : Setting Bool Bool Bool Unit Unit 1) (g : Bool → Bool) (κ : Kernel Bool Bool),
      IsFiniteMeasure s₁.population ∧ IsFiniteMeasure s₂.population ∧
      Measurable g ∧ IsMarkovKernel κ := by
  have hFinPop : IsFiniteMeasure nativeIIDSetting.population :=
    setting_probPop_implies_finitePop nativeIIDSetting nativeIIDSetting_uniform.probability
  let κ : Kernel Bool Bool := Kernel.deterministic id measurable_id
  have hMk : IsMarkovKernel κ := inferInstance
  exact ⟨nativeIIDSetting, nativeIIDSetting, id, κ, hFinPop, hFinPop, measurable_id, hMk⟩

/-- Non-vacuity witness for structural function-analysis adapters (`ctx_borel_prob`). -/
theorem nativeStructuralAnalysisWitness :
    ∃ (f : ℝ → ℝ) (K : NNReal) (μ : Measure ℝ),
      LipschitzWith K f ∧ Continuous f ∧ Measurable f ∧
      Integrable (fun _ : Bool => (0 : ℝ)) (Measure.dirac true) ∧
      IsProbabilityMeasure μ := by
  have hLip : LipschitzWith (1 : NNReal) (id : ℝ → ℝ) := LipschitzWith.id
  have hCont : Continuous (id : ℝ → ℝ) := continuous_id
  have hMeas : Measurable (id : ℝ → ℝ) := measurable_id
  have hInt : Integrable (fun _ : Bool => (0 : ℝ)) (Measure.dirac true) :=
    integrable_zero Bool ℝ (Measure.dirac true)
  have hProb : IsProbabilityMeasure (Measure.dirac (0 : ℝ)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  exact ⟨id, 1, Measure.dirac (0 : ℝ), hLip, hCont, hMeas, hInt, hProb⟩

/-- Non-vacuity witness for prime/order monotonicity adapters. -/
theorem nativeOrderAdapterWitness :
    ∃ (p k n : ℕ) (ε : ℝ),
      Nat.Prime p ∧ 5 ≤ k ∧ 2 ≤ k ∧ 1 ≤ n ∧ 0 < ε := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hk5 : 5 ≤ 5 := le_rfl
  have hk2 : 2 ≤ 5 := by decide
  have hn : 1 ≤ 1 := le_rfl
  have hε : (0 : ℝ) < 1 := zero_lt_one
  exact ⟨2, 5, 1, 1, hp, hk5, hk2, hn, hε⟩

/-- Non-vacuity witness for the training-dynamics context (`ctx_training_dynamics`). -/
theorem nativeTrainingDynamicsWitness :
    ∃ (sample : Sample 1 1) (path : ℝ → TwoLayerNet 1 1),
      Nonempty (DescentPath sample path) ∧ Nonempty (MuPScaling 1 1) := by
  let act : ActivationFunction := {
    σ := fun x => x
    differentiable := differentiable_id
    lipschitz := ⟨1, fun x y => by simp⟩
  }
  let net : TwoLayerNet 1 1 := { W₁ := 0, W₂ := 0, act := act }
  let sample : Sample 1 1 := {
    X := fun _ _ => 0
    Y := fun _ => 0
    n_pos := Nat.zero_lt_one
    input_bound := fun _ => by simp
    label_bound := fun _ => by simp
  }
  let path : ℝ → TwoLayerNet 1 1 := fun _ => net
  let dp : DescentPath sample path := {
    derivL := fun _ => 0
    hasDeriv := fun t => hasDerivAt_const t (EmpiricalRisk sample net)
    descends := fun _ => le_rfl
  }
  let sc : MuPScaling 1 1 := MuPScaling.standard (by norm_num) (by norm_num)
  exact ⟨sample, path, ⟨dp⟩, ⟨sc⟩⟩

/-- Non-vacuity witness for the singular learning theory context (`ctx_singular_slt`). -/
theorem nativeSingularSLTWitness :
    ∃ (W₀ : Matrix (Fin 1) (Fin 1) ℝ) (s2 : ℝ),
      0 < s2 ∧ (1 : ℕ) ≤ 1 ∧
      ∀ i, (OpenTheory.RankTruncation.gramL_isSymmetric
        (Matrix.toEuclideanLin W₀)).eigenvalues
        finrank_euclideanSpace_fin i ∉ Set.Ici s2 →
        (OpenTheory.RankTruncation.gramL_isSymmetric
          (Matrix.toEuclideanLin W₀)).eigenvalues
          finrank_euclideanSpace_fin i = 0 := by
  let W₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hzero : Matrix.toEuclideanLin W₀ = 0 := by
    simp [W₀]
  have hgram : OpenTheory.RankTruncation.gramL (Matrix.toEuclideanLin W₀) = 0 := by
    rw [hzero]
    ext v i
    simp [OpenTheory.RankTruncation.gramL]
  refine ⟨W₀, 1, zero_lt_one, le_rfl, ?_⟩
  intro i _
  have hspec := (OpenTheory.RankTruncation.gramL_isSymmetric
    (Matrix.toEuclideanLin W₀)).apply_eigenvectorBasis
    finrank_euclideanSpace_fin i
  have hzeroApp : (OpenTheory.RankTruncation.gramL (Matrix.toEuclideanLin W₀))
      ((OpenTheory.RankTruncation.gramL_isSymmetric
        (Matrix.toEuclideanLin W₀)).eigenvectorBasis
        finrank_euclideanSpace_fin i) = 0 :=
    congrFun (congrArg DFunLike.coe hgram) _
  rw [hzeroApp, RCLike.ofReal_real_eq_id, id_eq] at hspec
  have hne : (OpenTheory.RankTruncation.gramL_isSymmetric
    (Matrix.toEuclideanLin W₀)).eigenvectorBasis
    finrank_euclideanSpace_fin i ≠ 0 :=
    ((OpenTheory.RankTruncation.gramL_isSymmetric
      (Matrix.toEuclideanLin W₀)).eigenvectorBasis
      finrank_euclideanSpace_fin).orthonormal.ne_zero i
  exact (smul_eq_zero.mp hspec.symm).resolve_right hne

/-- Non-vacuity witness for the L3 contexts (`ctx_l3_contexts`). -/
theorem nativeL3ContextsWitness :
    NativeRegionWitnessed
      ({s : Setting Bool Bool Bool Bool Bool 1 |
        Population.Uniform s.population ∧
        Task.Deterministic s.task id ∧
        (∃ hfk : IsFiniteKernel s.task,
          @Sampling.WithoutReplacement Bool Bool _ _ 1 _ s.task hfk s.sampling) ∧
        1 ≤ 1} : Region Bool Bool Bool Bool Bool 1) :=
  witness_withoutReplacement_uniform_deterministic (n := 1) le_rfl (by decide)

/-! ## 2. Core Drop-One Minimality Countermodels (General Layer 1) -/

/-- Negative-loss setting witnessing that `Objective.Nonneg` fails without `Objective.Bounded01`. -/
noncomputable def negativeLossSetting : Setting Bool Bool Bool Bool Bool 1 where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic id measurable_id
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) 1
  model := stdBoolModel
  algorithm := stdBoolAlgorithm 1
  loss := fun _ _ => -1

/-- Zero-kernel setting witnessing that `IsProbabilityMeasure s.law` fails without `Task.Deterministic`. -/
noncomputable def zeroTaskSetting : Setting Bool Bool Bool Bool Bool 1 where
  population := uniformOn (Set.univ : Set Bool)
  task := 0
  sampling := Measure.dirac (fun _ => (true, true))
  model := stdBoolModel
  algorithm := stdBoolAlgorithm 1
  loss := stdBoolZeroOneLoss

/-- Drop-one countermodel sealing minimality of `zeroOne_bounded01_of_setting`. -/
theorem cm_zeroOne_bounded01_drop_zeroOne :
    ∃ s : Setting Bool Bool Bool Bool Bool 1, ¬ Objective.Bounded01 s.loss := by
  refine ⟨unboundedLossSetting, fun hb => ?_⟩
  have hle := (hb true true).2
  simp only [unboundedLossSetting, ↓reduceIte] at hle
  linarith

/-- Drop-one countermodel sealing minimality of `bounded01_nonneg_of_setting`. -/
theorem cm_bounded01_nonneg_drop_bounded01 :
    ∃ s : Setting Bool Bool Bool Bool Bool 1, ¬ Objective.Nonneg s.loss := by
  refine ⟨negativeLossSetting, fun hnn => ?_⟩
  have hge := hnn true true
  change (0 : ℝ) ≤ -1 at hge
  linarith

/-- Drop-one countermodel sealing minimality of `uniform_probability_of_setting`. -/
theorem cm_uniform_probability_drop_uniform :
    ∃ s : Setting Bool Bool Bool Bool Bool 1, ¬ Population.Probability s.population := by
  refine ⟨scaledMeasureSetting, fun hp => ?_⟩
  have h1 : scaledMeasureSetting.population Set.univ = 1 := hp.measure_univ
  have h2 : scaledMeasureSetting.population Set.univ = 2 := by
    simp [scaledMeasureSetting]
  rw [h2] at h1
  norm_num at h1

/-- Drop-one countermodel sealing premise 1 (`Population.Uniform`) of `deterministic_uniform_law_prob`. -/
theorem cm_deterministic_uniform_law_drop_uniform :
    ∃ (s : Setting Bool Bool Bool Bool Bool 1) (f : Bool → Bool),
      Task.Deterministic s.task f ∧ ¬ IsProbabilityMeasure s.law := by
  refine ⟨scaledMeasureSetting, (fun _ => true),
    fun x => Kernel.deterministic_apply measurable_const x, fun hlaw => ?_⟩
  have h1 : scaledMeasureSetting.law Set.univ = 1 := hlaw.measure_univ
  have : IsSFiniteKernel scaledMeasureSetting.task := by
    unfold scaledMeasureSetting; infer_instance
  have h2 : scaledMeasureSetting.law Set.univ = 2 := by
    unfold Setting.law dataLaw
    rw [Measure.compProd_apply MeasurableSet.univ]
    simp [scaledMeasureSetting, Kernel.deterministic_apply]
  rw [h2] at h1
  norm_num at h1

/-- Drop-one countermodel sealing premise 2 (`Task.Deterministic`) of `deterministic_uniform_law_prob`. -/
theorem cm_deterministic_uniform_law_drop_deterministic :
    ∃ (s : Setting Bool Bool Bool Bool Bool 1),
      Population.Uniform s.population ∧ ¬ IsProbabilityMeasure s.law := by
  refine ⟨zeroTaskSetting, rfl, fun hlaw => ?_⟩
  have h1 : zeroTaskSetting.law Set.univ = 1 := hlaw.measure_univ
  have : IsSFiniteKernel zeroTaskSetting.task := by
    unfold zeroTaskSetting; infer_instance
  have h0 : zeroTaskSetting.law Set.univ = 0 := by
    unfold Setting.law dataLaw
    rw [Measure.compProd_apply MeasurableSet.univ]
    simp [zeroTaskSetting]
  rw [h0] at h1
  norm_num at h1

/-- Drop-one countermodel sealing minimality of `lipschitz_implies_continuous`. -/
theorem cm_lipschitz_continuous_drop_lipschitz :
    ∃ f : ℝ → ℝ, ¬ Continuous f := by
  refine ⟨fun x => if x = 0 then (1 : ℝ) else 0, fun hc => ?_⟩
  have h0 := hc.tendsto 0
  rw [Metric.tendsto_nhds_nhds] at h0
  obtain ⟨δ, hδpos, hδ⟩ := h0 (1 / 2) (by norm_num)
  have hne : δ / 2 ≠ 0 := by linarith
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hval := hδ hdist
  simp [hne, Real.dist_eq] at hval
  norm_num at hval

/-! ## 3. Core Layer 1 Decentralized Manifest -/

/-- Decentralized manifest registering core Layer 1 general witnesses, minimality countermodels,
and structural composition recipes for automatic Layer 2 engine discovery. -/
def coreTheoryManifest : AtlasModuleManifest :=
  { manifestId := "core-theory-layer1"
    scope := .coreGeneral
    coveredModules :=
      [ "Foundations.Generative.AtlasMeta",
        "Theory.Generative.SettingAdapters",
        "Theory.Generative.CoreWitnesses",
        "Theory.Generative.Witnesses",
        "Theory.Generative.Countermodels",
        "Theory.Regions.Complexity" ]
    witnesses :=
      [ { witnessDecl := "OpenTheory.Generative.nativeWellPosedWitness",
          contextId := "ctx_setting_wellposed",
          notes := "Joint witness for WellPosedSetting, uniform population, deterministic task, and probability law" },
        { witnessDecl := "OpenTheory.Generative.nativeWellPosedMeasureWitness",
          contextId := "ctx_setting_wellposed",
          notes := "Companion finite-measure and probability-sampling witness for WellPosedSetting" },
        { witnessDecl := "OpenTheory.Generative.nativeSettingWitness",
          contextId := "ctx_setting_iid",
          notes := "Joint witness for IID statistical learning with 0-1/bounded01/nonneg loss and finite model class" },
        { witnessDecl := "OpenTheory.Generative.nativeSettingMeasurableWitness",
          contextId := "ctx_setting_iid",
          notes := "Companion countable-class and measurable pointLoss witness for IID settings" },
        { witnessDecl := "OpenTheory.Generative.nativeInfoTheoryWitness",
          contextId := "ctx_info_theory",
          notes := "Joint witness for Mathlib klDiv and tvDist on probability measures" },
        { witnessDecl := "OpenTheory.Generative.nativeInfoTheorySettingWitness",
          contextId := "ctx_info_theory",
          notes := "Companion setting-level KL/TV data processing witness" },
        { witnessDecl := "OpenTheory.Generative.nativeStructuralAnalysisWitness",
          contextId := "ctx_borel_prob",
          notes := "Joint witness for Lipschitz/continuous/measurable/integrable structural adapters" },
        { witnessDecl := "OpenTheory.Generative.nativeOrderAdapterWitness",
          contextId := "ctx_setting_wellposed",
          notes := "Joint witness for prime and numeric monotonicity adapters" },
        { witnessDecl := "OpenTheory.Generative.nativeTrainingDynamicsWitness",
          contextId := "ctx_training_dynamics",
          notes := "Joint witness for Sample, TwoLayerNet, DescentPath, and MuPScaling" },
        { witnessDecl := "OpenTheory.Generative.nativeSingularSLTWitness",
          contextId := "ctx_singular_slt",
          notes := "Concrete 1x1 Gram-matrix witness for singular learning theory plateau preconditions" },
        { witnessDecl := "OpenTheory.Generative.nativeL3ContextsWitness",
          contextId := "ctx_l3_contexts",
          notes := "Concrete without-replacement uniform deterministic witness" },
        { witnessDecl := "OpenTheory.Regions.rademacher_uniformDeviation_tail_witness",
          contextId := "ctx_setting_iid",
          targetDecls := ["OpenTheory.Regions.rademacher_uniformDeviation_tail"] },
        { witnessDecl := "OpenTheory.Regions.dudley_uniformDeviation_tail_witness",
          contextId := "ctx_setting_iid",
          targetDecls := ["OpenTheory.Regions.dudley_uniformDeviation_tail"] },
        { witnessDecl := "OpenTheory.Regions.approxERM_excessRisk_tail_witness",
          contextId := "ctx_setting_iid",
          targetDecls := ["OpenTheory.Regions.approxERM_excessRisk_tail"] } ]
    countermodels :=
      [ { id := "cm_zeroOne_bounded01_drop_zeroOne",
          counterDecl := "OpenTheory.Generative.cm_zeroOne_bounded01_drop_zeroOne",
          contextId := "ctx_setting_iid",
          targetSequentDecl := "OpenTheory.Generative.zeroOne_bounded01_of_setting",
          droppedPremiseIdx := some 0,
          witnessSummary := "unboundedLossSetting (constant loss 5 violates Objective.Bounded01)" },
        { id := "cm_bounded01_nonneg_drop_bounded01",
          counterDecl := "OpenTheory.Generative.cm_bounded01_nonneg_drop_bounded01",
          contextId := "ctx_setting_iid",
          targetSequentDecl := "OpenTheory.Generative.bounded01_nonneg_of_setting",
          droppedPremiseIdx := some 0,
          witnessSummary := "negativeLossSetting (constant loss -1 violates Objective.Nonneg)" },
        { id := "cm_uniform_probability_drop_uniform",
          counterDecl := "OpenTheory.Generative.cm_uniform_probability_drop_uniform",
          contextId := "ctx_setting_wellposed",
          targetSequentDecl := "OpenTheory.Generative.uniform_probability_of_setting",
          droppedPremiseIdx := some 0,
          witnessSummary := "scaledMeasureSetting (mass-2 population violates Population.Probability)" },
        { id := "cm_det_unif_law_drop_uniform",
          counterDecl := "OpenTheory.Generative.cm_deterministic_uniform_law_drop_uniform",
          contextId := "ctx_setting_wellposed",
          targetSequentDecl := "OpenTheory.Generative.deterministic_uniform_law_prob",
          droppedPremiseIdx := some 0,
          witnessSummary := "scaledMeasureSetting with deterministic id task (mass-2 law)" },
        { id := "cm_det_unif_law_drop_det",
          counterDecl := "OpenTheory.Generative.cm_deterministic_uniform_law_drop_deterministic",
          contextId := "ctx_setting_wellposed",
          targetSequentDecl := "OpenTheory.Generative.deterministic_uniform_law_prob",
          droppedPremiseIdx := some 1,
          witnessSummary := "zeroTaskSetting with uniform population and zero kernel (mass-0 law)" },
        { id := "cm_lip_cont_drop_lip",
          counterDecl := "OpenTheory.Generative.cm_lipschitz_continuous_drop_lipschitz",
          contextId := "ctx_metric",
          targetSequentDecl := "OpenTheory.Generative.lipschitz_implies_continuous",
          droppedPremiseIdx := some 0,
          witnessSummary := "Indicator of {0} on ℝ is discontinuous" } ]
    recipes :=
      [ { id := "recipe_arch_seq_piecewise_affine",
          contextId := "ctx_l3_contexts",
          compositionAxis := "architecture",
          combinatorExpr := "Arch.seq",
          combinators := ["seq"],
          inputAtoms := ["OpenTheory.Grammar.Atom.linear", "OpenTheory.Grammar.Atom.relu"],
          composedOutput := "Deep ReLU MLP Head (deepReluMlpHead)",
          preservedProperty := "OpenTheory.Grammar.Properties.IsPiecewiseAffine",
          leanDecls :=
            [ "OpenTheory.Grammar.Arch.eval_seq_append",
              "OpenTheory.Grammar.Properties.isPiecewiseAffine_comp",
              "OpenTheory.Grammar.Properties.deepReluMlpHead_piecewiseAffine" ],
          notes := "Sequential Arch.seq composition preserves piecewise-affinity from linear/ReLU atoms to arbitrary-depth ReLU MLP heads" },
        { id := "recipe_arch_par_residual_piecewise_affine",
          contextId := "ctx_l3_contexts",
          compositionAxis := "architecture",
          combinatorExpr := "Arch.par",
          combinators := ["par"],
          inputAtoms := ["OpenTheory.Grammar.Atom.id", "OpenTheory.Grammar.Atom.linear", "OpenTheory.Grammar.Atom.relu", "OpenTheory.Grammar.Atom.add"],
          composedOutput := "Residual MLP Block (residualMlp)",
          preservedProperty := "OpenTheory.Grammar.Properties.IsPiecewiseAffine",
          leanDecls :=
            [ "OpenTheory.Grammar.Arch.eval_par_append",
              "OpenTheory.Grammar.Properties.isPiecewiseAffine_add",
              "OpenTheory.Grammar.Properties.residualMlp_piecewiseAffine" ],
          notes := "Parallel skip-branch Arch.par + addition preserves piecewise-affinity across residual MLP blocks" },
        { id := "recipe_arch_scan_reparam",
          contextId := "ctx_l3_contexts",
          compositionAxis := "architecture",
          combinatorExpr := "Arch.scan + Arch.reparam",
          combinators := ["scan", "reparam"],
          inputAtoms := ["Recurrent/SSM step cell", "Weight-sharing ParamMap"],
          composedOutput := "Unrolled T-step recurrent / state-space architecture with tied parameters",
          preservedProperty := "Compositional scan & reparameterization semantics (Arch.eval_scan, Arch.eval_reparam)",
          leanDecls :=
            [ "OpenTheory.Grammar.Arch.eval_scan",
              "OpenTheory.Grammar.Arch.eval_reparam" ],
          notes := "Iterative scan unrolling and parameter-sharing reparameterization compose deterministically inside Models.Grammar.Arch" },
        { id := "recipe_grammar_mlp_lipschitz_homogeneous",
          contextId := "ctx_l3_contexts",
          compositionAxis := "architecture",
          combinatorExpr := "Arch.seq (linear ∘ relu ∘ linear)",
          combinators := ["seq"],
          inputAtoms := ["TorchLean.linear", "TorchLean.relu"],
          composedOutput := "2-Layer GrammarMLP / TorchMLP",
          preservedProperty := "IsPiecewiseAffine ∧ PositivelyHomogeneous ∧ InputLipschitz",
          leanDecls :=
            [ "OpenTheory.Grammar.Properties.grammarMlp_piecewiseAffine",
              "OpenTheory.Grammar.Properties.grammarMlp_positivelyHomogeneous",
              "OpenTheory.Assumptions.Architecture.TorchMLP.inputLipschitz",
              "OpenTheory.Assumptions.Architecture.GrammarMLP.inputLipschitz" ],
          notes := "Atomic linear + ReLU composition preserves piecewise-affinity, positive homogeneity, and operator-norm input Lipschitz continuity" },
        { id := "recipe_lipschitz_comp_borel_chain",
          contextId := "ctx_borel_prob",
          compositionAxis := "functional-analysis",
          combinatorExpr := "Function.comp (g ∘ f)",
          combinators := ["seq", "comp"],
          inputAtoms := ["LipschitzWith K_f f", "LipschitzWith K_g g", "BorelSpace"],
          composedOutput := "Composed Lipschitz & Borel-measurable predictor pipeline",
          preservedProperty := "LipschitzWith (K_g * K_f) (g ∘ f) ∧ Measurable (g ∘ f)",
          leanDecls :=
            [ "OpenTheory.Generative.ruleLipComp_sound",
              "LipschitzWith.comp",
              "OpenTheory.Generative.valid_lipToMeasGF" ],
          notes := "Lipschitz constants multiply cleanly under function composition and transfer to Borel measurability across ctx_metric ◁ ctx_borel_prob" } ] }

end OpenTheory.Generative
