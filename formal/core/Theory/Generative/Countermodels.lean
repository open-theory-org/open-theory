import Theory.Generative.Witnesses
import Theory.Regions.Statistics
import Theory.Regions.Identifiability
import Theory.Regions.Limits
import Theory.Regions.ZeroOne

/-! # Native Lean Drop-One Countermodels (`Theory/Generative/Countermodels.lean`)

Provides native Lean refutation judgments (`NativeSequentDisproved`) over well-posed
`Assumptions.Setting` instances, monotonicity/witness-propagation lemmas, and genuine drop-one
countermodels certifying `proved_subset_minimal = true` for flagship statistical learning
theorems:
1. `disproved_hoeffding_drop_bounded01`: dropping `Objective.Bounded01` breaks the `[0, 1]`
   Hoeffding uniform-deviation bound `Regions.uniformDeviation_le` on a well-posed IID
   finite-class setting;
2. `disproved_gen_drop_iid`: dropping `Sampling.IID` breaks uniform deviation and allows
   `empRisk = 0` a.s. while `risk = 1` on a well-posed bounded-`0-1` finite-class setting;
3. `disproved_zeroBayes_drop_deterministic`: dropping `Task.Deterministic` breaks
   `Setting.bayesRisk_le_zero` on a well-posed uniform `Bool` fair-coin noisy setting
   (`bayesRisk = 1 / 2` and `risk θ = 1 / 2` for all `θ`);
4. `disproved_identifiability_drop_fullSupport`: dropping `Population.Uniform` breaks exact task
   recovery everywhere (`Regions.identifiable_task_of_uniform`) via a Dirac-population pair;
5. `disproved_risk_le_one_drop_prob` and `bochner_zero_junk_vs_ennRisk_top`: dropping
   `WellPosedSetting` (`IsProbabilityMeasure s.population`) causes both scaled-measure risk
   explosion (`risk = 2 > 1` under `0-1` loss) and infinite-measure Bochner zero-junk
   (`risk = 0` while `ennRisk = ⊤` under constant-`1` loss).

No `RawNode` ASTs, zero `sorry`, and zero non-standard axioms.
-/

noncomputable section

namespace OpenTheory.Generative

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions OpenTheory.Regions
open scoped ENNReal BigOperators

/-! ## 1. Native Disproof Judgment & Monotonicity -/

/-- A native Lean sequent `R ⊢ C` is formally disproved over well-posed settings if there exists
a well-posed setting `s ∈ R` violating `C`. -/
def NativeSequentDisproved {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    (R : Region X Y O Θ U n) (C : Setting X Y O Θ U n → Prop) : Prop :=
  ∃ s : Setting X Y O Θ U n, WellPosedSetting s ∧ s ∈ R ∧ ¬ C s

/-- Every formal disproof of `R ⊢ C` automatically certifies that `R` is witnessed. -/
theorem disproved_imp_witnessed {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {R : Region X Y O Θ U n} {C : Setting X Y O Θ U n → Prop}
    (hd : NativeSequentDisproved R C) : NativeRegionWitnessed R := by
  obtain ⟨s, hwp, hs, _⟩ := hd
  exact ⟨s, hwp, hs⟩

/-- Upward refutation propagation: a countermodel on a stronger region `R₁ ⊆ R₂` disproves the
same conclusion on every weaker region `R₂`. -/
theorem disproved_mono_weaker {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {R₁ R₂ : Region X Y O Θ U n} {C : Setting X Y O Θ U n → Prop}
    (hsub : R₁ ⊆ R₂) (hd : NativeSequentDisproved R₁ C) : NativeSequentDisproved R₂ C := by
  obtain ⟨s, hwp, hs, hnc⟩ := hd
  exact ⟨s, hwp, hsub hs, hnc⟩

/-- A formally disproved sequent cannot be `NativeSequentNonVacuous`. -/
theorem disproved_not_nonvacuous {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {R : Region X Y O Θ U n} {C : Setting X Y O Θ U n → Prop}
    (hd : NativeSequentDisproved R C) : ¬ NativeSequentNonVacuous R C := by
  intro hnv
  obtain ⟨s, hwp, hs, hnc⟩ := hd
  exact hnc (hnv.2 s hwp hs)

/-! ## 2. Exact `Bool` Integration Helpers -/

/-- Under the uniform law on `Bool`, each singleton has mass `1 / 2`. -/
theorem uniformOn_bool_singleton (b : Bool) :
    uniformOn (Set.univ : Set Bool) ({b} : Set Bool) = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat, one_div]

/-- Exact Bochner integral against the uniform law on `Bool`. -/
theorem integral_uniformOn_bool (f : Bool → ℝ) :
    ∫ x : Bool, f x ∂(uniformOn (Set.univ : Set Bool)) = (f false + f true) / 2 := by
  have hint : Integrable f (uniformOn (Set.univ : Set Bool)) := Integrable.of_finite
  rw [integral_fintype hint, Fintype.sum_bool]
  simp only [Measure.real, uniformOn_bool_singleton, smul_eq_mul]
  have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (1 : ℝ) / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [hhalf]
  ring

/-! ## 3. Drop `Objective.Bounded01` → Breaks Hoeffding Uniform Deviation -/

/-- Well-posed IID finite-class setting with a non-`[0, 1]` loss (`10` on label `true`, `0` on
label `false`), where every single-sample empirical risk deviates from population risk `5` by `5`. -/
def unboundedLossSetting : Setting Bool Bool Bool Bool Bool 1 where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic id measurable_id
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) 1
  model := stdBoolModel
  algorithm := stdBoolAlgorithm 1
  loss := fun _ y => if y then (10 : ℝ) else 0

theorem unboundedLossSetting_wellPosed : WellPosedSetting unboundedLossSetting := by
  have hlawProb : IsProbabilityMeasure
      (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) := by
    unfold dataLaw
    infer_instance
  refine
    { prob_population := by dsimp [unboundedLossSetting]; infer_instance
      markov_task := by dsimp [unboundedLossSetting]; infer_instance
      prob_sampling := by dsimp [unboundedLossSetting]; infer_instance
      prob_init := by dsimp [unboundedLossSetting, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [unboundedLossSetting, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

theorem unboundedLossSetting_risk (θ : Bool) : unboundedLossSetting.risk θ = 5 := by
  have hdet : Task.Deterministic unboundedLossSetting.task id :=
    fun x => Kernel.deterministic_apply measurable_id x
  have hfin : IsFiniteMeasure unboundedLossSetting.population := by
    dsimp [unboundedLossSetting]
    infer_instance
  rw [unboundedLossSetting.risk_eq_integral hdet (measurable_of_countable _)]
  change ∫ x : Bool, (if x then (10 : ℝ) else 0) ∂(uniformOn (Set.univ : Set Bool)) = 5
  rw [integral_uniformOn_bool]
  norm_num

theorem unboundedLossSetting_dev_gt_two (d : Fin 1 → Bool × Bool) (θ : Bool) :
    (2 : ℝ) < |unboundedLossSetting.empRisk d θ - unboundedLossSetting.risk θ| := by
  rw [unboundedLossSetting_risk]
  unfold Setting.empRisk StatLean.StatisticalLearning.empRisk Setting.pointLoss
  simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
  change (2 : ℝ) < |(if (d 0).2 then (10 : ℝ) else 0) - 5|
  cases (d 0).2 <;> norm_num

/-- **Drop-one countermodel for `Objective.Bounded01`**: dropping `Objective.Bounded01` from
`Regions.uniformDeviation_le` breaks the `[0, 1]` Hoeffding bound `2 |Θ| exp (-2 n ε²)` at
`n = 1, ε = 2` on a well-posed IID finite-architecture setting. -/
theorem disproved_hoeffding_drop_bounded01 :
    NativeSequentDisproved
      ({s : Setting Bool Bool Bool Bool Bool 1 |
        Sampling.IID s.law s.sampling ∧
        Architecture.FiniteClass s.model} : Region Bool Bool Bool Bool Bool 1)
      (fun s =>
        s.sampling {d | ∃ θ, (2 : ℝ) < |s.empRisk d θ - s.risk θ|} ≤
          ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * (1 : ℕ) * (2 : ℝ) ^ 2))) := by
  refine ⟨unboundedLossSetting, unboundedLossSetting_wellPosed,
    ⟨rfl, Finite.of_fintype Bool⟩, ?_⟩
  intro hle
  have hprob : IsProbabilityMeasure unboundedLossSetting.sampling :=
    unboundedLossSetting_wellPosed.prob_sampling
  have huniv :
      {d : Fin 1 → Bool × Bool |
        ∃ θ, (2 : ℝ) < |unboundedLossSetting.empRisk d θ - unboundedLossSetting.risk θ|} =
      Set.univ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨true, unboundedLossSetting_dev_gt_two d true⟩
  rw [huniv, measure_univ] at hle
  have hexp8 : (9 : ℝ) < Real.exp 8 := by
    have h := Real.add_one_lt_exp (show (8 : ℝ) ≠ 0 by norm_num)
    linarith
  have hpos8 : (0 : ℝ) < Real.exp 8 := Real.exp_pos 8
  have hbound : 2 * (Nat.card Bool : ℝ) * Real.exp (-2 * (1 : ℕ) * (2 : ℝ) ^ 2) < 1 := by
    have hcard : (Nat.card Bool : ℝ) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      norm_num
    rw [hcard]
    have hrew : -2 * ((1 : ℕ) : ℝ) * (2 : ℝ) ^ 2 = -8 := by norm_num
    rw [hrew, Real.exp_neg]
    have hinv : (Real.exp 8)⁻¹ < 1 / 4 := by
      rw [inv_lt_comm₀ hpos8 (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
    linarith
  have hlt1 : ENNReal.ofReal (2 * (Nat.card Bool : ℝ) * Real.exp (-2 * (1 : ℕ) * (2 : ℝ) ^ 2)) < 1 :=
    ENNReal.ofReal_lt_one.mpr hbound
  exact (hlt1.trans_le hle).false

/-! ## 4. Drop `Sampling.IID` → Breaks Generalization & Uniform Deviation -/

/-- Well-posed bounded-`0-1` finite-class setting with adversarial/shifted sampling: evaluation
population puts mass `1` on `(true, true)` (where the constant-`false` model suffers risk `1`),
while `sampling` deterministically emits `(false, false)` (empirical risk `0` almost surely). -/
def shiftedAdversarialSetting (n : ℕ) : Setting Bool Bool Bool Bool Bool n where
  population := Measure.dirac true
  task := Kernel.deterministic (fun _ : Bool => true) measurable_const
  sampling := Measure.dirac (fun _ : Fin n => (false, false))
  model := fun _ _ => false
  algorithm := stdBoolAlgorithm n
  loss := stdBoolZeroOneLoss

theorem shiftedAdversarialSetting_wellPosed (n : ℕ) :
    WellPosedSetting (shiftedAdversarialSetting n) := by
  refine
    { prob_population := by dsimp [shiftedAdversarialSetting]; infer_instance
      markov_task := by dsimp [shiftedAdversarialSetting]; infer_instance
      prob_sampling := by dsimp [shiftedAdversarialSetting]; infer_instance
      prob_init := by dsimp [shiftedAdversarialSetting, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [shiftedAdversarialSetting, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

theorem shiftedAdversarialSetting_risk (n : ℕ) (θ : Bool) :
    (shiftedAdversarialSetting n).risk θ = 1 := by
  have hdet : Task.Deterministic (shiftedAdversarialSetting n).task (fun _ : Bool => true) :=
    fun x => Kernel.deterministic_apply measurable_const x
  have hfin : IsFiniteMeasure (shiftedAdversarialSetting n).population := by
    dsimp [shiftedAdversarialSetting]
    infer_instance
  rw [(shiftedAdversarialSetting n).risk_eq_integral hdet (measurable_of_countable _)]
  change ∫ x : Bool, stdBoolZeroOneLoss false true ∂(Measure.dirac true) = 1
  rw [integral_dirac]
  simp [stdBoolZeroOneLoss]

theorem shiftedAdversarialSetting_empRisk_zero (n : ℕ) (θ : Bool) :
    (shiftedAdversarialSetting n).empRisk (fun _ : Fin n => (false, false)) θ = 0 := by
  unfold Setting.empRisk StatLean.StatisticalLearning.empRisk Setting.pointLoss
  simp [shiftedAdversarialSetting, stdBoolZeroOneLoss]

/-- Under adversarial/shifted sampling, the empirical risk is `0` while population risk is `1`
with probability `1`. -/
theorem shiftedAdversarialSetting_zero_emp_one_risk_ae (n : ℕ) :
    (shiftedAdversarialSetting n).sampling
      {d | ∀ θ, (shiftedAdversarialSetting n).empRisk d θ = 0 ∧
        (shiftedAdversarialSetting n).risk θ = 1} = 1 := by
  change Measure.dirac (fun _ : Fin n => (false, false)) _ = 1
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hmem : (fun _ : Fin n => (false, false)) ∈
      {d : Fin n → Bool × Bool |
        ∀ θ, (shiftedAdversarialSetting n).empRisk d θ = 0 ∧
          (shiftedAdversarialSetting n).risk θ = 1} :=
    fun θ => ⟨shiftedAdversarialSetting_empRisk_zero n θ, shiftedAdversarialSetting_risk n θ⟩
  rw [Set.indicator_of_mem hmem]
  rfl

/-- **Drop-one countermodel for `Sampling.IID`**: dropping `Sampling.IID` from
`Regions.uniformDeviation_le` breaks the `[0, 1]` Hoeffding bound (here `n = 8, ε = 1 / 2`)
on a well-posed bounded-`0-1` finite-class setting where `empRisk = 0` a.s. while `risk = 1`. -/
theorem disproved_gen_drop_iid :
    NativeSequentDisproved
      ({s : Setting Bool Bool Bool Bool Bool 8 |
        Objective.Bounded01 s.loss ∧
        Architecture.FiniteClass s.model} : Region Bool Bool Bool Bool Bool 8)
      (fun s =>
        s.sampling {d | ∃ θ, (1 / 2 : ℝ) < |s.empRisk d θ - s.risk θ|} ≤
          ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * (8 : ℕ) * (1 / 2 : ℝ) ^ 2))) := by
  have hzeroOne : Objective.ZeroOne (shiftedAdversarialSetting 8).loss := rfl
  refine ⟨shiftedAdversarialSetting 8, shiftedAdversarialSetting_wellPosed 8,
    ⟨hzeroOne.bounded01, Finite.of_fintype Bool⟩, ?_⟩
  intro hle
  have hsub :
      {d : Fin 8 → Bool × Bool |
        ∀ θ, (shiftedAdversarialSetting 8).empRisk d θ = 0 ∧
          (shiftedAdversarialSetting 8).risk θ = 1} ⊆
      {d : Fin 8 → Bool × Bool |
        ∃ θ, (1 / 2 : ℝ) <
          |(shiftedAdversarialSetting 8).empRisk d θ - (shiftedAdversarialSetting 8).risk θ|} := by
    intro d hd
    refine ⟨true, ?_⟩
    rw [(hd true).1, (hd true).2]
    norm_num
  have h1le : (1 : ℝ≥0∞) ≤ (shiftedAdversarialSetting 8).sampling
      {d | ∃ θ, (1 / 2 : ℝ) <
        |(shiftedAdversarialSetting 8).empRisk d θ - (shiftedAdversarialSetting 8).risk θ|} := by
    rw [← shiftedAdversarialSetting_zero_emp_one_risk_ae 8]
    exact measure_mono hsub
  have hexp4 : (5 : ℝ) < Real.exp 4 := by
    have h := Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num)
    linarith
  have hpos4 : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
  have hbound : 2 * (Nat.card Bool : ℝ) * Real.exp (-2 * (8 : ℕ) * (1 / 2 : ℝ) ^ 2) < 1 := by
    have hcard : (Nat.card Bool : ℝ) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      norm_num
    rw [hcard]
    have hrew : -2 * ((8 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 = -4 := by norm_num
    rw [hrew, Real.exp_neg]
    have hinv : (Real.exp 4)⁻¹ < 1 / 4 := by
      rw [inv_lt_comm₀ hpos4 (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
    linarith
  have hlt1 :
      ENNReal.ofReal (2 * (Nat.card Bool : ℝ) * Real.exp (-2 * (8 : ℕ) * (1 / 2 : ℝ) ^ 2)) < 1 :=
    ENNReal.ofReal_lt_one.mpr hbound
  exact (hlt1.trans_le (h1le.trans hle)).false

/-! ## 5. Drop `Task.Deterministic` → Breaks Zero Bayes Risk -/

/-- Well-posed uniform `Bool` IID `0-1` setting with pure fair-coin label noise
(`Kernel.const Bool (uniformOn Set.univ)`): every predictor achieves population risk `1 / 2`. -/
def fairCoinNoisySetting (n : ℕ) : Setting Bool Bool Bool Bool Bool n where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.const Bool (uniformOn (Set.univ : Set Bool))
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (uniformOn (Set.univ : Set Bool))
      (Kernel.const Bool (uniformOn (Set.univ : Set Bool)))) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm n
  loss := stdBoolZeroOneLoss

theorem fairCoinNoisySetting_wellPosed (n : ℕ) :
    WellPosedSetting (fairCoinNoisySetting n) := by
  have hlawProb : IsProbabilityMeasure
      (dataLaw (uniformOn (Set.univ : Set Bool))
        (Kernel.const Bool (uniformOn (Set.univ : Set Bool)))) := by
    unfold dataLaw
    infer_instance
  refine
    { prob_population := by dsimp [fairCoinNoisySetting]; infer_instance
      markov_task := by dsimp [fairCoinNoisySetting]; infer_instance
      prob_sampling := by dsimp [fairCoinNoisySetting]; infer_instance
      prob_init := by dsimp [fairCoinNoisySetting, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [fairCoinNoisySetting, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

theorem fairCoinNoisySetting_predictor_risk (n : ℕ) (f : Bool → Bool) :
    StatLean.StatisticalLearning.risk (fairCoinNoisySetting n).law
      (fun g z => (fairCoinNoisySetting n).loss (g z.1) z.2) f = 1 / 2 := by
  have hlaw : (fairCoinNoisySetting n).law =
      (uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool)) := by
    unfold Setting.law dataLaw fairCoinNoisySetting
    exact Measure.compProd_const
  unfold StatLean.StatisticalLearning.risk
  rw [hlaw]
  have hint : Integrable (fun z : Bool × Bool => stdBoolZeroOneLoss (f z.1) z.2)
      ((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool))) :=
    Integrable.of_finite
  change ∫ z : Bool × Bool, stdBoolZeroOneLoss (f z.1) z.2
      ∂((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool))) = 1 / 2
  rw [integral_prod _ hint]
  have hinner : ∀ x : Bool,
      ∫ y : Bool, stdBoolZeroOneLoss (f x) y ∂(uniformOn (Set.univ : Set Bool)) = 1 / 2 := by
    intro x
    rw [integral_uniformOn_bool]
    cases f x <;> simp [stdBoolZeroOneLoss]
  simp_rw [hinner]
  rw [integral_uniformOn_bool]
  norm_num

theorem fairCoinNoisySetting_risk (n : ℕ) (θ : Bool) :
    (fairCoinNoisySetting n).risk θ = 1 / 2 :=
  fairCoinNoisySetting_predictor_risk n ((fairCoinNoisySetting n).model θ)

theorem fairCoinNoisySetting_bayesRisk (n : ℕ) :
    (fairCoinNoisySetting n).bayesRisk = 1 / 2 := by
  unfold Setting.bayesRisk StatLean.StatisticalLearning.bestRisk
  have himg :
      (StatLean.StatisticalLearning.risk (fairCoinNoisySetting n).law
          (fun g z => (fairCoinNoisySetting n).loss (g z.1) z.2) ''
        {f : Bool → Bool | Measurable f}) = {(1 / 2 : ℝ)} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, _, rfl⟩
      exact fairCoinNoisySetting_predictor_risk n f
    · rintro rfl
      exact ⟨id, measurable_id, fairCoinNoisySetting_predictor_risk n id⟩
  rw [himg, csInf_singleton]

/-- **Drop-one countermodel for `Task.Deterministic`**: dropping `Task.Deterministic` from
`Setting.bayesRisk_le_zero` breaks `s.bayesRisk ≤ 0` on a well-posed uniform IID `0-1` setting
with fair-coin label noise (`bayesRisk = 1 / 2`, `risk θ = 1 / 2` for every `θ`). -/
theorem disproved_zeroBayes_drop_deterministic (n : ℕ) :
    NativeSequentDisproved
      ({s : Setting Bool Bool Bool Bool Bool n |
        Population.Uniform s.population ∧
        Sampling.IID s.law s.sampling ∧
        Objective.ZeroOne s.loss} : Region Bool Bool Bool Bool Bool n)
      (fun s => s.bayesRisk ≤ 0) := by
  refine ⟨fairCoinNoisySetting n, fairCoinNoisySetting_wellPosed n, ⟨rfl, rfl, rfl⟩, ?_⟩
  dsimp only
  rw [fairCoinNoisySetting_bayesRisk n]
  norm_num

/-! ## 6. Drop `Population.Uniform` / Full Support → Breaks Global Task Identifiability -/

/-- Well-posed IID setting with Dirac population on `false` and constant-`false` task. -/
def diracPopConstSetting (n : ℕ) : Setting Bool Bool Bool Bool Bool n where
  population := Measure.dirac false
  task := Kernel.deterministic (fun _ : Bool => false) measurable_const
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (Measure.dirac false)
      (Kernel.deterministic (fun _ : Bool => false) measurable_const)) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm n
  loss := stdBoolZeroOneLoss

/-- Well-posed IID setting with Dirac population on `false` and identity task (`id false = false`,
so `dataLaw` and IID `sampling` match `diracPopConstSetting`, yet `task true` differs). -/
def diracPopIdSetting (n : ℕ) : Setting Bool Bool Bool Bool Bool n where
  population := Measure.dirac false
  task := Kernel.deterministic id measurable_id
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (Measure.dirac false) (Kernel.deterministic id measurable_id)) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm n
  loss := stdBoolZeroOneLoss

theorem diracPopConstSetting_wellPosed (n : ℕ) :
    WellPosedSetting (diracPopConstSetting n) := by
  have hprobD : IsProbabilityMeasure
      (dataLaw (Measure.dirac false)
        (Kernel.deterministic (fun _ : Bool => false) measurable_const)) := by
    unfold dataLaw
    infer_instance
  refine
    { prob_population := by dsimp [diracPopConstSetting]; infer_instance
      markov_task := by dsimp [diracPopConstSetting]; infer_instance
      prob_sampling := by dsimp [diracPopConstSetting]; infer_instance
      prob_init := by dsimp [diracPopConstSetting, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [diracPopConstSetting, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

theorem diracPopIdSetting_wellPosed (n : ℕ) :
    WellPosedSetting (diracPopIdSetting n) := by
  have hprobD : IsProbabilityMeasure
      (dataLaw (Measure.dirac false) (Kernel.deterministic id measurable_id)) := by
    unfold dataLaw
    infer_instance
  refine
    { prob_population := by dsimp [diracPopIdSetting]; infer_instance
      markov_task := by dsimp [diracPopIdSetting]; infer_instance
      prob_sampling := by dsimp [diracPopIdSetting]; infer_instance
      prob_init := by dsimp [diracPopIdSetting, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [diracPopIdSetting, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

theorem diracPop_sampling_eq (n : ℕ) :
    (diracPopConstSetting n).sampling = (diracPopIdSetting n).sampling := by
  have hdata :
      dataLaw (Measure.dirac false)
        (Kernel.deterministic (fun _ : Bool => false) measurable_const) =
      dataLaw (Measure.dirac false)
        (Kernel.deterministic id measurable_id) := by
    unfold dataLaw
    apply Measure.compProd_congr
    rw [Filter.EventuallyEq, ae_dirac_iff]
    · simp [Kernel.deterministic_apply]
    · exact MeasurableSet.of_discrete
  show StatLean.StatisticalLearning.sampleLaw _ n = StatLean.StatisticalLearning.sampleLaw _ n
  rw [hdata]

theorem diracPop_task_ne (n : ℕ) :
    (diracPopConstSetting n).task ≠ (diracPopIdSetting n).task := by
  intro heq
  have htrue := congrArg (fun κ : Kernel Bool Bool => κ true {true}) heq
  simp [diracPopConstSetting, diracPopIdSetting, Kernel.deterministic_apply] at htrue

/-- **Drop-one countermodel for `Population.Uniform` / full support**: dropping full support
from `Regions.identifiable_task_of_uniform` breaks global task identifiability even on well-posed
IID probability settings with deterministic tasks. -/
theorem disproved_identifiability_drop_fullSupport (n : ℕ) :
    NativeSequentDisproved
      ({s : Setting Bool Bool Bool Bool Bool n |
        Sampling.IID s.law s.sampling ∧
        Population.Probability s.population ∧
        IsMarkovKernel s.task} : Region Bool Bool Bool Bool Bool n)
      (fun s =>
        ∀ s' : Setting Bool Bool Bool Bool Bool n,
          WellPosedSetting s' →
          s' ∈ ({t : Setting Bool Bool Bool Bool Bool n |
            Sampling.IID t.law t.sampling ∧
            Population.Probability t.population ∧
            IsMarkovKernel t.task} : Region Bool Bool Bool Bool Bool n) →
          s.sampling = s'.sampling →
          s.task = s'.task) := by
  refine ⟨diracPopConstSetting n, diracPopConstSetting_wellPosed n, ?_, ?_⟩
  · exact ⟨rfl, (diracPopConstSetting_wellPosed n).prob_population,
      (diracPopConstSetting_wellPosed n).markov_task⟩
  · intro hall
    have hmem2 : diracPopIdSetting n ∈
        ({t : Setting Bool Bool Bool Bool Bool n |
          Sampling.IID t.law t.sampling ∧
          Population.Probability t.population ∧
          IsMarkovKernel t.task} : Region Bool Bool Bool Bool Bool n) :=
      ⟨rfl, (diracPopIdSetting_wellPosed n).prob_population,
        (diracPopIdSetting_wellPosed n).markov_task⟩
    exact diracPop_task_ne n
      (hall (diracPopIdSetting n) (diracPopIdSetting_wellPosed n) hmem2 (diracPop_sampling_eq n))

/-- Direct refutation of `Pillars.Identifiable` on the probability-population IID region without
the `Population.Uniform` full-support hypothesis. -/
theorem not_identifiable_task_drop_uniform (n : ℕ) :
    ¬ Pillars.Identifiable
      ({s : Setting Bool Bool Bool Bool Bool n |
        Sampling.IID s.law s.sampling ∧
        Population.Probability s.population ∧
        IsMarkovKernel s.task} : Region Bool Bool Bool Bool Bool n)
      (fun s => s.task) := by
  intro hid
  have h1 : diracPopConstSetting n ∈
      ({t : Setting Bool Bool Bool Bool Bool n |
        Sampling.IID t.law t.sampling ∧
        Population.Probability t.population ∧
        IsMarkovKernel t.task} : Region Bool Bool Bool Bool Bool n) :=
    ⟨rfl, (diracPopConstSetting_wellPosed n).prob_population,
      (diracPopConstSetting_wellPosed n).markov_task⟩
  have h2 : diracPopIdSetting n ∈
      ({t : Setting Bool Bool Bool Bool Bool n |
        Sampling.IID t.law t.sampling ∧
        Population.Probability t.population ∧
        IsMarkovKernel t.task} : Region Bool Bool Bool Bool Bool n) :=
    ⟨rfl, (diracPopIdSetting_wellPosed n).prob_population,
      (diracPopIdSetting_wellPosed n).markov_task⟩
  exact diracPop_task_ne n (hid _ h1 _ h2 (diracPop_sampling_eq n))

/-! ## 7. Drop `WellPosedSetting` (`IsProbabilityMeasure`) → Measure Scaling & Bochner Junk -/

/-- Unfenced setting whose population has total mass `2` (violating `IsProbabilityMeasure`),
giving `risk = 2 > 1` even under `Objective.ZeroOne` / `Objective.Bounded01`. -/
def scaledMeasureSetting : Setting Bool Bool Bool Bool Bool 1 where
  population := (2 : ℝ≥0∞) • Measure.dirac true
  task := Kernel.deterministic (fun _ : Bool => true) measurable_const
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw ((2 : ℝ≥0∞) • Measure.dirac true)
      (Kernel.deterministic (fun _ : Bool => true) measurable_const)) 1
  model := fun _ _ => false
  algorithm := stdBoolAlgorithm 1
  loss := stdBoolZeroOneLoss

theorem scaledMeasureSetting_risk (θ : Bool) : scaledMeasureSetting.risk θ = 2 := by
  have hdet : Task.Deterministic scaledMeasureSetting.task (fun _ : Bool => true) :=
    fun x => Kernel.deterministic_apply measurable_const x
  have hfin : IsFiniteMeasure scaledMeasureSetting.population :=
    ⟨by dsimp [scaledMeasureSetting]; simp⟩
  rw [scaledMeasureSetting.risk_eq_integral hdet (measurable_of_countable _)]
  change ∫ x : Bool, stdBoolZeroOneLoss false true ∂((2 : ℝ≥0∞) • Measure.dirac true) = 2
  rw [integral_smul_measure, integral_dirac]
  simp [stdBoolZeroOneLoss]

/-- **Drop-one countermodel for `WellPosedSetting` (`IsProbabilityMeasure`)**: without the
probability-measure guard, a scaled population measure yields `risk > 1` even though
`Objective.Bounded01`, `Objective.ZeroOne`, `Task.Deterministic`, `Sampling.IID`, and
`Architecture.FiniteClass` all hold. -/
theorem disproved_risk_le_one_drop_prob :
    ∃ s : Setting Bool Bool Bool Bool Bool 1,
      Objective.Bounded01 s.loss ∧
      Objective.ZeroOne s.loss ∧
      Task.Deterministic s.task (fun _ : Bool => true) ∧
      Sampling.IID s.law s.sampling ∧
      Architecture.FiniteClass s.model ∧
      ¬ (∀ θ, s.risk θ ≤ 1) := by
  refine ⟨scaledMeasureSetting, ?_, rfl, ?_, rfl, Finite.of_fintype Bool, ?_⟩
  · exact (show Objective.ZeroOne scaledMeasureSetting.loss from rfl).bounded01
  · exact fun x => Kernel.deterministic_apply measurable_const x
  · intro hle
    have h1 := hle true
    rw [scaledMeasureSetting_risk true] at h1
    norm_num at h1

/-- Unfenced infinite-measure setting (`Measure.count` on `ℕ`, constant `1` loss) demonstrating
Mathlib's Bochner `0`-junk vs. `ennRisk = ⊤` (`Assumptions/Generative/WellPosed.lean`). -/
def infiniteMeasureJunkSetting : Setting ℕ Bool Bool Unit Unit 0 where
  population := Measure.count
  task := Kernel.deterministic (fun _ : ℕ => false) measurable_const
  sampling := Measure.dirac (fun i : Fin 0 => i.elim0)
  model := fun _ _ => false
  algorithm :=
    { init := Measure.dirac ()
      step := fun _ _ u => Measure.dirac u
      params := id }
  loss := fun _ _ => 1

/-- Under `Measure.count` on `ℕ` with identically-`1` `Bounded01` loss, Bochner `s.risk` silently
returns `0` (junk value from non-integrability), whereas `ennRisk` honestly evaluates to `⊤`. -/
theorem bochner_zero_junk_vs_ennRisk_top :
    Objective.Bounded01 infiniteMeasureJunkSetting.loss ∧
    infiniteMeasureJunkSetting.risk () = 0 ∧
    ennRisk infiniteMeasureJunkSetting () = ⊤ := by
  have hlaw_univ : infiniteMeasureJunkSetting.law Set.univ = ⊤ := by
    have hdet : Task.Deterministic infiniteMeasureJunkSetting.task (fun _ : ℕ => false) :=
      fun x => Kernel.deterministic_apply measurable_const x
    have hsf : SFinite infiniteMeasureJunkSetting.population := by
      dsimp [infiniteMeasureJunkSetting]
      infer_instance
    rw [infiniteMeasureJunkSetting.law_eq_map hdet]
    have hφ : Measurable (fun x : ℕ => (x, false)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ]
    change Measure.count (Set.univ : Set ℕ) = ⊤
    exact Measure.count_apply_infinite Set.infinite_univ
  refine ⟨fun _ _ => by dsimp [infiniteMeasureJunkSetting]; exact ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
  · unfold Setting.risk StatLean.StatisticalLearning.risk Setting.pointLoss
    change ∫ _ : ℕ × Bool, (1 : ℝ) ∂infiniteMeasureJunkSetting.law = 0
    rw [integral_const, Measure.real, hlaw_univ, ENNReal.toReal_top, zero_smul]
  · unfold ennRisk Setting.pointLoss
    change ∫⁻ _ : ℕ × Bool, ENNReal.ofReal (1 : ℝ) ∂infiniteMeasureJunkSetting.law = ⊤
    rw [ENNReal.ofReal_one, lintegral_const, one_mul, hlaw_univ]

end OpenTheory.Generative
