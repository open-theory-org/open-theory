import Objects.Setup
import Objects.Derived
import Objects.Metrics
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
import Theorems.Generalization.Statistics
import Theorems.Bridge.Transfer

/-! # Drop-One Minimality Countermodels on `Objects.BatchSetup` (`Theorems/Witnesses/Countermodels.lean`)

Layer 5 (`Theorems.Witnesses.Countermodels`) upgrades legacy `Theory/Generative/Countermodels.lean`
directly onto Layer 2–5 primitives — reusing Layer 3 `Assumptions.Witnesses` carriers
(`WellPosedSequentDisproved`, `unboundedLossSetup`, `shiftedAdversarialSetup`,
`fairCoinNoisySetup`, `diracPopConstSetup`, `diracPopIdSetup`, `infiniteMeasureJunkSetup`,
`bochner_zero_junk_vs_ennRisk_top`) with **ZERO duplication** and certifying `Problems.NoGo`
refutations across `Identifiability`, `Generalization`, `Bridge`, and `WellPosed` guards:

1. **Drop `Objective.Bounded01` → Breaks Hoeffding Uniform Deviation**
   (`disproved_hoeffding_drop_bounded01`, `noGo_hoeffding_drop_bounded01`);
2. **Drop `Sampling.IID` → Breaks Generalization & Uniform Deviation**
   (`disproved_gen_drop_iid`, `noGo_gen_drop_iid`, `shiftedAdversarialSetup_zero_emp_one_risk_ae`);
3. **Drop `Task.Deterministic` → Breaks Zero Bayes Risk (`ennBayesRisk = 1 / 2 > 0`)**
   (`disproved_zeroBayes_drop_deterministic`, `noGo_zeroBayes_drop_deterministic`,
   `fairCoinNoisySetup_realRisk`, `fairCoinNoisySetup_ennBayesRisk`);
4. **Drop `Population.Uniform` / Full Support → Breaks Global Task Identifiability**
   (`disproved_identifiability_drop_fullSupport`, `not_identifiable_task_drop_uniform`);
5. **Drop `0 < n` → Breaks Global Task Identifiability Even Under `Uniform` + `IID`**
   (`disproved_identifiability_drop_n_pos`, `not_identifiable_task_drop_n_pos`);
6. **Drop `WellPosed` (`IsProbabilityMeasure`) → Scaled Measure Risk Explosion (`risk = 2 > 1`)**
   (`scaledMeasureSetup`, `disproved_risk_le_one_drop_prob`, `noGo_risk_le_one_drop_prob`);
7. **Drop `WellPosed` (`IsProbabilityMeasure`) → Infinite-Measure Bochner Zero-Junk vs. `ennRisk = ⊤`**
   (`bochner_zero_junk_vs_ennRisk_top_countermodel`, `noGo_ennRisk_ne_top_drop_prob`);
8. **Drop `MetricRegularity` → Breaks `NearDetTask ε A ∩ NearDetTask ε B ⊆ NearDetTask ε (A ∩ B)`**
   (`disproved_near_inter_drop_metricRegularity`, `noGo_near_inter_drop_metricRegularity`);
9. **First-Class `NoGo` `TheoremFamily` Exports & Kernel-Checked Upward `Dominates` Edges**.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Witnesses
open OpenTheory.Problems
open OpenTheory.Theorems.Identifiability
open OpenTheory.Theorems.Generalization.Statistics
open OpenTheory.Theorems.Bridge
open scoped ENNReal BigOperators

namespace OpenTheory.Theorems.Witnesses.Countermodels

/-! ## Section 1: Disproof-to-`NoGo` Bridge & Exact `Bool` Integration Helpers -/

section Helpers

/-- Any `WellPosedSequentDisproved R C` immediately certifies `Problems.NoGo R C` and
`Problems.NoGo (R ∩ {s | s.WellPosed}) C`. -/
theorem wellPosedSequentDisproved_implies_noGo {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace Θ] [MeasurableSpace D]
    {R : Region X Y O Θ U T D} {C : Setup X Y O Θ U T D → Prop}
    (hd : WellPosedSequentDisproved R C) :
    NoGo R C ∧ NoGo (R ∩ {s | s.WellPosed}) C := by
  obtain ⟨s, hs, hwp, hnc⟩ := hd
  exact ⟨NoGo.of_counterexample hs hnc, NoGo.of_counterexample ⟨hs, hwp⟩ hnc⟩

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

end Helpers

/-! ## Section 2: Countermodel 1 — Drop `Objective.Bounded01` → Breaks Hoeffding Uniform Deviation -/

section DropBounded01

theorem unboundedLossSetup_realRisk (θ : Bool) : realRisk unboundedLossSetup θ = 5 := by
  have hdet : Task.Deterministic unboundedLossSetup.world.task id :=
    fun x => Kernel.deterministic_apply measurable_id x
  have hsf : SFinite unboundedLossSetup.world.population := by
    dsimp [unboundedLossSetup]
    infer_instance
  rw [realRisk_eq_integral unboundedLossSetup hdet (measurable_of_countable _)]
  change ∫ x : Bool, (if x then (10 : ℝ) else 0) ∂(uniformOn (Set.univ : Set Bool)) = 5
  rw [integral_uniformOn_bool]
  norm_num

theorem unboundedLossSetup_dev_gt_two (d : Fin 1 → Bool × Bool) (θ : Bool) :
    (2 : ℝ) < |realEmpRisk unboundedLossSetup d θ - realRisk unboundedLossSetup θ| := by
  rw [unboundedLossSetup_realRisk]
  unfold realEmpRisk StatLean.StatisticalLearning.empRisk pointLossReal pointLoss
  simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
  change (2 : ℝ) < |((if (d 0).2 then (10 : ℝ) else 0 : ℝ) : EReal).toReal - 5|
  rw [EReal.toReal_coe]
  cases (d 0).2 <;> norm_num

/-- **Countermodel 1 (Drop `Objective.Bounded01`)**: dropping `Objective.Bounded01` from
`Statistics.uniformDeviation_le` breaks the `[0, 1]` Hoeffding bound `2 |Θ| exp (-2 n ε²)` at
`n = 1, ε = 2` on the well-posed IID finite-architecture setup `unboundedLossSetup`. -/
theorem disproved_hoeffding_drop_bounded01 :
    WellPosedSequentDisproved
      ({s : BatchSetup Bool Bool Bool Bool Bool 1 |
        Sampling.IID (dataLaw s) s.sampling ∧
        Architecture.FiniteClass s.model} : BatchRegion Bool Bool Bool Bool Bool 1)
      (fun s =>
        s.sampling {d | ∃ θ, (2 : ℝ) < |realEmpRisk s d θ - realRisk s θ|} ≤
          ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * (1 : ℕ) * (2 : ℝ) ^ 2))) := by
  refine ⟨unboundedLossSetup, ⟨rfl, Finite.of_fintype Bool⟩, unboundedLossSetup_wellPosed, ?_⟩
  intro hle
  have hprob : IsProbabilityMeasure unboundedLossSetup.sampling :=
    unboundedLossSetup_wellPosed.prob_sampling
  have huniv :
      {d : Fin 1 → Bool × Bool |
        ∃ θ, (2 : ℝ) < |realEmpRisk unboundedLossSetup d θ - realRisk unboundedLossSetup θ|} =
      Set.univ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨true, unboundedLossSetup_dev_gt_two d true⟩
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
  have hlt1 :
      ENNReal.ofReal (2 * (Nat.card Bool : ℝ) * Real.exp (-2 * (1 : ℕ) * (2 : ℝ) ^ 2)) < 1 :=
    ENNReal.ofReal_lt_one.mpr hbound
  exact (hlt1.trans_le hle).false

/-- `Problems.NoGo` form of Countermodel 1 (dropping `Objective.Bounded01`). -/
theorem noGo_hoeffding_drop_bounded01 :
    NoGo
      ({s : BatchSetup Bool Bool Bool Bool Bool 1 |
        Sampling.IID (dataLaw s) s.sampling ∧
        Architecture.FiniteClass s.model} : BatchRegion Bool Bool Bool Bool Bool 1)
      (fun s =>
        s.sampling {d | ∃ θ, (2 : ℝ) < |realEmpRisk s d θ - realRisk s θ|} ≤
          ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * (1 : ℕ) * (2 : ℝ) ^ 2))) :=
  (wellPosedSequentDisproved_implies_noGo disproved_hoeffding_drop_bounded01).1

end DropBounded01

/-! ## Section 3: Countermodel 2 — Drop `Sampling.IID` → Breaks Generalization & Uniform Deviation -/

section DropIID

theorem shiftedAdversarialSetup_realRisk (n : ℕ) (θ : Bool) :
    realRisk (shiftedAdversarialSetup n) θ = 1 := by
  have hdet : Task.Deterministic (shiftedAdversarialSetup n).world.task (fun _ : Bool => true) :=
    fun x => Kernel.deterministic_apply measurable_const x
  have hsf : SFinite (shiftedAdversarialSetup n).world.population := by
    dsimp [shiftedAdversarialSetup]
    infer_instance
  rw [realRisk_eq_integral (shiftedAdversarialSetup n) hdet (measurable_of_countable _)]
  change ∫ _ : Bool, (stdBoolZeroOneLoss false true).toReal ∂(Measure.dirac true) = 1
  rw [integral_dirac]
  simp [stdBoolZeroOneLoss]

theorem shiftedAdversarialSetup_realEmpRisk_zero (n : ℕ) (θ : Bool) :
    realEmpRisk (shiftedAdversarialSetup n) (fun _ : Fin n => (false, false)) θ = 0 := by
  unfold realEmpRisk StatLean.StatisticalLearning.empRisk pointLossReal pointLoss
  simp [shiftedAdversarialSetup, stdBoolZeroOneLoss]

/-- Under adversarial/shifted sampling, empirical risk is `0` while population risk is `1` with
probability `1`. -/
theorem shiftedAdversarialSetup_zero_emp_one_risk_ae (n : ℕ) :
    (shiftedAdversarialSetup n).sampling
      {d | ∀ θ, realEmpRisk (shiftedAdversarialSetup n) d θ = 0 ∧
        realRisk (shiftedAdversarialSetup n) θ = 1} = 1 := by
  change Measure.dirac (fun _ : Fin n => (false, false)) _ = 1
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hmem : (fun _ : Fin n => (false, false)) ∈
      {d : Fin n → Bool × Bool |
        ∀ θ, realEmpRisk (shiftedAdversarialSetup n) d θ = 0 ∧
          realRisk (shiftedAdversarialSetup n) θ = 1} :=
    fun θ => ⟨shiftedAdversarialSetup_realEmpRisk_zero n θ, shiftedAdversarialSetup_realRisk n θ⟩
  rw [Set.indicator_of_mem hmem]
  rfl

/-- **Countermodel 2 (Drop `Sampling.IID`)**: dropping `Sampling.IID` from
`Statistics.uniformDeviation_le` breaks the `[0, 1]` Hoeffding bound (here `n = 8, ε = 1 / 2`)
on the well-posed bounded-`0-1` finite-class setup `shiftedAdversarialSetup 8`. -/
theorem disproved_gen_drop_iid :
    WellPosedSequentDisproved
      ({s : BatchSetup Bool Bool Bool Bool Bool 8 |
        Objective.Bounded01 s.loss ∧
        Architecture.FiniteClass s.model} : BatchRegion Bool Bool Bool Bool Bool 8)
      (fun s =>
        s.sampling {d | ∃ θ, (1 / 2 : ℝ) < |realEmpRisk s d θ - realRisk s θ|} ≤
          ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * (8 : ℕ) * (1 / 2 : ℝ) ^ 2))) := by
  have hzeroOne : Objective.ZeroOne (shiftedAdversarialSetup 8).loss := rfl
  refine ⟨shiftedAdversarialSetup 8, ⟨hzeroOne.bounded01, Finite.of_fintype Bool⟩,
    shiftedAdversarialSetup_wellPosed 8, ?_⟩
  intro hle
  have hsub :
      {d : Fin 8 → Bool × Bool |
        ∀ θ, realEmpRisk (shiftedAdversarialSetup 8) d θ = 0 ∧
          realRisk (shiftedAdversarialSetup 8) θ = 1} ⊆
      {d : Fin 8 → Bool × Bool |
        ∃ θ, (1 / 2 : ℝ) <
          |realEmpRisk (shiftedAdversarialSetup 8) d θ - realRisk (shiftedAdversarialSetup 8) θ|} := by
    intro d hd
    refine ⟨true, ?_⟩
    rw [(hd true).1, (hd true).2]
    norm_num
  have h1le : (1 : ℝ≥0∞) ≤ (shiftedAdversarialSetup 8).sampling
      {d | ∃ θ, (1 / 2 : ℝ) <
        |realEmpRisk (shiftedAdversarialSetup 8) d θ - realRisk (shiftedAdversarialSetup 8) θ|} := by
    rw [← shiftedAdversarialSetup_zero_emp_one_risk_ae 8]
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

/-- `Problems.NoGo` form of Countermodel 2 (dropping `Sampling.IID`). -/
theorem noGo_gen_drop_iid :
    NoGo
      ({s : BatchSetup Bool Bool Bool Bool Bool 8 |
        Objective.Bounded01 s.loss ∧
        Architecture.FiniteClass s.model} : BatchRegion Bool Bool Bool Bool Bool 8)
      (fun s =>
        s.sampling {d | ∃ θ, (1 / 2 : ℝ) < |realEmpRisk s d θ - realRisk s θ|} ≤
          ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * (8 : ℕ) * (1 / 2 : ℝ) ^ 2))) :=
  (wellPosedSequentDisproved_implies_noGo disproved_gen_drop_iid).1

end DropIID

/-! ## Section 4: Countermodel 3 — Drop `Task.Deterministic` → Breaks Zero Bayes Risk -/

section DropDeterministic

private lemma fairCoinNoisySetup_dataLaw (n : ℕ) :
    dataLaw (fairCoinNoisySetup n) =
      (uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool)) := by
  unfold dataLaw World.dataLaw fairCoinNoisySetup
  exact Measure.compProd_const

theorem fairCoinNoisySetup_predictor_realRisk (n : ℕ) (f : Bool → Bool) :
    StatLean.StatisticalLearning.risk (dataLaw (fairCoinNoisySetup n))
      (fun g z => ((fairCoinNoisySetup n).loss (g z.1) z.2).toReal) f = 1 / 2 := by
  unfold StatLean.StatisticalLearning.risk
  rw [fairCoinNoisySetup_dataLaw]
  have hint : Integrable (fun z : Bool × Bool => (stdBoolZeroOneLoss (f z.1) z.2).toReal)
      ((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool))) :=
    Integrable.of_finite
  change ∫ z : Bool × Bool, (stdBoolZeroOneLoss (f z.1) z.2).toReal
      ∂((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool))) = 1 / 2
  rw [integral_prod _ hint]
  have hinner : ∀ x : Bool,
      ∫ y : Bool, (stdBoolZeroOneLoss (f x) y).toReal ∂(uniformOn (Set.univ : Set Bool)) = 1 / 2 := by
    intro x
    rw [integral_uniformOn_bool]
    cases f x <;> simp [stdBoolZeroOneLoss]
  simp_rw [hinner]
  rw [integral_uniformOn_bool]
  norm_num

theorem fairCoinNoisySetup_realRisk (n : ℕ) (θ : Bool) :
    realRisk (fairCoinNoisySetup n) θ = 1 / 2 :=
  fairCoinNoisySetup_predictor_realRisk n ((fairCoinNoisySetup n).model θ)

theorem fairCoinNoisySetup_predictor_ennRisk (n : ℕ) (f : Bool → Bool) :
    (∫⁻ z, ((fairCoinNoisySetup n).loss (f z.1) z.2).toENNReal ∂dataLaw (fairCoinNoisySetup n)) =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [fairCoinNoisySetup_dataLaw]
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
  have h1 : EReal.toENNReal (1 : EReal) = 1 := by
    rw [← EReal.coe_ennreal_one]
    exact EReal.toENNReal_coe
  have hinner : ∀ x : Bool,
      ∫⁻ y : Bool, (stdBoolZeroOneLoss (f x) y).toENNReal ∂(uniformOn (Set.univ : Set Bool)) =
        (2 : ℝ≥0∞)⁻¹ := by
    intro x
    rw [lintegral_fintype, Fintype.sum_bool]
    rw [uniformOn_bool_singleton false, uniformOn_bool_singleton true]
    cases f x <;> simp [stdBoolZeroOneLoss, h1]
  change ∫⁻ x : Bool,
      (∫⁻ y : Bool, (stdBoolZeroOneLoss (f x) y).toENNReal ∂(uniformOn (Set.univ : Set Bool)))
      ∂(uniformOn (Set.univ : Set Bool)) = (2 : ℝ≥0∞)⁻¹
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

theorem fairCoinNoisySetup_ennBayesRisk (n : ℕ) :
    ennBayesRisk (fairCoinNoisySetup n) = (2 : ℝ≥0∞)⁻¹ := by
  unfold ennBayesRisk
  have hval : ∀ g : {g : Bool → Bool // Measurable g},
      (∫⁻ z, ((fairCoinNoisySetup n).loss (g.val z.1) z.2).toENNReal
          ∂dataLaw (fairCoinNoisySetup n)) = (2 : ℝ≥0∞)⁻¹ :=
    fun g => fairCoinNoisySetup_predictor_ennRisk n g.val
  simp_rw [hval]
  have hne : Nonempty {g : Bool → Bool // Measurable g} := ⟨⟨id, measurable_id⟩⟩
  exact ciInf_const

/-- **Countermodel 3 (Drop `Task.Deterministic`)**: dropping `Task.Deterministic` breaks zero
Bayes risk (`ennBayesRisk s = 0`) on the well-posed uniform IID `0-1` setup `fairCoinNoisySetup n`
(where `ennBayesRisk = 1 / 2 > 0` and `realRisk θ = 1 / 2` for every `θ`). -/
theorem disproved_zeroBayes_drop_deterministic (n : ℕ) :
    WellPosedSequentDisproved
      ({s : BatchSetup Bool Bool Bool Bool Bool n |
        Population.Uniform s.world.population ∧
        Sampling.IID (dataLaw s) s.sampling ∧
        Objective.ZeroOne s.loss} : BatchRegion Bool Bool Bool Bool Bool n)
      (fun s => ennBayesRisk s = 0) := by
  refine ⟨fairCoinNoisySetup n, ⟨rfl, rfl, rfl⟩, fairCoinNoisySetup_wellPosed n, ?_⟩
  dsimp only
  rw [fairCoinNoisySetup_ennBayesRisk n]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top

/-- `Problems.NoGo` form of Countermodel 3 (dropping `Task.Deterministic`). -/
theorem noGo_zeroBayes_drop_deterministic (n : ℕ) :
    NoGo
      ({s : BatchSetup Bool Bool Bool Bool Bool n |
        Population.Uniform s.world.population ∧
        Sampling.IID (dataLaw s) s.sampling ∧
        Objective.ZeroOne s.loss} : BatchRegion Bool Bool Bool Bool Bool n)
      (fun s => ennBayesRisk s = 0) :=
  (wellPosedSequentDisproved_implies_noGo (disproved_zeroBayes_drop_deterministic n)).1

end DropDeterministic

/-! ## Section 5: Countermodel 4 — Drop `Population.Uniform` / Full Support → Breaks Global Task Identifiability -/

section DropFullSupport

/-- **Countermodel 4 (Drop Full Support / `Population.Uniform`)**: dropping full support from
`Theorems.Identifiability.identifiable_task_of_fullSupport` breaks global task identifiability even
on well-posed IID probability setups with deterministic tasks (`diracPopConstSetup n` vs
`diracPopIdSetup n`). -/
theorem disproved_identifiability_drop_fullSupport (n : ℕ) :
    WellPosedSequentDisproved
      (iidProbMarkovRegion Bool Bool Bool Bool Bool n)
      (fun s =>
        ∀ s' ∈ iidProbMarkovRegion Bool Bool Bool Bool Bool n,
          s'.WellPosed → s.sampling = s'.sampling → s.world.task = s'.world.task) := by
  refine ⟨diracPopConstSetup n,
    ⟨rfl, (diracPopConstSetup_wellPosed n).prob_population,
      (diracPopConstSetup_wellPosed n).markov_task⟩,
    diracPopConstSetup_wellPosed n, ?_⟩
  intro hall
  have hmem2 : diracPopIdSetup n ∈ iidProbMarkovRegion Bool Bool Bool Bool Bool n :=
    ⟨rfl, (diracPopIdSetup_wellPosed n).prob_population,
      (diracPopIdSetup_wellPosed n).markov_task⟩
  exact diracPopSetup_task_ne n
    (hall (diracPopIdSetup n) hmem2 (diracPopIdSetup_wellPosed n) (diracPopSetup_sampling_eq n))

/-- Direct refutation of `Problems.Identifiable` on `iidProbMarkovRegion` without full support. -/
theorem not_identifiable_task_drop_uniform (n : ℕ) :
    ¬ Identifiable (iidProbMarkovRegion Bool Bool Bool Bool Bool n) (fun s => s.world.task) := by
  intro hid
  have h1 : diracPopConstSetup n ∈ iidProbMarkovRegion Bool Bool Bool Bool Bool n :=
    ⟨rfl, (diracPopConstSetup_wellPosed n).prob_population,
      (diracPopConstSetup_wellPosed n).markov_task⟩
  have h2 : diracPopIdSetup n ∈ iidProbMarkovRegion Bool Bool Bool Bool Bool n :=
    ⟨rfl, (diracPopIdSetup_wellPosed n).prob_population,
      (diracPopIdSetup_wellPosed n).markov_task⟩
  exact diracPopSetup_task_ne n (hid _ h1 _ h2 (diracPopSetup_sampling_eq n))

/-- `Problems.NoGo` form of Countermodel 4 against `identifiableSpec` on `iidProbMarkovRegion`. -/
theorem noGo_identifiability_drop_fullSupport (n : ℕ) :
    NoGo (identifiableSpec (iidProbMarkovRegion Bool Bool Bool Bool Bool n)
      (fun s => s.world.task)).region
      (identifiableSpec (iidProbMarkovRegion Bool Bool Bool Bool Bool n)
      (fun s => s.world.task)).conclusion := by
  intro hholds
  exact not_identifiable_task_drop_uniform n hholds

end DropFullSupport

/-! ## Section 6: Countermodel 5 — Drop `0 < n` → Breaks Task Identifiability Even Under `Uniform` + `IID` -/

section DropNPos

/-- Well-posed uniform-population IID batch setup at `n = 0` with constant-`false` task (same
empty-tuple sampling law as `stdUniformIIDSetup 0` yet distinct task kernel). -/
def uniformConstZeroSetup : BatchSetup Bool Bool Bool Bool Bool 0 where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic (fun _ : Bool => false) measurable_const }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set Bool)) ⊗ₘ
      Kernel.deterministic (fun _ : Bool => false) measurable_const) 0
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin 0 → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem uniformConstZeroSetup_wellPosed : uniformConstZeroSetup.WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set Bool)) ⊗ₘ
        Kernel.deterministic (fun _ : Bool => false) measurable_const) :=
    inferInstance
  refine
    { prob_population := by dsimp [uniformConstZeroSetup]; infer_instance
      markov_task := by dsimp [uniformConstZeroSetup]; infer_instance
      prob_sampling := by dsimp [uniformConstZeroSetup]; infer_instance
      prob_init := by dsimp [uniformConstZeroSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

theorem uniformConstZero_sampling_eq :
    uniformConstZeroSetup.sampling = (stdUniformIIDSetup 0).sampling := by
  have hprob₁ : IsProbabilityMeasure uniformConstZeroSetup.sampling :=
    uniformConstZeroSetup_wellPosed.prob_sampling
  have hprob₂ : IsProbabilityMeasure (stdUniformIIDSetup 0).sampling :=
    (stdUniformIIDSetup_wellPosed 0).prob_sampling
  ext s _
  by_cases hmem : (Fin.elim0 : Fin 0 → Bool × Bool) ∈ s
  · have huniv : s = Set.univ := by
      ext f
      simp only [Set.mem_univ, iff_true]
      have hf : f = Fin.elim0 := funext fun i => i.elim0
      rwa [hf]
    rw [huniv, measure_univ, measure_univ]
  · have hemp : s = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hf
      have heq : f = Fin.elim0 := funext fun i => i.elim0
      exact hmem (heq ▸ hf)
    rw [hemp, measure_empty, measure_empty]

theorem uniformConstZero_task_ne :
    uniformConstZeroSetup.world.task ≠ (stdUniformIIDSetup 0).world.task := by
  intro heq
  have htrue := congrArg (fun κ : Kernel Bool Bool => κ true {true}) heq
  simp [uniformConstZeroSetup, stdUniformIIDSetup, Kernel.deterministic_apply] at htrue

/-- **Countermodel 5 (Drop `0 < n`)**: dropping `hn : 0 < n` from
`Theorems.Identifiability.identifiable_task_of_uniform` breaks global task identifiability even on
well-posed uniform-population IID setups (`n = 0`). -/
theorem disproved_identifiability_drop_n_pos :
    WellPosedSequentDisproved
      (iidUniformMarkovRegion Bool Bool Bool Bool Bool 0)
      (fun s =>
        ∀ s' ∈ iidUniformMarkovRegion Bool Bool Bool Bool Bool 0,
          s'.WellPosed → s.sampling = s'.sampling → s.world.task = s'.world.task) := by
  refine ⟨uniformConstZeroSetup,
    ⟨rfl, rfl, uniformConstZeroSetup_wellPosed.markov_task⟩,
    uniformConstZeroSetup_wellPosed, ?_⟩
  intro hall
  have hmem2 : stdUniformIIDSetup 0 ∈ iidUniformMarkovRegion Bool Bool Bool Bool Bool 0 :=
    ⟨stdUniformIIDSetup_iid 0, stdUniformIIDSetup_uniform 0,
      (stdUniformIIDSetup_wellPosed 0).markov_task⟩
  exact uniformConstZero_task_ne
    (hall (stdUniformIIDSetup 0) hmem2 (stdUniformIIDSetup_wellPosed 0) uniformConstZero_sampling_eq)

/-- Direct refutation of `Problems.Identifiable` on `iidUniformMarkovRegion` at `n = 0`. -/
theorem not_identifiable_task_drop_n_pos :
    ¬ Identifiable (iidUniformMarkovRegion Bool Bool Bool Bool Bool 0) (fun s => s.world.task) := by
  intro hid
  have h1 : uniformConstZeroSetup ∈ iidUniformMarkovRegion Bool Bool Bool Bool Bool 0 :=
    ⟨rfl, rfl, uniformConstZeroSetup_wellPosed.markov_task⟩
  have h2 : stdUniformIIDSetup 0 ∈ iidUniformMarkovRegion Bool Bool Bool Bool Bool 0 :=
    ⟨stdUniformIIDSetup_iid 0, stdUniformIIDSetup_uniform 0,
      (stdUniformIIDSetup_wellPosed 0).markov_task⟩
  exact uniformConstZero_task_ne (hid _ h1 _ h2 uniformConstZero_sampling_eq)

end DropNPos

/-! ## Section 7: Countermodels 6 & 7 — Drop `WellPosed` (`IsProbabilityMeasure`) → Scaled Explosion & Bochner Junk -/

section DropWellPosed

/-- Unfenced `BatchSetup` whose population has total mass `2` (violating `IsProbabilityMeasure`),
giving `realRisk = 2 > 1` and `ennRisk = 2 > 1` even under `Objective.ZeroOne`. -/
def scaledMeasureSetup : BatchSetup Bool Bool Bool Bool Bool 1 where
  world :=
    { population := (2 : ℝ≥0∞) • Measure.dirac true
      task := Kernel.deterministic (fun _ : Bool => true) measurable_const }
  sampling := StatLean.StatisticalLearning.sampleLaw
    (((2 : ℝ≥0∞) • Measure.dirac true) ⊗ₘ
      Kernel.deterministic (fun _ : Bool => true) measurable_const) 1
  model := fun _ _ => false
  algorithm := stdBoolAlgorithm (Fin 1 → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem scaledMeasureSetup_realRisk (θ : Bool) : realRisk scaledMeasureSetup θ = 2 := by
  have hdet : Task.Deterministic scaledMeasureSetup.world.task (fun _ : Bool => true) :=
    fun x => Kernel.deterministic_apply measurable_const x
  have hfin : IsFiniteMeasure scaledMeasureSetup.world.population :=
    ⟨by dsimp [scaledMeasureSetup]; simp⟩
  rw [realRisk_eq_integral scaledMeasureSetup hdet (measurable_of_countable _)]
  change ∫ _ : Bool, (stdBoolZeroOneLoss false true).toReal ∂((2 : ℝ≥0∞) • Measure.dirac true) = 2
  rw [integral_smul_measure, integral_dirac]
  simp [stdBoolZeroOneLoss]

theorem scaledMeasureSetup_ennRisk (θ : Bool) : ennRisk scaledMeasureSetup θ = 2 := by
  unfold ennRisk pointLossENN pointLoss dataLaw World.dataLaw scaledMeasureSetup
  rw [Measure.lintegral_compProd (measurable_of_countable _)]
  have h1 : EReal.toENNReal (1 : EReal) = 1 := by
    rw [← EReal.coe_ennreal_one]
    exact EReal.toENNReal_coe
  have hsec : ∀ x : Bool,
      ∫⁻ y : Bool, (stdBoolZeroOneLoss false y).toENNReal
        ∂(Kernel.deterministic (fun _ : Bool => true) measurable_const x) = 1 := fun x => by
    rw [Kernel.deterministic_apply measurable_const x, lintegral_dirac' _ (measurable_of_countable _)]
    simp [stdBoolZeroOneLoss, h1]
  simp_rw [hsec]
  rw [lintegral_const, one_mul]
  simp

/-- **Countermodel 6 (Drop `IsProbabilityMeasure` — Scaled Measure Explosion)**: without the
probability-measure guard, a scaled population measure yields BOTH `realRisk = 2 > 1` and
`ennRisk = 2 > 1` even though `Objective.Bounded01`, `Objective.ZeroOne`, `Task.Deterministic`,
`Sampling.IID`, and `Architecture.FiniteClass` all hold. -/
theorem disproved_risk_le_one_drop_prob :
    ∃ s : BatchSetup Bool Bool Bool Bool Bool 1,
      Objective.Bounded01 s.loss ∧
      Objective.ZeroOne s.loss ∧
      Task.Deterministic s.world.task (fun _ : Bool => true) ∧
      Sampling.IID (dataLaw s) s.sampling ∧
      Architecture.FiniteClass s.model ∧
      ¬ (∀ θ, realRisk s θ ≤ 1) ∧
      ¬ (∀ θ, ennRisk s θ ≤ 1) := by
  refine ⟨scaledMeasureSetup, ?_, rfl, ?_, rfl, Finite.of_fintype Bool, ?_, ?_⟩
  · exact (show Objective.ZeroOne scaledMeasureSetup.loss from rfl).bounded01
  · exact fun x => Kernel.deterministic_apply measurable_const x
  · intro hle
    have h1 := hle true
    rw [scaledMeasureSetup_realRisk true] at h1
    norm_num at h1
  · intro hle
    have h1 := hle true
    rw [scaledMeasureSetup_ennRisk true] at h1
    norm_num at h1

/-- `Problems.NoGo` form of Countermodel 6 (dropping `IsProbabilityMeasure`). -/
theorem noGo_risk_le_one_drop_prob :
    NoGo
      ({s : BatchSetup Bool Bool Bool Bool Bool 1 |
        Objective.ZeroOne s.loss ∧
        Task.Deterministic s.world.task (fun _ : Bool => true) ∧
        Sampling.IID (dataLaw s) s.sampling ∧
        Architecture.FiniteClass s.model} : BatchRegion Bool Bool Bool Bool Bool 1)
      (fun s => ∀ θ, realRisk s θ ≤ 1) := by
  obtain ⟨s, _, h01, hdet, hiid, hfin, hnot, _⟩ := disproved_risk_le_one_drop_prob
  exact NoGo.of_counterexample ⟨h01, hdet, hiid, hfin⟩ hnot

/-- **Countermodel 7 (Drop `IsProbabilityMeasure` — Infinite-Measure Bochner Zero-Junk vs.
`ennRisk = ⊤`)**: directly reuses Layer 3 `Assumptions.Witnesses.bochner_zero_junk_vs_ennRisk_top`,
demonstrating why `ennRisk` (`ℝ≥0∞`) is the authoritative risk functional and why `IsProbabilityMeasure`
is mandatory for Bochner `realRisk`. -/
theorem bochner_zero_junk_vs_ennRisk_top_countermodel :
    Objective.Bounded01 infiniteMeasureJunkSetup.loss ∧
    realRisk infiniteMeasureJunkSetup () = 0 ∧
    ennRisk infiniteMeasureJunkSetup () = ⊤ :=
  Assumptions.Witnesses.bochner_zero_junk_vs_ennRisk_top

/-- `Problems.NoGo` form of Countermodel 7: without `IsProbabilityMeasure`, `Objective.Bounded01`
does NOT prevent `ennRisk = ⊤`. -/
theorem noGo_ennRisk_ne_top_drop_prob :
    NoGo
      ({s : BatchSetup ℕ Bool Bool Unit Unit 0 | Objective.Bounded01 s.loss} :
        BatchRegion ℕ Bool Bool Unit Unit 0)
      (fun s => ∀ θ, ennRisk s θ ≠ ⊤) := by
  refine NoGo.of_counterexample bochner_zero_junk_vs_ennRisk_top_countermodel.1 ?_
  intro hne
  exact hne () bochner_zero_junk_vs_ennRisk_top_countermodel.2.2

end DropWellPosed

/-! ## Section 8: Countermodel 8 — Drop `MetricRegularity` → Breaks `Near` Intersection -/

section DropMetricRegularity

/-- **Countermodel 8 (Drop `MetricRegularity`, Honesty Invariant #8)**: dropping `MetricRegularity`
breaks `NearDetTask (1 / 2) A ∩ NearDetTask (1 / 2) B ⊆ NearDetTask (1 / 2) (A ∩ B)` on the
well-posed `stdUniformIIDSetup 0` with `A = {const true}` and `B = {const false}`. -/
theorem disproved_near_inter_drop_metricRegularity :
    WellPosedSequentDisproved
      (NearDetTask (1 / 2) ({fun _ : Bool => true} : Set (Bool → Bool)) ∩
        NearDetTask (1 / 2) ({fun _ : Bool => false} : Set (Bool → Bool)) :
        BatchRegion Bool Bool Bool Bool Bool 0)
      (fun s => s ∈ NearDetTask (1 / 2)
        (({fun _ : Bool => true} : Set (Bool → Bool)) ∩ {fun _ : Bool => false})) := by
  refine ⟨stdUniformIIDSetup 0, ⟨?_, ?_⟩, stdUniformIIDSetup_wellPosed 0, ?_⟩
  · refine ⟨id, stdUniformIIDSetup_deterministic 0, ?_⟩
    calc distToSet (uniformOn (Set.univ : Set Bool)) id ({fun _ : Bool => true} : Set (Bool → Bool))
        ≤ taskDist (uniformOn (Set.univ : Set Bool)) id (fun _ => true) :=
          distToSet_le (Set.mem_singleton _)
      _ = uniformOn (Set.univ : Set Bool) ({false} : Set Bool) := by
          unfold taskDist
          congr 1; ext b; cases b <;> simp
      _ = 1 / 2 := by rw [uniformOn_bool_singleton false, one_div]
  · refine ⟨id, stdUniformIIDSetup_deterministic 0, ?_⟩
    calc distToSet (uniformOn (Set.univ : Set Bool)) id ({fun _ : Bool => false} : Set (Bool → Bool))
        ≤ taskDist (uniformOn (Set.univ : Set Bool)) id (fun _ => false) :=
          distToSet_le (Set.mem_singleton _)
      _ = uniformOn (Set.univ : Set Bool) ({true} : Set Bool) := by
          unfold taskDist
          congr 1; ext b; cases b <;> simp
      _ = 1 / 2 := by rw [uniformOn_bool_singleton true, one_div]
  · intro hs
    have hhalf : ((1 : ℝ≥0∞) / 2) ≠ ⊤ := by
      rw [one_div]
      exact ENNReal.inv_ne_top.mpr two_ne_zero
    obtain ⟨g, hgA, hgB⟩ := NearDetTask.nonempty hhalf hs
    have ht : g true = true := congrFun hgA true
    have hf : g true = false := congrFun hgB true
    exact Bool.noConfusion (ht.symm.trans hf)

/-- `Problems.NoGo` form of Countermodel 8 (dropping `MetricRegularity`). -/
theorem noGo_near_inter_drop_metricRegularity :
    NoGo
      (NearDetTask (1 / 2) ({fun _ : Bool => true} : Set (Bool → Bool)) ∩
        NearDetTask (1 / 2) ({fun _ : Bool => false} : Set (Bool → Bool)) :
        BatchRegion Bool Bool Bool Bool Bool 0)
      (fun s => s ∈ NearDetTask (1 / 2)
        (({fun _ : Bool => true} : Set (Bool → Bool)) ∩ {fun _ : Bool => false})) :=
  (wellPosedSequentDisproved_implies_noGo disproved_near_inter_drop_metricRegularity).1

end DropMetricRegularity

/-! ## Section 9: First-Class `NoGo` `TheoremFamily` Exports & Kernel-Checked Upward `Dominates` Edges -/

section NoGoFamiliesAndDominance

/-- Canonical guarantee signature for upward-monotone drop-one countermodel `NoGo` refutations. -/
def dropOneNoGoSignature : GuaranteeSignature where
  observable := .generalization
  operator := .testabilityNoGo
  quantifier := .deterministic
  modality := .nogo

/-- Lift any `NoGo R₀ C` refutation into a region-indexed `TheoremFamily (Set S)` capturing upward
monotonicity (`R₀ ⊆ R → NoGo R C`). -/
def noGoUpwardFamily {S : Type*} (R₀ : Set S) (C : S → Prop)
    (hno : NoGo R₀ C) (fam : ProblemFamily) :
    TheoremFamily (Set S) where
  region := {R : Set S | R₀ ⊆ R}
  conclusion := fun R => NoGo R C
  family := fam
  signature := dropOneNoGoSignature
  proved := fun _ hsub => hno.mono hsub

/-- `NoGo` `TheoremFamily`: dropping `Objective.Bounded01` breaks Hoeffding uniform deviation on
every region extending `{IID ∧ FiniteClass}`. -/
def hoeffdingDropBounded01_noGoFamily :
    TheoremFamily (BatchRegion Bool Bool Bool Bool Bool 1) :=
  noGoUpwardFamily
    {s | Sampling.IID (dataLaw s) s.sampling ∧ Architecture.FiniteClass s.model}
    (fun s =>
      s.sampling {d | ∃ θ, (2 : ℝ) < |realEmpRisk s d θ - realRisk s θ|} ≤
        ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * (1 : ℕ) * (2 : ℝ) ^ 2)))
    noGo_hoeffding_drop_bounded01 .generalization

/-- `NoGo` `TheoremFamily`: dropping `Sampling.IID` breaks Hoeffding uniform deviation on every
region extending `{Bounded01 ∧ FiniteClass}`. -/
def genDropIID_noGoFamily :
    TheoremFamily (BatchRegion Bool Bool Bool Bool Bool 8) :=
  noGoUpwardFamily
    {s | Objective.Bounded01 s.loss ∧ Architecture.FiniteClass s.model}
    (fun s =>
      s.sampling {d | ∃ θ, (1 / 2 : ℝ) < |realEmpRisk s d θ - realRisk s θ|} ≤
        ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * (8 : ℕ) * (1 / 2 : ℝ) ^ 2)))
    noGo_gen_drop_iid .generalization

/-- `NoGo` `TheoremFamily`: dropping `Task.Deterministic` breaks zero Bayes risk on every region
extending `{Uniform ∧ IID ∧ ZeroOne}`. -/
def zeroBayesDropDet_noGoFamily (n : ℕ) :
    TheoremFamily (BatchRegion Bool Bool Bool Bool Bool n) :=
  noGoUpwardFamily
    {s | Population.Uniform s.world.population ∧
      Sampling.IID (dataLaw s) s.sampling ∧
      Objective.ZeroOne s.loss}
    (fun s => ennBayesRisk s = 0)
    (noGo_zeroBayes_drop_deterministic n) .generalization

/-- `NoGo` `TheoremFamily`: dropping full support breaks global task identifiability on every
region extending `iidProbMarkovRegion`. -/
def identDropFullSupport_noGoFamily (n : ℕ) :
    TheoremFamily (BatchRegion Bool Bool Bool Bool Bool n) :=
  noGoUpwardFamily
    (iidProbMarkovRegion Bool Bool Bool Bool Bool n)
    (identifiableSpec (iidProbMarkovRegion Bool Bool Bool Bool Bool n) (fun s => s.world.task)).conclusion
    (noGo_identifiability_drop_fullSupport n) .identifiability

/-- **Kernel-checked upward `NoGo` dominance edge**: any refutation on a smaller region `R₁ ⊆ R₂`
strictly dominates the induced refutation on the larger region `R₂` (since `{R | R₂ ⊆ R} ⊆ {R | R₁ ⊆ R}`). -/
theorem noGoUpwardFamily_dominates_of_subset {S : Type*} {R₁ R₂ : Set S} {C : S → Prop}
    (hsub : R₁ ⊆ R₂) (hno : NoGo R₁ C) (fam : ProblemFamily) :
    Dominates
      (noGoUpwardFamily R₁ C hno fam).toClaimSpec
      (noGoUpwardFamily R₂ C (hno.mono hsub) fam).toClaimSpec :=
  ⟨fun _ hR₂ => hsub.trans hR₂, fun _ _ h => h⟩

/-- Concrete kernel-checked upward dominance instance: the drop-`Bounded01` Hoeffding refutation on
`{IID ∧ FiniteClass}` dominates the refutation on the larger region `{IID}` (dropping both
`Bounded01` and `FiniteClass`). -/
theorem hoeffdingDropBounded01_dominates_dropBounded01AndFinite :
    Dominates
      hoeffdingDropBounded01_noGoFamily.toClaimSpec
      (noGoUpwardFamily
        ({s : BatchSetup Bool Bool Bool Bool Bool 1 | Sampling.IID (dataLaw s) s.sampling} :
          BatchRegion Bool Bool Bool Bool Bool 1)
        (fun s =>
          s.sampling {d | ∃ θ, (2 : ℝ) < |realEmpRisk s d θ - realRisk s θ|} ≤
            ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * (1 : ℕ) * (2 : ℝ) ^ 2)))
        (noGo_hoeffding_drop_bounded01.mono fun _ h => h.1)
        .generalization).toClaimSpec :=
  noGoUpwardFamily_dominates_of_subset (fun _ h => h.1) noGo_hoeffding_drop_bounded01 .generalization

end NoGoFamiliesAndDominance

end OpenTheory.Theorems.Witnesses.Countermodels
