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
import Theorems.Limits.Minimax
import Theorems.Generalization.Statistics
import Theorems.Generalization.Universality
import Theorems.Bridge.Transfer
import Theorems.Bridge.TrainedTransfer
import Theorems.Bridge.EmpiricalCert

/-! # Core-Setting Theorem-Level Non-Vacuity Witnesses (`Theorems/Witnesses/CoreSetting.lean`)

Layer 5 (`Theorems.Witnesses.CoreSetting`) upgrades the theorem-level non-vacuity certificates of
legacy `Theory/Generative/Witnesses.lean` directly onto Layer 2–5 primitives — reusing Layer 3
`Assumptions.Witnesses` carriers (`stdUniformIIDSetup`, `indistSetupConst`, `indistSetupId`,
`WellPosedSequentNonVacuous`, `WellPosedInconsistent`, etc.) with **ZERO duplication** and linking
directly to the new Layer 5 theorem modules (`Theorems.Identifiability.Core`,
`Theorems.Limits.Minimax`, `Theorems.Generalization.{Statistics,Universality}`, and
`Theorems.Bridge.{Transfer,TrainedTransfer,EmpiricalCert}`):

1. **`TheoremFamily` Non-Vacuity & Dominance Propagation Calculus**:
   `theoremFamily_holdsNonvacuous`, `dominates_wellPosedWitnessed_left`,
   `dominates_wellPosedNonvacuous_left`, and `inconsistent_branch_blocks_nonvacuous_family`;
2. **Identifiability Non-Vacuity** (`Theorems.Identifiability.Core`):
   `nonvacuous_task_ae_eq_of_sampling_eq`, `nonvacuous_identifiable_task_of_uniform`,
   `nonvacuous_identifiable_task_of_fullSupport` (propagated via
   `identifiable_task_fullSupport_dominates_uniform`), `nonvacuous_identifiable_law`, and
   `nonvacuous_identifiable_population`;
3. **Minimax Limits Non-Vacuity** (`Theorems.Limits.Minimax`):
   `witness_indistinguishable_pair`, `nonvacuous_minimax_extrapolation_bool` (concrete `1 / 4 > 0`
   extrapolation lower bound on `{indistSetupConst n, indistSetupId n}`),
   `nonvacuous_minimax_indist_family`, and `nonvacuous_minimax_tv_family` (propagated via
   `minimax_tv_dominates_indist`);
4. **Generalization & Universality Non-Vacuity** (`Theorems.Generalization.{Statistics,Universality}`):
   `nonvacuous_uniformDeviation`, `nonvacuous_uniformDeviationProbBound`,
   `nonvacuous_uniformDeviationExpBound`, `nonvacuous_occam_binomial_finite_uniform`,
   `nonvacuous_occam_binomial` (propagated via `occamBinomial_dominates_finiteUniform`),
   `nonvacuous_ennBayesRisk_eq_zero`, `nonvacuous_heldout_errors_exact`, and
   `nonvacuous_heldout_errors_universal`;
5. **Bridge Non-Vacuity** (`Theorems.Bridge.{Transfer,TrainedTransfer,EmpiricalCert}`):
   `exampleSetup_wellPosed`, `nonvacuous_detProbTransfer`, `nonvacuous_noisyTransfer` (propagated
   via `noisyTransfer_dominates_detProbTransfer`), `nonvacuous_heldout_certificate`,
   `nonvacuous_heldout_clopperPearson` (propagated via `heldoutClopperPearson_dominates_fixedThreshold`),
   and `nonvacuous_trained_near_transfer`;
6. **Non-Vacuous `TheoremFamily` & Dominance Export** (`zeroBayesUniformDetFamily`,
   `zeroBayesUniformDet_dominates_stdBool`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open OpenTheory.BinomialTail OpenTheory.Foundations.Probability
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Witnesses
open OpenTheory.Problems
open OpenTheory.Theorems.Identifiability
open OpenTheory.Theorems.Limits.Minimax
open OpenTheory.Theorems.Generalization.Statistics
open OpenTheory.Theorems.Generalization.Universality
open OpenTheory.Theorems.Bridge
open OpenTheory.Theorems.Bridge.TrainedTransfer
open OpenTheory.Theorems.Bridge.EmpiricalCert
open scoped ENNReal BigOperators

namespace OpenTheory.Theorems.Witnesses.CoreSetting

/-! ## Section 1: `TheoremFamily` Non-Vacuity & Dominance Propagation Calculus -/

section NonVacuityCalculus

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  [MeasurableSpace Θ] [MeasurableSpace D]

/-- Any `TheoremFamily` on `Setup` whose region is `WellPosedWitnessed` is both
`WellPosedSequentNonVacuous` and `Problems.HoldsNonvacuous`. -/
theorem theoremFamily_holdsNonvacuous
    (F : TheoremFamily (Setup X Y O Θ U T D))
    (hw : WellPosedWitnessed F.region) :
    WellPosedSequentNonVacuous F.region F.conclusion ∧
    HoldsNonvacuous F.region F.conclusion :=
  ⟨WellPosedSequentNonVacuous.of_holds hw F.proved, ⟨hw.witnessed, F.proved⟩⟩

/-- Well-posed non-vacuity propagates upward along kernel-checked `Problems.Dominates`:
if `T₁ ⪰ T₂` and `T₂.region` is `WellPosedWitnessed`, then `T₁.region` is `WellPosedWitnessed`. -/
theorem dominates_wellPosedWitnessed_left
    {T₁ T₂ : ClaimSpec (Setup X Y O Θ U T D)}
    (hdom : Dominates T₁ T₂) (hw : WellPosedWitnessed T₂.region) :
    WellPosedWitnessed T₁.region :=
  hw.mono hdom.1

/-- Joint non-vacuity propagation along `Dominates`: if a proved `TheoremFamily` `F₁` dominates
`T₂` and `T₂.region` is `WellPosedWitnessed`, then BOTH `F₁` and `F₁.derive T₂ hdom` are
`WellPosedSequentNonVacuous` and `HoldsNonvacuous`. -/
theorem dominates_wellPosedNonvacuous_left
    (F₁ : TheoremFamily (Setup X Y O Θ U T D))
    {T₂ : ClaimSpec (Setup X Y O Θ U T D)}
    (hdom : Dominates F₁.toClaimSpec T₂)
    (hw₂ : WellPosedWitnessed T₂.region) :
    WellPosedSequentNonVacuous F₁.region F₁.conclusion ∧
    WellPosedSequentNonVacuous T₂.region T₂.conclusion ∧
    HoldsNonvacuous F₁.region F₁.conclusion ∧
    HoldsNonvacuous T₂.region T₂.conclusion := by
  have hw₁ : WellPosedWitnessed F₁.region := dominates_wellPosedWitnessed_left hdom hw₂
  have h₂ : Holds T₂.region T₂.conclusion := hdom.implies_holds F₁.proved
  exact ⟨WellPosedSequentNonVacuous.of_holds hw₁ F₁.proved,
    WellPosedSequentNonVacuous.of_holds hw₂ h₂,
    ⟨hw₁.witnessed, F₁.proved⟩,
    ⟨hw₂.witnessed, h₂⟩⟩

/-- Vacuity-laundering guard for `TheoremFamily`: an inconsistent sub-branch `F.region ∩ A` can
never be certified `WellPosedSequentNonVacuous`. -/
theorem inconsistent_branch_blocks_nonvacuous_family
    (F : TheoremFamily (Setup X Y O Θ U T D))
    {A : Region X Y O Θ U T D}
    (hi : WellPosedInconsistent (F.region ∩ A)) :
    ¬ WellPosedSequentNonVacuous (F.region ∩ A) F.conclusion :=
  not_nonvacuous_of_inconsistent_branch hi

end NonVacuityCalculus

/-! ## Section 2: Identifiability Non-Vacuity (`Theorems.Identifiability.Core`) -/

section IdentifiabilityNonVacuity

/-- Tier-A well-posed witness for `iidUniformMarkovRegion Bool Bool Bool Bool Bool n`. -/
theorem witness_iidUniformMarkovRegion (n : ℕ) :
    WellPosedWitnessed (iidUniformMarkovRegion Bool Bool Bool Bool Bool n) :=
  ⟨stdUniformIIDSetup n,
    ⟨stdUniformIIDSetup_iid n, stdUniformIIDSetup_uniform n,
      (stdUniformIIDSetup_wellPosed n).markov_task⟩,
    stdUniformIIDSetup_wellPosed n⟩

/-- Tier-A well-posed witness for `iidFullSupportMarkovRegion` propagated upward from
`iidUniformMarkovRegion`. -/
theorem witness_iidFullSupportMarkovRegion (n : ℕ) :
    WellPosedWitnessed (iidFullSupportMarkovRegion Bool Bool Bool Bool Bool n) :=
  (witness_iidUniformMarkovRegion n).mono iidUniformMarkovRegion_subset_iidFullSupportMarkovRegion

/-- Tier-A well-posed witness for `iidProbMarkovRegion` propagated upward from
`iidFullSupportMarkovRegion`. -/
theorem witness_iidProbMarkovRegion (n : ℕ) :
    WellPosedWitnessed (iidProbMarkovRegion Bool Bool Bool Bool Bool n) :=
  (witness_iidFullSupportMarkovRegion n).mono iidFullSupportMarkovRegion_subset_iidProbMarkovRegion

/-- Non-vacuous native sequent wrapping `Theorems.Identifiability.task_ae_eq_of_sampling_eq`:
on `iidProbMarkovRegion` (`n > 0`), identical dataset laws identify the task kernel almost
everywhere under the population. -/
theorem nonvacuous_task_ae_eq_of_sampling_eq {n : ℕ} (hn : 0 < n) :
    WellPosedSequentNonVacuous
      (iidProbMarkovRegion Bool Bool Bool Bool Bool n)
      (fun s =>
        ∀ s' ∈ iidProbMarkovRegion Bool Bool Bool Bool Bool n,
          s.sampling = s'.sampling →
          s.world.task =ᵐ[s.world.population] s'.world.task) :=
  ⟨witness_iidProbMarkovRegion n, fun _ hs _ _ hs' hS =>
    task_ae_eq_of_sampling_eq hn hs hs' hS⟩

/-- Non-vacuous native sequent wrapping `identifiable_task_uniform_family` (`n > 0`). -/
theorem nonvacuous_identifiable_task_of_uniform {n : ℕ} (hn : 0 < n) :
    WellPosedSequentNonVacuous
      (identifiable_task_uniform_family Bool Bool Bool Bool Bool hn).region
      (identifiable_task_uniform_family Bool Bool Bool Bool Bool hn).conclusion ∧
    HoldsNonvacuous
      (identifiable_task_uniform_family Bool Bool Bool Bool Bool hn).region
      (identifiable_task_uniform_family Bool Bool Bool Bool Bool hn).conclusion :=
  theoremFamily_holdsNonvacuous
    (identifiable_task_uniform_family Bool Bool Bool Bool Bool hn)
    (witness_iidUniformMarkovRegion n)

/-- Non-vacuous native sequent wrapping `identifiable_task_fullSupport_family` (`n > 0`),
propagated directly along `identifiable_task_fullSupport_dominates_uniform`. -/
theorem nonvacuous_identifiable_task_of_fullSupport {n : ℕ} (hn : 0 < n) :
    WellPosedSequentNonVacuous
      (identifiable_task_fullSupport_family Bool Bool Bool Bool Bool hn).region
      (identifiable_task_fullSupport_family Bool Bool Bool Bool Bool hn).conclusion ∧
    HoldsNonvacuous
      (identifiable_task_fullSupport_family Bool Bool Bool Bool Bool hn).region
      (identifiable_task_fullSupport_family Bool Bool Bool Bool Bool hn).conclusion := by
  have h := dominates_wellPosedNonvacuous_left
    (identifiable_task_fullSupport_family Bool Bool Bool Bool Bool hn)
    (identifiable_task_fullSupport_dominates_uniform (X := Bool) (Y := Bool) (O := Bool)
      (Θ := Bool) (U := Bool) hn)
    (witness_iidUniformMarkovRegion n)
  exact ⟨h.1, h.2.2.1⟩

/-- Non-vacuous native sequent wrapping `identifiable_law_family` (`n > 0`). -/
theorem nonvacuous_identifiable_law {n : ℕ} (hn : 0 < n) :
    WellPosedSequentNonVacuous
      (identifiable_law_family Bool Bool Bool Bool Bool hn).region
      (identifiable_law_family Bool Bool Bool Bool Bool hn).conclusion :=
  (theoremFamily_holdsNonvacuous
    (identifiable_law_family Bool Bool Bool Bool Bool hn)
    (witness_iidProbMarkovRegion n)).1

/-- Non-vacuous native sequent wrapping `identifiable_population_family` (`n > 0`). -/
theorem nonvacuous_identifiable_population {n : ℕ} (hn : 0 < n) :
    WellPosedSequentNonVacuous
      (identifiable_population_family Bool Bool Bool Bool Bool hn).region
      (identifiable_population_family Bool Bool Bool Bool Bool hn).conclusion :=
  (theoremFamily_holdsNonvacuous
    (identifiable_population_family Bool Bool Bool Bool Bool hn)
    (witness_iidProbMarkovRegion n)).1

end IdentifiabilityNonVacuity

/-! ## Section 3: Minimax Limits Non-Vacuity (`Theorems.Limits.Minimax`) -/

section MinimaxNonVacuity

/-- Two well-posed `BatchSetup` instances (`indistSetupConst n` and `indistSetupId n`) with
identical `sampling` law yet strictly distinct deterministic tasks at positive population task
distance `1 / 2`, reusing Layer 3 `Assumptions.Witnesses.{indistSetupConst, indistSetupId}`. -/
theorem witness_indistinguishable_pair (n : ℕ) :
    (indistSetupConst n).WellPosed ∧
    (indistSetupId n).WellPosed ∧
    (indistSetupConst n).sampling = (indistSetupId n).sampling ∧
    (indistSetupConst n).world.task ≠ (indistSetupId n).world.task ∧
    taskDist (indistSetupConst n).world.population (fun _ : Bool => false) id = (2 : ℝ≥0∞)⁻¹ := by
  refine ⟨indistSetupConst_wellPosed n, indistSetupId_wellPosed n,
    indistSetup_sampling_eq n, indistSetup_task_ne n, ?_⟩
  have hset : {x : Bool | (fun _ : Bool => false) x ≠ id x} = ({true} : Set Bool) := by
    ext x
    cases x <;> simp
  change uniformOn (Set.univ : Set Bool) {x : Bool | (fun _ : Bool => false) x ≠ id x} = (2 : ℝ≥0∞)⁻¹
  rw [hset, uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat, one_div]

private lemma taskDist_uniformBool_constFalse_id :
    taskDist (uniformOn (Set.univ : Set Bool)) (fun _ : Bool => false) id = (2 : ℝ≥0∞)⁻¹ := by
  have hset : {x : Bool | (fun _ : Bool => false) x ≠ id x} = ({true} : Set Bool) := by
    ext x
    cases x <;> simp
  unfold taskDist
  rw [hset, uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat, one_div]

/-- Concrete `WellPosed` non-vacuity witness for `Limits.Minimax.minimaxExcess_ge_extrapolation`:
on the two-setup region `{indistSetupConst n, indistSetupId n}` with the well-posed Markov
algorithm singleton `{stdBoolAlgorithm _}`, minimax expected excess risk is strictly positive
(`≥ 1 / 4`), certifying non-vacuity of the extrapolation lower bound. -/
theorem nonvacuous_minimax_extrapolation_bool (n t : ℕ) :
    WellPosedWitnessed ({indistSetupConst n, indistSetupId n} : BatchRegion Bool Bool Bool Bool Bool n) ∧
    MinimaxExcess ({indistSetupConst n, indistSetupId n} : BatchRegion Bool Bool Bool Bool Bool n)
      ({stdBoolAlgorithm (Fin n → Bool × Bool)} : Set (Algorithm ℕ (Fin n → Bool × Bool) Bool Bool))
      t ((2 : ℝ≥0∞)⁻¹ / 2) := by
  let R : BatchRegion Bool Bool Bool Bool Bool n := {indistSetupConst n, indistSetupId n}
  let 𝒜 : Set (Algorithm ℕ (Fin n → Bool × Bool) Bool Bool) :=
    {stdBoolAlgorithm (Fin n → Bool × Bool)}
  have hpop : IsProbabilityMeasure (indistSetupConst n).world.population :=
    (indistSetupConst_wellPosed n).prob_population
  refine ⟨⟨indistSetupConst n, Set.mem_insert _ _, indistSetupConst_wellPosed n⟩, ?_⟩
  have hagree : (fun _ : Bool => false) =ᵐ[Measure.dirac false] (id : Bool → Bool) := by
    rw [Filter.EventuallyEq, ae_dirac_iff MeasurableSet.of_discrete]
    rfl
  have hprob : ∀ A ∈ 𝒜, IsProbabilityMeasure (learningLaw ((indistSetupConst n).withAlgorithm A) t) := by
    rintro A rfl
    exact isProbabilityMeasure_learningLaw _ (indistSetupConst_wellPosed n) t
  have hlb := minimaxExcess_ge_extrapolation (n := n) (R := R) (𝒜 := 𝒜) t
    (s₁ := indistSetupConst n) (s₂ := indistSetupId n)
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    (Q := Measure.dirac false) rfl rfl
    (fun x => Kernel.deterministic_apply measurable_const x)
    (fun x => Kernel.deterministic_apply measurable_id x)
    hagree rfl rfl rfl rfl
    (fun _ => measurable_of_countable _) (measurable_of_countable _) hprob
  simpa only [R, 𝒜, indistSetupConst, taskDist_uniformBool_constFalse_id] using hlb

/-- Concrete `TwoPointMinimaxInstance` witnessing non-vacuity of BOTH `minimax_indist_family`
and `minimax_tv_family` (the latter via `minimax_tv_dominates_indist`). -/
def stdTwoPointMinimaxInstance (n t : ℕ) :
    TwoPointMinimaxInstance Bool Bool Bool Bool Bool ℕ (Fin n → Bool × Bool) where
  region := {indistSetupConst n, indistSetupId n}
  algClass := {stdBoolAlgorithm (Fin n → Bool × Bool)}
  horizon := t
  s₁ := indistSetupConst n
  s₂ := indistSetupId n
  sep := (2 : ℝ≥0∞)⁻¹

theorem stdTwoPointMinimaxInstance_mem_indist (n t : ℕ) :
    stdTwoPointMinimaxInstance n t ∈
      (minimax_indist_family (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
        (T := ℕ) (D := Fin n → Bool × Bool)).region := by
  have hpop₁ : IsProbabilityMeasure (indistSetupConst n).world.population :=
    (indistSetupConst_wellPosed n).prob_population
  have hpop₂ : IsProbabilityMeasure (indistSetupId n).world.population :=
    (indistSetupId_wellPosed n).prob_population
  have hsep : ∀ θ : Bool, (2 : ℝ≥0∞)⁻¹ ≤
      ennExcessRisk (indistSetupConst n) θ + ennExcessRisk (indistSetupId n) θ := by
    intro θ
    rw [ennExcessRisk_eq_taskDist_of_zeroOne (s := indistSetupConst n)
        (f := fun _ : Bool => false)
        (fun x => Kernel.deterministic_apply measurable_const x) rfl θ (measurable_of_countable _),
      ennExcessRisk_eq_taskDist_of_zeroOne (s := indistSetupId n)
        (f := id)
        (fun x => Kernel.deterministic_apply measurable_id x) rfl θ (measurable_of_countable _)]
    calc (2 : ℝ≥0∞)⁻¹
        = taskDist (uniformOn (Set.univ : Set Bool)) (fun _ : Bool => false) id :=
          taskDist_uniformBool_constFalse_id.symm
      _ ≤ taskDist (uniformOn (Set.univ : Set Bool)) (fun _ : Bool => false) (stdBoolModel θ) +
            taskDist (uniformOn (Set.univ : Set Bool)) (stdBoolModel θ) id :=
          taskDist_triangle _ _ _ _
      _ = taskDist (uniformOn (Set.univ : Set Bool)) (stdBoolModel θ) (fun _ : Bool => false) +
            taskDist (uniformOn (Set.univ : Set Bool)) (stdBoolModel θ) id := by
          rw [taskDist_comm _ (fun _ : Bool => false)]
  refine ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _),
    indistSetup_sampling_eq n, (indistSetupConst_wellPosed n).prob_sampling,
    measurable_of_countable _, measurable_of_countable _, hsep, ?_⟩
  rintro A rfl
  refine ⟨?_, fun d => ?_⟩
  · dsimp only [stdTwoPointMinimaxInstance]
    have hmeas : (fun d : Fin n → Bool × Bool => (stdBoolAlgorithm _).paramLaw d t) =
        fun _ => Measure.dirac false := funext fun d => stdBoolAlgorithm_paramLaw _ d t
    rw [hmeas]
    exact measurable_const
  · rw [stdBoolAlgorithm_paramLaw]
    infer_instance

/-- Tier-A `HoldsNonvacuous` certificate for `Limits.Minimax.minimax_indist_family`. -/
theorem nonvacuous_minimax_indist_family (n t : ℕ) :
    HoldsNonvacuous
      (minimax_indist_family (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
        (T := ℕ) (D := Fin n → Bool × Bool)).region
      (minimax_indist_family (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
        (T := ℕ) (D := Fin n → Bool × Bool)).conclusion :=
  ⟨⟨stdTwoPointMinimaxInstance n t, stdTwoPointMinimaxInstance_mem_indist n t⟩,
    minimax_indist_family.proved⟩

/-- Tier-A `HoldsNonvacuous` certificate for `Limits.Minimax.minimax_tv_family`, propagated upward
along kernel-checked `minimax_tv_dominates_indist`. -/
theorem nonvacuous_minimax_tv_family (n t : ℕ) :
    HoldsNonvacuous
      (minimax_tv_family (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
        (T := ℕ) (D := Fin n → Bool × Bool)).region
      (minimax_tv_family (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
        (T := ℕ) (D := Fin n → Bool × Bool)).conclusion :=
  ⟨(minimax_tv_dominates_indist (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
      (T := ℕ) (D := Fin n → Bool × Bool)).witnessed_left
      ⟨stdTwoPointMinimaxInstance n t, stdTwoPointMinimaxInstance_mem_indist n t⟩,
    minimax_tv_family.proved⟩

end MinimaxNonVacuity

/-! ## Section 4: Generalization, Universality & Zero-Bayes-Risk Non-Vacuity -/

section GeneralizationNonVacuity

/-- Tier-A well-posed witness for `Statistics.finiteBoundedIIDRegion`. -/
theorem witness_finiteBoundedIIDRegion (n : ℕ) :
    WellPosedWitnessed (finiteBoundedIIDRegion (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool)
      (U := Bool) (n := n)) :=
  ⟨stdUniformIIDSetup n,
    ⟨(stdUniformIIDSetup_wellPosed n).isProbabilityMeasure_dataLaw,
      stdUniformIIDSetup_iid n,
      stdUniformIIDSetup_bounded01 n,
      stdUniformIIDSetup_finiteClass n,
      fun _ => measurable_of_countable _⟩,
    stdUniformIIDSetup_wellPosed n⟩

/-- Tier-A well-posed witness for `Statistics.finiteZeroOneIIDRegion`. -/
theorem witness_finiteZeroOneIIDRegion (n : ℕ) :
    WellPosedWitnessed (finiteZeroOneIIDRegion (X := Bool) (Y := Bool) (Θ := Bool)
      (U := Bool) (n := n)) :=
  ⟨stdUniformIIDSetup n,
    ⟨(stdUniformIIDSetup_wellPosed n).isProbabilityMeasure_dataLaw,
      stdUniformIIDSetup_iid n,
      stdUniformIIDSetup_zeroOne n,
      stdUniformIIDSetup_finiteClass n,
      fun _ => measurable_of_countable _⟩,
    stdUniformIIDSetup_wellPosed n⟩

/-- Non-vacuous native sequent wrapping `Statistics.uniformDeviation_le` on well-posed IID
bounded-`[0, 1]` finite-architecture `BatchSetup`s. -/
theorem nonvacuous_uniformDeviation {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    WellPosedSequentNonVacuous
      (finiteBoundedIIDRegion (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool) (n := n))
      (fun s =>
        s.sampling {d | ∃ θ, ε < |realEmpRisk s d θ - realRisk s θ|} ≤
          ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * n * ε ^ 2))) :=
  ⟨witness_finiteBoundedIIDRegion n, fun s ⟨hprob, hS, hloss, hfin, hmeas⟩ _ =>
    @uniformDeviation_le Bool Bool Bool Bool Bool _ _ _ n s hprob hS hloss hfin hmeas hn ε hε⟩

/-- Non-vacuous `TheoremFamily` certificates for BOTH `uniformDeviationProbBoundFamily` (`ℙ`) and
`uniformDeviationExpBoundFamily` (`𝔼`), propagated along `uniformDeviationProbBound_dominates_expBound`. -/
theorem nonvacuous_uniformDeviation_prob_and_exp {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    WellPosedSequentNonVacuous
      (uniformDeviationProbBoundFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
        hn hε).region
      (uniformDeviationProbBoundFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
        hn hε).conclusion ∧
    WellPosedSequentNonVacuous
      (uniformDeviationExpBoundFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
        hn hε).region
      (uniformDeviationExpBoundFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
        hn hε).conclusion := by
  have h := dominates_wellPosedNonvacuous_left
    (uniformDeviationProbBoundFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool) (U := Bool)
      hn hε)
    (uniformDeviationProbBound_dominates_expBound (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool)
      (U := Bool) hn hε)
    (witness_finiteBoundedIIDRegion n)
  exact ⟨h.1, h.2.1⟩

/-- Non-vacuous `TheoremFamily` certificates for BOTH countable Kraft-weighted
`occamBinomialFamily` and finite uniform-weight `occamBinomialFiniteUniformFamily`, propagated
along kernel-checked `occamBinomial_dominates_finiteUniform`. -/
theorem nonvacuous_occam_binomial (n : ℕ) :
    WellPosedSequentNonVacuous
      (occamBinomialFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n)).region
      (occamBinomialFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n)).conclusion ∧
    WellPosedSequentNonVacuous
      (occamBinomialFiniteUniformFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n)).region
      (occamBinomialFiniteUniformFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n)).conclusion := by
  have h := dominates_wellPosedNonvacuous_left
    (occamBinomialFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n))
    (occamBinomial_dominates_finiteUniform (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n))
    (witness_finiteZeroOneIIDRegion n)
  exact ⟨h.1, h.2.1⟩

/-- Non-vacuous native sequent for zero `ℝ≥0∞` Bayes risk on well-posed deterministic `0-1`
`BatchSetup`s (`ennBayesRisk s = 0`). -/
theorem nonvacuous_ennBayesRisk_eq_zero (n : ℕ) :
    WellPosedSequentNonVacuous
      ({s : BatchSetup Bool Bool Bool Bool Bool n |
        Population.Uniform s.world.population ∧
        Task.Deterministic s.world.task id ∧
        Objective.ZeroOne s.loss} : BatchRegion Bool Bool Bool Bool Bool n)
      (fun s => ennBayesRisk s = 0) := by
  refine ⟨⟨stdUniformIIDSetup n,
      ⟨stdUniformIIDSetup_uniform n, stdUniformIIDSetup_deterministic n,
        stdUniformIIDSetup_zeroOne n⟩,
      stdUniformIIDSetup_wellPosed n⟩, ?_⟩
  intro s ⟨_, hdet, hl⟩ hwp
  have : IsProbabilityMeasure s.world.population := hwp.prob_population
  unfold ennBayesRisk dataLaw
  have hfun : ∀ g : {g : Bool → Bool // Measurable g},
      (fun z : Bool × Bool => (s.loss (g.val z.1) z.2).toENNReal) =
        fun z : Bool × Bool => if g.val z.1 = z.2 then (0 : ℝ≥0∞) else 1 := by
    intro g; funext z; rw [hl]
    by_cases h : g.val z.1 = z.2
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top (1 : ℝ)), EReal.toReal_coe, ENNReal.ofReal_one]
  simp_rw [hfun]
  exact hdet.zeroOne_bayesEnnRisk_eq_zero s.world

/-- Non-vacuous `TheoremFamily` certificate for exact held-out error-count law
(`Universality.heldoutErrorsExactFamily`), reusing `Universality.heldoutRiskFiber_wellPosedWitnessed`. -/
theorem nonvacuous_heldout_errors_exact (n k : ℕ) :
    WellPosedSequentNonVacuous
      (heldoutErrorsExactFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n) true 0 k).region
      (heldoutErrorsExactFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n) true 0 k).conclusion ∧
    HoldsNonvacuous
      (heldoutErrorsExactFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n) true 0 k).region
      (heldoutErrorsExactFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n) true 0 k).conclusion :=
  theoremFamily_holdsNonvacuous
    (heldoutErrorsExactFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n) true 0 k)
    (heldoutRiskFiber_wellPosedWitnessed n)

/-- Non-vacuous cross-setting universality certificate (`Problems.Universal` with `ε = 0`)
for `Universality.heldout_errors_universal`. -/
theorem nonvacuous_heldout_errors_universal (n k : ℕ) :
    WellPosedWitnessed
      (heldoutRiskFiber (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n) true 0) ∧
    Problems.Universal
      (heldoutRiskFiber (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n) true 0)
      (heldoutErrorCdfReal true k) 0 :=
  ⟨heldoutRiskFiber_wellPosedWitnessed n, heldout_errors_universal true 0 k⟩

end GeneralizationNonVacuity

/-! ## Section 5: Bridge Non-Vacuity (`Theorems.Bridge.{Transfer,TrainedTransfer,EmpiricalCert}`) -/

section BridgeNonVacuity

/-- `Theorems.Bridge.exampleSetup` is genuinely `Objects.Setup.WellPosed`. -/
theorem exampleSetup_wellPosed : Bridge.exampleSetup.WellPosed := by
  have hstate : ∀ (d : Fin 0 → Bool × Bool) (t : ℕ),
      Bridge.exampleSetup.algorithm.stateLaw d t = Measure.dirac () := by
    intro d t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (Bridge.exampleSetup.algorithm.stateLaw d t).bind (fun _ => Measure.dirac ()) =
        Measure.dirac ()
      rw [ih, Measure.dirac_bind measurable_const]
  refine
    { prob_population := by dsimp [Bridge.exampleSetup]; infer_instance
      markov_task := by dsimp [Bridge.exampleSetup]; infer_instance
      prob_sampling := by dsimp [Bridge.exampleSetup]; infer_instance
      prob_init := by dsimp [Bridge.exampleSetup]; infer_instance
      prob_stateLaw := fun d t => by rw [hstate d t]; infer_instance
      meas_stateLaw := fun t => by
        have heq : (fun d : Fin 0 → Bool × Bool => Bridge.exampleSetup.algorithm.stateLaw d t) =
            fun _ => Measure.dirac () := funext fun d => hstate d t
        rw [heq]
        exact measurable_const
      meas_params := measurable_id
      nonempty_params := ⟨()⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun o y => by dsimp [Bridge.exampleSetup, Bridge.exampleBitLoss]; exact EReal.coe_ne_bot _ }

/-- Tier-A well-posed witness for `Bridge.detProbTransfer_theoremFamily` strictly outside
`TaskIn {id}`. -/
theorem witness_detProbTransfer_outside_exact :
    WellPosedWitnessed
      (detProbTransfer_theoremFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Unit) (U := Unit)
        (T := ℕ) (D := Fin 0 → Bool × Bool) {id} (fun _ h => by subst h; exact measurable_id)
        () 0 1 zero_le_one 0 (by simp)).region ∧
    Bridge.exampleSetup ∉ (TaskIn {id} : BatchRegion Bool Bool Bool Unit Unit 0) :=
  ⟨⟨Bridge.exampleSetup,
      ⟨⟨⟨Bridge.exampleSetup_nearDetTask,
          inferInstanceAs (IsProbabilityMeasure (Measure.dirac true))⟩,
        Bridge.exampleSetup_detRiskRegular⟩,
      Bridge.exampleSetup_detRetaskBound⟩,
    exampleSetup_wellPosed⟩,
    Bridge.exampleSetup_not_taskIn⟩

/-- Non-vacuity certificates for BOTH `noisyTransfer_theoremFamily` and
`detProbTransfer_theoremFamily`, propagated upward along kernel-checked
`noisyTransfer_dominates_detProbTransfer`. -/
theorem nonvacuous_bridge_noisy_and_det_transfer :
    WellPosedSequentNonVacuous
      (noisyTransfer_theoremFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Unit) (U := Unit)
        (T := ℕ) (D := Fin 0 → Bool × Bool) (detKernelSet {id})
        (fun _ h => isMarkovKernel_of_mem_detKernelSet h) () 0 1 zero_le_one 0 (by simp)).region
      (noisyTransfer_theoremFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Unit) (U := Unit)
        (T := ℕ) (D := Fin 0 → Bool × Bool) (detKernelSet {id})
        (fun _ h => isMarkovKernel_of_mem_detKernelSet h) () 0 1 zero_le_one 0 (by simp)).conclusion ∧
    WellPosedSequentNonVacuous
      (detProbTransfer_theoremFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Unit) (U := Unit)
        (T := ℕ) (D := Fin 0 → Bool × Bool) {id}
        (fun _ h => by subst h; exact measurable_id) () 0 1 zero_le_one 0 (by simp)).region
      (detProbTransfer_theoremFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Unit) (U := Unit)
        (T := ℕ) (D := Fin 0 → Bool × Bool) {id}
        (fun _ h => by subst h; exact measurable_id) () 0 1 zero_le_one 0 (by simp)).conclusion := by
  have h := dominates_wellPosedNonvacuous_left
    (noisyTransfer_theoremFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Unit) (U := Unit)
      (T := ℕ) (D := Fin 0 → Bool × Bool) (detKernelSet {id})
      (fun _ h => isMarkovKernel_of_mem_detKernelSet h) () 0 1 zero_le_one 0 (by simp))
    (noisyTransfer_dominates_detProbTransfer (X := Bool) (Y := Bool) (O := Bool) (Θ := Unit)
      (U := Unit) (T := ℕ) (D := Fin 0 → Bool × Bool) {id}
      (fun _ h => by subst h; exact measurable_id) () 0 1 zero_le_one 0 (by simp))
    witness_detProbTransfer_outside_exact.1
  exact ⟨h.1, h.2.1⟩

/-- Non-vacuity certificates for BOTH `EmpiricalCert.heldoutClopperPearsonFamily` and
`EmpiricalCert.heldoutCertificateFamily` on `stdUniformIIDSetup n`, propagated along kernel-checked
`heldoutClopperPearson_dominates_fixedThreshold`. -/
theorem nonvacuous_heldout_clopperPearson_and_certificate
    {n k : ℕ} {p_ce q_emp δ : ℝ} (hp : 0 ≤ p_ce) (hq : (n : ℝ) * q_emp ≤ (k : ℝ))
    (hcdf : binomCdf n k p_ce ≤ δ) :
    WellPosedSequentNonVacuous
      (heldoutClopperPearsonFamily (n := n) (X := Bool) (Y := Bool) (O := Bool) (U := Bool)
        true δ).region
      (heldoutClopperPearsonFamily (n := n) (X := Bool) (Y := Bool) (O := Bool) (U := Bool)
        true δ).conclusion ∧
    WellPosedSequentNonVacuous
      (heldoutCertificateFamily (n := n) (X := Bool) (Y := Bool) (O := Bool) (U := Bool)
        true k p_ce q_emp δ hp hq hcdf).region
      (heldoutCertificateFamily (n := n) (X := Bool) (Y := Bool) (O := Bool) (U := Bool)
        true k p_ce q_emp δ hp hq hcdf).conclusion := by
  have hw : WellPosedWitnessed
      (heldoutCertificateFamily (n := n) (X := Bool) (Y := Bool) (O := Bool) (U := Bool)
        true k p_ce q_emp δ hp hq hcdf).region :=
    ⟨stdUniformIIDSetup n,
      ⟨(stdUniformIIDSetup_wellPosed n).prob_population,
        (stdUniformIIDSetup_wellPosed n).markov_task,
        stdUniformIIDSetup_iid n,
        pointLossReal_zero_or_one (stdUniformIIDSetup n) (stdUniformIIDSetup_zeroOne n) true,
        measurable_of_countable _⟩,
      stdUniformIIDSetup_wellPosed n⟩
  have h := dominates_wellPosedNonvacuous_left
    (heldoutClopperPearsonFamily (n := n) (X := Bool) (Y := Bool) (O := Bool) (U := Bool) true δ)
    (heldoutClopperPearson_dominates_fixedThreshold (n := n) (X := Bool) (Y := Bool) (O := Bool)
      (U := Bool) true k p_ce q_emp δ hp hq hcdf)
    hw
  exact ⟨h.1, h.2.1⟩

/-- Non-vacuous `WellPosedSequentNonVacuous` certificates for BOTH
`TrainedTransfer.trainedStabilityNearTaskFamily` and `trainedRidgeNIndependentFamily` on
`stdUniformIIDSetup 2` (propagated along `trainedStabilityNearTask_dominates_fintype`). -/
theorem nonvacuous_trained_near_transfer :
    WellPosedSequentNonVacuous
      (trainedStabilityNearTaskFamily (n := 2) (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool)
        (U := Bool) {Kernel.deterministic id measurable_id}
        (fun _ h => by subst h; infer_instance) (fun _ => true) 1 0 0 le_rfl
        (ENNReal.ofReal (1 / 4 : ℝ)) ENNReal.ofReal_ne_top).region
      (trainedStabilityNearTaskFamily (n := 2) (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool)
        (U := Bool) {Kernel.deterministic id measurable_id}
        (fun _ h => by subst h; infer_instance) (fun _ => true) 1 0 0 le_rfl
        (ENNReal.ofReal (1 / 4 : ℝ)) ENNReal.ofReal_ne_top).conclusion := by
  have hw : WellPosedWitnessed
      (trainedStabilityFintypeSpec (n := 2) (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool)
        (U := Bool) {Kernel.deterministic id measurable_id} (fun _ => true) 1 0 0
        (ENNReal.ofReal (1 / 4 : ℝ))).region := by
    refine ⟨stdUniformIIDSetup 2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, stdUniformIIDSetup_wellPosed 2⟩
    · refine (kernelDistToSet_le (Set.mem_singleton _)).trans ?_
      change kernelTaskDist (stdUniformIIDSetup 2).world.population
        (Kernel.deterministic id measurable_id) (Kernel.deterministic id measurable_id) ≤ _
      simp
    · exact (stdUniformIIDSetup_wellPosed 2).prob_population
    · exact (stdUniformIIDSetup_wellPosed 2).markov_task
    · exact stdUniformIIDSetup_iid 2
    · intro θ z
      unfold pointLossReal pointLoss stdUniformIIDSetup stdBoolZeroOneLoss
      rw [EReal.toReal_coe]
      split_ifs <;> norm_num
    · intro S i z' z
      simp
    · rintro κ rfl
      have hrisk0 : StatLean.StatisticalLearning.risk
          ((stdUniformIIDSetup 2).world.population ⊗ₘ Kernel.deterministic id measurable_id)
          (pointLossReal (stdUniformIIDSetup 2)) true = 0 := by
        have hdet : Task.Deterministic (stdUniformIIDSetup 2).world.task id :=
          stdUniformIIDSetup_deterministic 2
        have hsf : SFinite (stdUniformIIDSetup 2).world.population := by
          dsimp [stdUniformIIDSetup]; infer_instance
        have hEq := realRisk_eq_integral (stdUniformIIDSetup 2) (θ := true) hdet
          (measurable_of_countable _)
        change realRisk (stdUniformIIDSetup 2) true = 0
        rw [hEq]
        have hpt : (fun x : Bool =>
            ((stdUniformIIDSetup 2).loss ((stdUniformIIDSetup 2).model true x) (id x)).toReal) =
            fun _ => 0 := by
          funext x; simp [stdUniformIIDSetup, stdBoolModel, stdBoolZeroOneLoss]
        rw [hpt, integral_zero]
      simp [hrisk0]
  have h := dominates_wellPosedNonvacuous_left
    (trainedStabilityNearTaskFamily (n := 2) (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool)
      (U := Bool) {Kernel.deterministic id measurable_id}
      (fun _ h => by subst h; infer_instance) (fun _ => true) 1 0 0 le_rfl
      (ENNReal.ofReal (1 / 4 : ℝ)) ENNReal.ofReal_ne_top)
    (generalMeasurable_trainedStability_dominates_fintype (n := 2) (X := Bool) (Y := Bool)
      (O := Bool) (Θ := Bool) (U := Bool) {Kernel.deterministic id measurable_id}
      (fun _ h => by subst h; infer_instance) (fun _ => true) 1 0 0 le_rfl
      (ENNReal.ofReal (1 / 4 : ℝ)) ENNReal.ofReal_ne_top)
    hw
  exact h.1

end BridgeNonVacuity

/-! ## Section 6: Exported `TheoremFamily` & Kernel-Checked `Dominates` Edge -/

section FamiliesAndDominance

/-- General deterministic `0-1` zero-Bayes-risk `TheoremFamily` on any probability-population
`BatchSetup` (no uniformity restriction needed!). -/
def zeroBayesProbDetFamily {X Y Θ U : Type*} [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := {s |
    Population.Probability s.world.population ∧
    (∃ f : X → Y, Task.Deterministic s.world.task f) ∧
    Objective.ZeroOne s.loss}
  conclusion := fun s => ennBayesRisk s = 0
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := by
    rintro s ⟨hP, ⟨f, hdet⟩, hl⟩
    have : IsProbabilityMeasure s.world.population := hP
    unfold ennBayesRisk dataLaw
    have hfun : ∀ g : {g : X → Y // Measurable g},
        (fun z : X × Y => (s.loss (g.val z.1) z.2).toENNReal) =
          fun z : X × Y => if g.val z.1 = z.2 then (0 : ℝ≥0∞) else 1 := by
      intro g; funext z; rw [hl]
      by_cases h : g.val z.1 = z.2
      · simp [h]
      · simp only [h, ↓reduceIte]
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top (1 : ℝ)), EReal.toReal_coe, ENNReal.ofReal_one]
    simp_rw [hfun]
    exact hdet.zeroOne_bayesEnnRisk_eq_zero s.world

/-- Uniform finite-population specialization of `zeroBayesProbDetFamily`. -/
def zeroBayesUniformDetFamily {X Y Θ U : Type*} [Fintype X] [Nonempty X] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSpace U]
    (n : ℕ) (f : X → Y) :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := {s |
    Population.Uniform s.world.population ∧
    Task.Deterministic s.world.task f ∧
    Objective.ZeroOne s.loss}
  conclusion := fun s => ennBayesRisk s = 0
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := fun s ⟨hU, hdet, hl⟩ =>
    (zeroBayesProbDetFamily (X := X) (Y := Y) (Θ := Θ) (U := U) n).proved s
      ⟨hU.probability, ⟨f, hdet⟩, hl⟩

/-- **Kernel-checked dominance**: arbitrary-probability deterministic zero-Bayes-risk strictly
dominates uniform-population fixed-target zero-Bayes-risk (`zeroBayesProbDet ⪰ zeroBayesUniformDet`). -/
theorem zeroBayesProbDet_dominates_uniform {X Y Θ U : Type*} [Fintype X] [Nonempty X]
    [DecidableEq Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSpace U]
    (n : ℕ) (f : X → Y) :
    Dominates
      (zeroBayesProbDetFamily (X := X) (Y := Y) (Θ := Θ) (U := U) n).toClaimSpec
      (zeroBayesUniformDetFamily (X := X) (Y := Y) (Θ := Θ) (U := U) n f).toClaimSpec :=
  ⟨fun _ ⟨hU, hdet, hl⟩ => ⟨hU.probability, ⟨f, hdet⟩, hl⟩, fun _ _ h => h⟩

/-- Well-posed non-vacuity of `zeroBayesProbDetFamily` propagated upward from `stdUniformIIDSetup n`
via `zeroBayesProbDet_dominates_uniform`. -/
theorem nonvacuous_zeroBayesProbDetFamily (n : ℕ) :
    WellPosedSequentNonVacuous
      (zeroBayesProbDetFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) n).region
      (zeroBayesProbDetFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) n).conclusion := by
  have hw : WellPosedWitnessed
      (zeroBayesUniformDetFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) n id).region :=
    ⟨stdUniformIIDSetup n,
      ⟨stdUniformIIDSetup_uniform n, stdUniformIIDSetup_deterministic n,
        stdUniformIIDSetup_zeroOne n⟩,
      stdUniformIIDSetup_wellPosed n⟩
  exact (dominates_wellPosedNonvacuous_left
    (zeroBayesProbDetFamily (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) n)
    (zeroBayesProbDet_dominates_uniform (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) n id)
    hw).1

end FamiliesAndDominance

end OpenTheory.Theorems.Witnesses.CoreSetting
