import Assumptions.Basic
import Assumptions.Logic
import Assumptions.Near
import Assumptions.Population
import Assumptions.Task
import Assumptions.Sampling
import Assumptions.Extensions
import Assumptions.Generative.WellPosed
import Assumptions.Generative.Guarded
import Assumptions.Generative.Contexts
import Objects.Optimizer.Algorithm
import Objects.Protocol
import Objects.Setup
import Objects.Metrics
import Objects.Objective.Combinators
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling

/-! # Bidirectional Compatibility Bridges: Legacy `Assumptions.*` ↔ New Layer 2/3 Spine

Layer 3 (`Assumptions.Compat`) provides lossless, kernel-checked bidirectional bridges between the
legacy learning-space declarations (`Assumptions.Algorithm`, `Assumptions.Setting`,
`Assumptions.Region`, `Assumptions.Holds`, `Assumptions.Near`, `Assumptions.{Population,Task,Sampling}`,
`Assumptions.Extensions`, `Assumptions.Generative.WellPosedSetting`, `Assumptions.Generative.Guarded*`,
and all 14 sibling contexts of `Assumptions.Generative.Contexts`) and the new unified spine
(`Objects.Optimizer.*`, `Objects.Protocol`, `Objects.Setup`, `Objects.Metrics`,
`Objects.Objective.Combinators`, `Assumptions.Lattice`, and `Assumptions.World.*`):

1. **Algorithms**: exact bijection `Assumptions.Algorithm ↔ Objects.Optimizer.DiscreteAlgorithm`,
   lossless embedding into `Objects.Optimizer.Algorithm ℕ D U Θ`, and exact `stateLaw` / `paramLaw`
   preservation;
2. **Settings & Well-Posedness**: lossless `toBatchSetup : Assumptions.Setting → Objects.BatchSetup`
   plus exact inverse `fromBatchSetup` on discrete-step real-loss setups, preserving `dataLaw`,
   `stateLaw`, `paramLaw`, `withAlgorithm`, `WellPosedSetting → Setup.WellPosed`, and exact
   characterization `wellPosedSetting_iff_toBatchSetup_wellPosed`;
3. **Regions, `Holds`, Witnessing, and `Near` Metrics**: `liftRegion` / `pullbackRegion`, exact
   `holds_iff_holds_toBatchSetup`, `taskDist_eq`, `distToSet_eq`, `near_iff_nearDetTask`,
   `toMetricsTestClass ↔ ofMetricsTestClass`, `ipmDist_eq`, `nearPopulation_iff_nearPopulationIPM`,
   and deterministic-to-noisy `near_implies_nearTask`;
4. **World Axis & Guarded Primitives**: exact `↔` bridges across `Population`, `Task`, `Sampling`,
   `Guarded*`, `Stream`, and `RandomSize`;
5. **All 14 Sibling Contexts (`Assumptions.Generative.Contexts`)**: lossless adapters and
   roundtrip / value-preservation theorems for `CoupledContext`, `StreamContext`,
   `AdvOnlineContext`, `RandomSizeContext`, `AdaptiveFactoredContext`, `SeqContext`, `ICLContext`,
   `GenMeasContext`, `GenMetricContext`, `GenDiffContext`, `GenLatentContext`, `MultiDistContext`,
   `AdaptContext`, `SaddleContext`, `PairedContext`, and `ScaleContext`.
-/

noncomputable section

universe u

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace OpenTheory.Assumptions.Compat

/-! ## 1. Algorithm Bridges (`Assumptions.Algorithm` ↔ `Objects.Optimizer.DiscreteAlgorithm`) -/

section AlgorithmBridge

variable {D U Θ : Type*} [MeasurableSpace U]

/-- Convert a legacy `Assumptions.Algorithm` to `Objects.Optimizer.DiscreteAlgorithm`. -/
def toDiscreteAlgorithm (A : OpenTheory.Assumptions.Algorithm D U Θ) :
    OpenTheory.Objects.Optimizer.DiscreteAlgorithm D U Θ where
  init := A.init
  step := A.step
  params := A.params

/-- Convert an `Objects.Optimizer.DiscreteAlgorithm` back to a legacy `Assumptions.Algorithm`. -/
def ofDiscreteAlgorithm (A : OpenTheory.Objects.Optimizer.DiscreteAlgorithm D U Θ) :
    OpenTheory.Assumptions.Algorithm D U Θ where
  init := A.init
  step := A.step
  params := A.params

/-- Embed a legacy `Assumptions.Algorithm` into unified `Objects.Optimizer.Algorithm ℕ D U Θ`. -/
def toAlgorithm (A : OpenTheory.Assumptions.Algorithm D U Θ) :
    OpenTheory.Objects.Optimizer.Algorithm ℕ D U Θ :=
  (toDiscreteAlgorithm A).toAlgorithm

@[simp]
theorem ofDiscreteAlgorithm_toDiscreteAlgorithm (A : OpenTheory.Assumptions.Algorithm D U Θ) :
    ofDiscreteAlgorithm (toDiscreteAlgorithm A) = A := by
  cases A
  rfl

@[simp]
theorem toDiscreteAlgorithm_ofDiscreteAlgorithm
    (A : OpenTheory.Objects.Optimizer.DiscreteAlgorithm D U Θ) :
    toDiscreteAlgorithm (ofDiscreteAlgorithm A) = A := by
  cases A
  rfl

/-- Exact preservation of iterative state laws under `toDiscreteAlgorithm`. -/
theorem toDiscreteAlgorithm_stateLaw (A : OpenTheory.Assumptions.Algorithm D U Θ) (d : D) (t : ℕ) :
    (toDiscreteAlgorithm A).stateLaw d t = A.stateLaw d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((toDiscreteAlgorithm A).stateLaw d t).bind (A.step t d) =
      (A.stateLaw d t).bind (A.step t d)
    rw [ih]

/-- Exact preservation of parameter laws under `toDiscreteAlgorithm`. -/
theorem toDiscreteAlgorithm_paramLaw [MeasurableSpace Θ]
    (A : OpenTheory.Assumptions.Algorithm D U Θ) (d : D) (t : ℕ) :
    (toDiscreteAlgorithm A).paramLaw d t = A.paramLaw d t := by
  unfold OpenTheory.Objects.Optimizer.DiscreteAlgorithm.paramLaw
    OpenTheory.Assumptions.Algorithm.paramLaw
  rw [toDiscreteAlgorithm_stateLaw]
  rfl

/-- Exact preservation of state laws under unified `toAlgorithm`. -/
theorem toAlgorithm_stateLaw (A : OpenTheory.Assumptions.Algorithm D U Θ) (d : D) (t : ℕ) :
    (toAlgorithm A).stateLaw d t = A.stateLaw d t :=
  toDiscreteAlgorithm_stateLaw A d t

/-- Exact preservation of parameter laws under unified `toAlgorithm`. -/
theorem toAlgorithm_paramLaw [MeasurableSpace Θ]
    (A : OpenTheory.Assumptions.Algorithm D U Θ) (d : D) (t : ℕ) :
    (toAlgorithm A).paramLaw d t = A.paramLaw d t :=
  toDiscreteAlgorithm_paramLaw A d t

/-- Exact preservation of state laws under `ofDiscreteAlgorithm`. -/
theorem ofDiscreteAlgorithm_stateLaw
    (A : OpenTheory.Objects.Optimizer.DiscreteAlgorithm D U Θ) (d : D) (t : ℕ) :
    (ofDiscreteAlgorithm A).stateLaw d t = A.stateLaw d t := by
  have h := toDiscreteAlgorithm_stateLaw (ofDiscreteAlgorithm A) d t
  rw [toDiscreteAlgorithm_ofDiscreteAlgorithm] at h
  exact h.symm

/-- Exact preservation of parameter laws under `ofDiscreteAlgorithm`. -/
theorem ofDiscreteAlgorithm_paramLaw [MeasurableSpace Θ]
    (A : OpenTheory.Objects.Optimizer.DiscreteAlgorithm D U Θ) (d : D) (t : ℕ) :
    (ofDiscreteAlgorithm A).paramLaw d t = A.paramLaw d t := by
  unfold OpenTheory.Assumptions.Algorithm.paramLaw
    OpenTheory.Objects.Optimizer.DiscreteAlgorithm.paramLaw
  rw [ofDiscreteAlgorithm_stateLaw]
  rfl

end AlgorithmBridge

/-! ## 2. `Assumptions.Setting` ↔ `Objects.BatchSetup` and `WellPosedSetting` Bridges -/

section SettingBridge

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- Lossless embedding of a legacy `Assumptions.Setting` into `Objects.BatchSetup`. -/
def toBatchSetup (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    OpenTheory.Objects.BatchSetup X Y O Θ U n where
  world := { population := s.population, task := s.task }
  sampling := s.sampling
  model := s.model
  algorithm := toAlgorithm s.algorithm
  loss := fun o y => (s.loss o y : EReal)

/-- Extract a legacy `Assumptions.Setting` from an `Objects.BatchSetup` equipped with a discrete
step realization `A` (converting `EReal` losses via `EReal.toReal`). -/
def fromBatchSetup (b : OpenTheory.Objects.BatchSetup X Y O Θ U n)
    (A : OpenTheory.Objects.Optimizer.DiscreteAlgorithm (Fin n → X × Y) U Θ) :
    OpenTheory.Assumptions.Setting X Y O Θ U n where
  population := b.world.population
  task := b.world.task
  sampling := b.sampling
  model := b.model
  algorithm := ofDiscreteAlgorithm A
  loss := fun o y => (b.loss o y).toReal

@[simp]
theorem toBatchSetup_population (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    (toBatchSetup s).world.population = s.population := rfl

@[simp]
theorem toBatchSetup_task (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    (toBatchSetup s).world.task = s.task := rfl

@[simp]
theorem toBatchSetup_dataLaw (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    (toBatchSetup s).world.dataLaw = s.law := rfl

@[simp]
theorem toBatchSetup_sampling (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    (toBatchSetup s).sampling = s.sampling := rfl

@[simp]
theorem toBatchSetup_model (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    (toBatchSetup s).model = s.model := rfl

@[simp]
theorem toBatchSetup_loss (s : OpenTheory.Assumptions.Setting X Y O Θ U n) (o : O) (y : Y) :
    (toBatchSetup s).loss o y = (s.loss o y : EReal) := rfl

@[simp]
theorem toBatchSetup_loss_toReal (s : OpenTheory.Assumptions.Setting X Y O Θ U n) (o : O) (y : Y) :
    ((toBatchSetup s).loss o y).toReal = s.loss o y :=
  EReal.toReal_coe (s.loss o y)

theorem toBatchSetup_stateLaw (s : OpenTheory.Assumptions.Setting X Y O Θ U n)
    (d : Fin n → X × Y) (t : ℕ) :
    (toBatchSetup s).algorithm.stateLaw d t = s.algorithm.stateLaw d t :=
  toAlgorithm_stateLaw s.algorithm d t

theorem toBatchSetup_paramLaw [MeasurableSpace Θ] (s : OpenTheory.Assumptions.Setting X Y O Θ U n)
    (d : Fin n → X × Y) (t : ℕ) :
    (toBatchSetup s).algorithm.paramLaw d t = s.algorithm.paramLaw d t :=
  toAlgorithm_paramLaw s.algorithm d t

theorem toBatchSetup_withAlgorithm (s : OpenTheory.Assumptions.Setting X Y O Θ U n)
    (A : OpenTheory.Assumptions.Algorithm (Fin n → X × Y) U Θ) :
    toBatchSetup (s.withAlgorithm A) = (toBatchSetup s).withAlgorithm (toAlgorithm A) := rfl

/-- Exact roundtrip: `fromBatchSetup (toBatchSetup s) (toDiscreteAlgorithm s.algorithm) = s`. -/
theorem fromBatchSetup_toBatchSetup (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    fromBatchSetup (toBatchSetup s) (toDiscreteAlgorithm s.algorithm) = s := by
  cases s with
  | mk pop tsk samp mod alg loss =>
    unfold fromBatchSetup toBatchSetup
    simp only [ofDiscreteAlgorithm_toDiscreteAlgorithm, EReal.toReal_coe]

/-- Exact reverse roundtrip for any `BatchSetup` backed by a discrete algorithm `A` and finite
`EReal`-valued loss. -/
theorem toBatchSetup_fromBatchSetup (b : OpenTheory.Objects.BatchSetup X Y O Θ U n)
    (A : OpenTheory.Objects.Optimizer.DiscreteAlgorithm (Fin n → X × Y) U Θ)
    (halg : A.toAlgorithm = b.algorithm)
    (hfin : ∀ o y, b.loss o y ≠ ⊤ ∧ b.loss o y ≠ ⊥) :
    toBatchSetup (fromBatchSetup b A) = b := by
  cases b with
  | mk world samp mod alg loss =>
    cases world with
    | mk pop tsk =>
      unfold toBatchSetup fromBatchSetup toAlgorithm
      dsimp only at halg hfin ⊢
      rw [toDiscreteAlgorithm_ofDiscreteAlgorithm, halg]
      congr 1
      funext o y
      exact EReal.coe_toReal (hfin o y).1 (hfin o y).2

/-- Every legacy `WellPosedSetting s` upgrades unconditionally to `(toBatchSetup s).WellPosed`. -/
theorem toBatchSetup_wellPosed_of_wellPosedSetting [MeasurableSpace Θ]
    {s : OpenTheory.Assumptions.Setting X Y O Θ U n}
    (h : OpenTheory.Generative.WellPosedSetting s) :
    (toBatchSetup s).WellPosed where
  prob_population := h.prob_population
  markov_task := h.markov_task
  prob_sampling := h.prob_sampling
  prob_init := h.prob_init
  prob_stateLaw := fun d t => by
    rw [toBatchSetup_stateLaw]
    exact h.isProbabilityMeasure_stateLaw d t
  meas_stateLaw := fun t => by
    have heq : (fun d : Fin n → X × Y => (toBatchSetup s).algorithm.stateLaw d t) =
        (fun d : Fin n → X × Y => s.algorithm.stateLaw d t) :=
      funext fun d => toBatchSetup_stateLaw s d t
    rw [heq]
    exact h.measurable_stateLaw t
  meas_params := h.meas_params
  nonempty_params := h.nonempty_params
  meas_pointLoss := continuous_coe_real_ereal.measurable.comp h.meas_pointLoss
  loss_ne_bot := fun o y => EReal.coe_ne_bot (s.loss o y)

/-- Exact bidirectional equivalence between `WellPosedSetting s` and `(toBatchSetup s).WellPosed`
paired with the discrete one-step measurability and probability guards. -/
theorem wellPosedSetting_iff_toBatchSetup_wellPosed [MeasurableSpace Θ]
    (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    OpenTheory.Generative.WellPosedSetting s ↔
      (toBatchSetup s).WellPosed ∧
        (∀ t : ℕ, Measurable (fun p : (Fin n → X × Y) × U => s.algorithm.step t p.1 p.2)) ∧
        (∀ (t : ℕ) (d : Fin n → X × Y) (u : U), IsProbabilityMeasure (s.algorithm.step t d u)) := by
  constructor
  · intro h
    exact ⟨toBatchSetup_wellPosed_of_wellPosedSetting h, h.meas_step, h.prob_step⟩
  · rintro ⟨hwp, hmeas_step, hprob_step⟩
    refine
      { prob_population := hwp.prob_population
        markov_task := hwp.markov_task
        prob_sampling := hwp.prob_sampling
        prob_init := hwp.prob_init
        meas_step := hmeas_step
        prob_step := hprob_step
        meas_params := hwp.meas_params
        nonempty_params := hwp.nonempty_params
        meas_pointLoss := ?_ }
    have hcomp : (fun p : Θ × (X × Y) => s.pointLoss p.1 p.2) =
        EReal.toReal ∘ (fun p : Θ × (X × Y) => (toBatchSetup s).loss ((toBatchSetup s).model p.1 p.2.1) p.2.2) := by
      funext p
      exact (EReal.toReal_coe (s.pointLoss p.1 p.2)).symm
    rw [hcomp]
    exact measurable_ereal_toReal.comp hwp.meas_pointLoss

/-- World and sampling well-posedness component for a legacy `Assumptions.Setting`. -/
structure WorldSamplingWellPosed (s : OpenTheory.Assumptions.Setting X Y O Θ U n) : Prop where
  prob_population : IsProbabilityMeasure s.population
  markov_task : IsMarkovKernel s.task
  prob_sampling : IsProbabilityMeasure s.sampling

/-- State-law well-posedness component for a legacy `Assumptions.Algorithm`. -/
structure AlgorithmStateWellPosed [MeasurableSpace Θ]
    (A : OpenTheory.Assumptions.Algorithm (Fin n → X × Y) U Θ) : Prop where
  prob_init : IsProbabilityMeasure A.init
  prob_stateLaw : ∀ d t, IsProbabilityMeasure (A.stateLaw d t)
  meas_stateLaw : ∀ t, Measurable (fun d => A.stateLaw d t)
  meas_params : Measurable A.params

/-- Exact equivalence for `(toBatchSetup s).WellPosed` in terms of `s`'s own fields. -/
theorem toBatchSetup_wellPosed_iff [MeasurableSpace Θ]
    (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    (toBatchSetup s).WellPosed ↔
      WorldSamplingWellPosed s ∧
      AlgorithmStateWellPosed s.algorithm ∧
      Nonempty Θ ∧
      Measurable (fun p : Θ × (X × Y) => s.pointLoss p.1 p.2) := by
  constructor
  · intro h
    have hloss : Measurable (fun p : Θ × (X × Y) => s.pointLoss p.1 p.2) := by
      have hcomp : (fun p : Θ × (X × Y) => s.pointLoss p.1 p.2) =
          EReal.toReal ∘
            (fun p : Θ × (X × Y) => (toBatchSetup s).loss ((toBatchSetup s).model p.1 p.2.1) p.2.2) := by
        funext p
        exact (EReal.toReal_coe (s.pointLoss p.1 p.2)).symm
      rw [hcomp]
      exact measurable_ereal_toReal.comp h.meas_pointLoss
    refine ⟨⟨h.prob_population, h.markov_task, h.prob_sampling⟩,
      ⟨h.prob_init, ?_, ?_, h.meas_params⟩, h.nonempty_params, hloss⟩
    · intro d t
      have hst := h.prob_stateLaw d t
      rwa [toBatchSetup_stateLaw] at hst
    · intro t
      have hm := h.meas_stateLaw t
      have heq : (fun d : Fin n → X × Y => (toBatchSetup s).algorithm.stateLaw d t) =
          (fun d : Fin n → X × Y => s.algorithm.stateLaw d t) :=
        funext fun d => toBatchSetup_stateLaw s d t
      rwa [heq] at hm
  · rintro ⟨hws, halg, hne, hloss⟩
    refine
      { prob_population := hws.prob_population
        markov_task := hws.markov_task
        prob_sampling := hws.prob_sampling
        prob_init := halg.prob_init
        prob_stateLaw := fun d t => by rw [toBatchSetup_stateLaw]; exact halg.prob_stateLaw d t
        meas_stateLaw := fun t => by
          have heq : (fun d : Fin n → X × Y => (toBatchSetup s).algorithm.stateLaw d t) =
              (fun d : Fin n → X × Y => s.algorithm.stateLaw d t) :=
            funext fun d => toBatchSetup_stateLaw s d t
          rw [heq]
          exact halg.meas_stateLaw t
        meas_params := halg.meas_params
        nonempty_params := hne
        meas_pointLoss := continuous_coe_real_ereal.measurable.comp hloss
        loss_ne_bot := fun o y => EReal.coe_ne_bot (s.loss o y) }

end SettingBridge

/-! ## 3. Regions, `Holds`, Non-Vacuity, and `Near` Metric Bridges -/

section RegionAndNearBridge

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- Push forward a legacy `Assumptions.Region` into `Assumptions.Lattice.BatchRegion`. -/
def liftRegion (R : OpenTheory.Assumptions.Region X Y O Θ U n) :
    OpenTheory.Assumptions.Lattice.BatchRegion X Y O Θ U n :=
  toBatchSetup '' R

/-- Pull back a `Lattice.BatchRegion` along `toBatchSetup` into a legacy `Assumptions.Region`. -/
def pullbackRegion (R' : OpenTheory.Assumptions.Lattice.BatchRegion X Y O Θ U n) :
    OpenTheory.Assumptions.Region X Y O Θ U n :=
  toBatchSetup ⁻¹' R'

/-- Exact guarantee equivalence between legacy `Assumptions.Holds` on `R` and new
`Assumptions.Lattice.Holds` on `liftRegion R`. -/
theorem holds_iff_holds_toBatchSetup (R : OpenTheory.Assumptions.Region X Y O Θ U n)
    (G' : OpenTheory.Objects.BatchSetup X Y O Θ U n → Prop) :
    OpenTheory.Assumptions.Holds R (G' ∘ toBatchSetup) ↔
      OpenTheory.Assumptions.Lattice.Holds (liftRegion R) G' := by
  constructor
  · rintro h b ⟨s, hs, rfl⟩
    exact h s hs
  · intro h s hs
    exact h (toBatchSetup s) ⟨s, hs, rfl⟩

/-- Any guarantee proved on a new `Lattice.BatchRegion R'` immediately transfers to the pulled-back
legacy `Assumptions.Region`. -/
theorem holds_pullback_of_holds (R' : OpenTheory.Assumptions.Lattice.BatchRegion X Y O Θ U n)
    {G' : OpenTheory.Objects.BatchSetup X Y O Θ U n → Prop}
    (h : OpenTheory.Assumptions.Lattice.Holds R' G') :
    OpenTheory.Assumptions.Holds (pullbackRegion R') (G' ∘ toBatchSetup) :=
  fun s hs => h (toBatchSetup s) hs

/-- Exact characterization of `Holds` on `pullbackRegion R'`. -/
theorem holds_pullback_iff (R' : OpenTheory.Assumptions.Lattice.BatchRegion X Y O Θ U n)
    (G' : OpenTheory.Objects.BatchSetup X Y O Θ U n → Prop) :
    OpenTheory.Assumptions.Holds (pullbackRegion R') (G' ∘ toBatchSetup) ↔
      OpenTheory.Assumptions.Lattice.Holds (R' ∩ Set.range toBatchSetup) G' := by
  constructor
  · rintro h b ⟨hbR, s, rfl⟩
    exact h s hbR
  · intro h s hs
    exact h (toBatchSetup s) ⟨hs, s, rfl⟩

@[simp]
theorem pullbackRegion_ofPopulation (P : Measure X → Prop) :
    pullbackRegion (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (n := n)
      (OpenTheory.Assumptions.Lattice.Region.ofPopulation P) =
      OpenTheory.Assumptions.Region.ofPopulation P := rfl

@[simp]
theorem pullbackRegion_ofTask (P : Kernel X Y → Prop) :
    pullbackRegion (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (n := n)
      (OpenTheory.Assumptions.Lattice.Region.ofTask P) =
      OpenTheory.Assumptions.Region.ofTask P := rfl

@[simp]
theorem pullbackRegion_ofSampling (P : Measure (Fin n → X × Y) → Prop) :
    pullbackRegion (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (n := n)
      (OpenTheory.Assumptions.Lattice.Region.ofSampling P) =
      OpenTheory.Assumptions.Region.ofSampling P := rfl

@[simp]
theorem pullbackRegion_ofModel (P : (Θ → X → O) → Prop) :
    pullbackRegion (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (n := n)
      (OpenTheory.Assumptions.Lattice.Region.ofModel P) =
      OpenTheory.Assumptions.Region.ofModel P := rfl

/-- Non-vacuity equivalence for lifted regions. -/
theorem witnessed_liftRegion_iff (R : OpenTheory.Assumptions.Region X Y O Θ U n) :
    OpenTheory.Assumptions.Lattice.Witnessed (liftRegion R) ↔ R.Nonempty :=
  Set.image_nonempty

/-- Any well-posed witness in a legacy region yields a `WellPosedWitnessed` certificate on
`liftRegion R`. -/
theorem wellPosedWitnessed_liftRegion_of_wellPosed [MeasurableSpace Θ]
    {R : OpenTheory.Assumptions.Region X Y O Θ U n}
    (hw : ∃ s ∈ R, OpenTheory.Generative.WellPosedSetting s) :
    OpenTheory.Assumptions.Lattice.WellPosedWitnessed (liftRegion R) := by
  obtain ⟨s, hs, hwp⟩ := hw
  exact ⟨toBatchSetup s, ⟨s, hs, rfl⟩, toBatchSetup_wellPosed_of_wellPosedSetting hwp⟩

/-! ### Task Distance, `Near` ↔ `NearDetTask`, and `ipmDist` / `NearPopulation` Bridges -/

omit [MeasurableSpace Y] in
theorem taskDist_eq (P : Measure X) (f g : X → Y) :
    OpenTheory.Assumptions.taskDist P f g = OpenTheory.Objects.Metrics.taskDist P f g := rfl

omit [MeasurableSpace Y] in
theorem distToSet_eq (P : Measure X) (f : X → Y) (T : Set (X → Y)) :
    OpenTheory.Assumptions.distToSet P f T = OpenTheory.Objects.Metrics.distToSet P f T := rfl

theorem taskIn_iff_toBatchSetup_mem (s : OpenTheory.Assumptions.Setting X Y O Θ U n)
    (T : Set (X → Y)) :
    s ∈ OpenTheory.Assumptions.TaskIn T ↔
      toBatchSetup s ∈ OpenTheory.Assumptions.Lattice.TaskIn T :=
  Iff.rfl

/-- Exact equivalence between legacy `Assumptions.Near ε T` and new
`Assumptions.Lattice.NearDetTask ε T`. -/
theorem near_iff_nearDetTask (s : OpenTheory.Assumptions.Setting X Y O Θ U n)
    (ε : ℝ≥0∞) (T : Set (X → Y)) :
    s ∈ OpenTheory.Assumptions.Near ε T ↔
      toBatchSetup s ∈ OpenTheory.Assumptions.Lattice.NearDetTask ε T :=
  Iff.rfl

theorem pullbackRegion_nearDetTask (ε : ℝ≥0∞) (T : Set (X → Y)) :
    pullbackRegion (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (n := n)
      (OpenTheory.Assumptions.Lattice.NearDetTask ε T) =
      OpenTheory.Assumptions.Near ε T := rfl

/-- Deterministic-to-noisy neighborhood upgrade: under `[MeasurableEq Y]`, if `s ∈ Near ε T` and
every target in `T` is measurable, then `toBatchSetup s` lies in the noisy kernel neighborhood
`NearTask ε` of the corresponding deterministic Markov kernels. -/
theorem near_implies_nearTask [MeasurableEq Y]
    {s : OpenTheory.Assumptions.Setting X Y O Θ U n} {ε : ℝ≥0∞} {T : Set (X → Y)}
    (hmeas : ∀ g ∈ T, Measurable g)
    (hs : s ∈ OpenTheory.Assumptions.Near ε T) :
    toBatchSetup s ∈ OpenTheory.Assumptions.Lattice.NearTask ε
      {κ : Kernel X Y | ∃ g ∈ T, ∀ x, κ x = Measure.dirac (g x)} := by
  obtain ⟨f, hf, hdist⟩ := hs
  change OpenTheory.Objects.Metrics.kernelDistToSet s.population s.task
      {κ : Kernel X Y | ∃ g ∈ T, ∀ x, κ x = Measure.dirac (g x)} ≤ ε
  refine le_trans ?_ hdist
  refine le_iInf₂ fun g hg => ?_
  let κg : Kernel X Y := Kernel.deterministic g (hmeas g hg)
  have hκg_mem : κg ∈ {κ : Kernel X Y | ∃ g' ∈ T, ∀ x, κ x = Measure.dirac (g' x)} :=
    ⟨g, hg, fun x => Kernel.deterministic_apply (hmeas g hg) x⟩
  have hle : OpenTheory.Objects.Metrics.kernelDistToSet s.population s.task
      {κ : Kernel X Y | ∃ g' ∈ T, ∀ x, κ x = Measure.dirac (g' x)} ≤
      OpenTheory.Objects.Metrics.kernelTaskDist s.population s.task κg :=
    OpenTheory.Objects.Metrics.kernelDistToSet_le hκg_mem
  have heq : OpenTheory.Objects.Metrics.kernelTaskDist s.population s.task κg =
      OpenTheory.Assumptions.taskDist s.population f g :=
    OpenTheory.Objects.Metrics.kernelTaskDist_deterministic_of_measurableEq s.population hf
      (fun x => Kernel.deterministic_apply (hmeas g hg) x)
  exact hle.trans_eq heq

/-- Convert a legacy `Assumptions.TestClass` to `Objects.Metrics.TestClass`. -/
def toMetricsTestClass (𝒯 : OpenTheory.Assumptions.TestClass X) :
    OpenTheory.Objects.Metrics.TestClass X where
  tests := 𝒯.tests
  bound := 𝒯.bound
  measurable := 𝒯.measurable
  bounded := 𝒯.bounded

/-- Convert an `Objects.Metrics.TestClass` back to a legacy `Assumptions.TestClass`. -/
def ofMetricsTestClass (𝒯 : OpenTheory.Objects.Metrics.TestClass X) :
    OpenTheory.Assumptions.TestClass X where
  tests := 𝒯.tests
  bound := 𝒯.bound
  measurable := 𝒯.measurable
  bounded := 𝒯.bounded

@[simp]
theorem ofMetricsTestClass_toMetricsTestClass (𝒯 : OpenTheory.Assumptions.TestClass X) :
    ofMetricsTestClass (toMetricsTestClass 𝒯) = 𝒯 := by
  cases 𝒯
  rfl

@[simp]
theorem toMetricsTestClass_ofMetricsTestClass (𝒯 : OpenTheory.Objects.Metrics.TestClass X) :
    toMetricsTestClass (ofMetricsTestClass 𝒯) = 𝒯 := by
  cases 𝒯
  rfl

theorem ipmDist_eq (𝒯 : OpenTheory.Assumptions.TestClass X) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    OpenTheory.Assumptions.ipmDist 𝒯 P Q =
      OpenTheory.Objects.Metrics.ipmDist (toMetricsTestClass 𝒯) P Q := rfl

/-- Exact equivalence between legacy `Assumptions.NearPopulation` and new
`Assumptions.Lattice.NearPopulationIPM`. -/
theorem nearPopulation_iff_nearPopulationIPM
    (s : OpenTheory.Assumptions.Setting X Y O Θ U n)
    (𝒯 : OpenTheory.Assumptions.TestClass X) (ε : ℝ≥0∞) (𝔓 : Set (Measure X)) :
    s ∈ OpenTheory.Assumptions.NearPopulation 𝒯 ε 𝔓 ↔
      toBatchSetup s ∈
        OpenTheory.Assumptions.Lattice.NearPopulationIPM (toMetricsTestClass 𝒯) ε 𝔓 :=
  Iff.rfl

theorem pullbackRegion_nearPopulationIPM
    (𝒯 : OpenTheory.Assumptions.TestClass X) (ε : ℝ≥0∞) (𝔓 : Set (Measure X)) :
    pullbackRegion (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (n := n)
      (OpenTheory.Assumptions.Lattice.NearPopulationIPM (toMetricsTestClass 𝒯) ε 𝔓) =
      OpenTheory.Assumptions.NearPopulation 𝒯 ε 𝔓 := rfl

end RegionAndNearBridge

/-! ## 4. World Axis, Guarded, Stream, and Random-Size Equivalences -/

section WorldAxisBridges

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

theorem population_dirac_iff (x₀ : X) (P : Measure X) :
    OpenTheory.Assumptions.Population.Dirac x₀ P ↔
      OpenTheory.Assumptions.World.Population.Dirac x₀ P := Iff.rfl

theorem population_uniform_iff [Fintype X] (P : Measure X) :
    OpenTheory.Assumptions.Population.Uniform P ↔
      OpenTheory.Assumptions.World.Population.Uniform P := Iff.rfl

theorem population_stdGaussian_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (P : Measure E) :
    OpenTheory.Assumptions.Population.StdGaussian P ↔
      OpenTheory.Assumptions.World.Population.StdGaussian P := Iff.rfl

theorem population_pushforward_iff {Z : Type*} [MeasurableSpace Z]
    (Q : Measure Z) (g : Z → X) (P : Measure X) :
    OpenTheory.Assumptions.Population.Pushforward Q g P ↔
      OpenTheory.Assumptions.World.Population.Pushforward Q g P := Iff.rfl

theorem task_deterministic_iff (κ : Kernel X Y) (f : X → Y) :
    OpenTheory.Assumptions.Task.Deterministic κ f ↔
      OpenTheory.Assumptions.World.Task.Deterministic κ f := Iff.rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem task_isHom_iff (F : Type*) [FunLike F X Y] (f : X → Y) :
    OpenTheory.Assumptions.Task.IsHom F f ↔
      OpenTheory.Assumptions.World.Task.IsHom F f := Iff.rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem task_respects_iff (s : Setoid X) (f : X → Y) :
    OpenTheory.Assumptions.Task.Respects s f ↔
      OpenTheory.Assumptions.World.Task.Respects s f := Iff.rfl

theorem task_viaNoise_iff (P : (X → unitInterval → Y) → Prop) (κ : Kernel X Y) :
    OpenTheory.Assumptions.Task.ViaNoise P κ ↔
      OpenTheory.Assumptions.World.Task.ViaNoise P κ := Iff.rfl

theorem task_symmetricLabelNoise_iff [Fintype Y] (κ : Kernel X Y) (f : X → Y) (η : ℝ≥0∞) :
    OpenTheory.Assumptions.Task.SymmetricLabelNoise κ f η ↔
      OpenTheory.Assumptions.World.Task.SymmetricLabelNoise κ f η := Iff.rfl

theorem guardedSymmetricLabelNoise_iff [Fintype Y] [Nonempty Y]
    (κ : Kernel X Y) (f : X → Y) (η : ℝ≥0∞) :
    OpenTheory.Generative.GuardedSymmetricLabelNoise κ f η ↔
      OpenTheory.Assumptions.World.Task.GuardedSymmetricLabelNoise κ f η :=
  ⟨fun h => ⟨h.symmetricLabelNoise, h.eta_le_one⟩,
   fun h => ⟨h.symmetricLabelNoise, h.eta_le_one⟩⟩

theorem sampling_iid_iff (ρ : Measure (X × Y)) (S : Measure (Fin n → X × Y)) :
    OpenTheory.Assumptions.Sampling.IID ρ S ↔
      OpenTheory.Assumptions.World.Sampling.IID ρ S := Iff.rfl

theorem sampling_fixedDesign_iff (κ : Kernel X Y) [IsFiniteKernel κ] (x : Fin n → X)
    (S : Measure (Fin n → X × Y)) :
    OpenTheory.Assumptions.Sampling.FixedDesign κ x S ↔
      OpenTheory.Assumptions.World.Sampling.FixedDesign κ x S := Iff.rfl

theorem sampling_withoutReplacement_iff [Finite X] (κ : Kernel X Y) [IsFiniteKernel κ]
    (S : Measure (Fin n → X × Y)) :
    OpenTheory.Assumptions.Sampling.WithoutReplacement κ S ↔
      OpenTheory.Assumptions.World.Sampling.WithoutReplacement κ S := Iff.rfl

theorem sampling_exchangeable_iff (S : Measure (Fin n → X × Y)) :
    OpenTheory.Assumptions.Sampling.Exchangeable S ↔
      OpenTheory.Assumptions.World.Sampling.Exchangeable S := Iff.rfl

theorem sampling_contaminated_iff (ρ Q : Measure (X × Y)) (ε : ℝ≥0∞)
    (S : Measure (Fin n → X × Y)) :
    OpenTheory.Assumptions.Sampling.Contaminated ρ Q ε S ↔
      OpenTheory.Assumptions.World.Sampling.Contaminated ρ Q ε S := Iff.rfl

theorem guardedWithoutReplacement_iff [Fintype X] [MeasurableSingletonClass X]
    (κ : Kernel X Y) [IsMarkovKernel κ] (S : Measure (Fin n → X × Y)) :
    OpenTheory.Generative.GuardedWithoutReplacement κ S ↔
      OpenTheory.Assumptions.World.Sampling.GuardedWithoutReplacement κ S :=
  ⟨fun h => ⟨h.withoutReplacement, h.pos_n, h.le_card⟩,
   fun h => ⟨h.withoutReplacement, h.pos_n, h.le_card⟩⟩

theorem guardedContaminated_iff (ρ Q : Measure (X × Y)) (ε : ℝ≥0∞)
    (S : Measure (Fin n → X × Y)) :
    OpenTheory.Generative.GuardedContaminated ρ Q ε S ↔
      OpenTheory.Assumptions.World.Sampling.GuardedContaminated ρ Q ε S :=
  ⟨fun h => ⟨h.contaminated, h.prob_clean, h.prob_noise, h.eps_le_one⟩,
   fun h => ⟨h.contaminated, h.prob_clean, h.prob_noise, h.eps_le_one⟩⟩

theorem guardedSelectionBiased_iff (ρ : Measure (X × Y)) (sel : X × Y → ℝ≥0∞)
    (S : Measure (Fin n → X × Y)) :
    OpenTheory.Generative.GuardedSelectionBiased ρ sel S ↔
      OpenTheory.Assumptions.World.Sampling.GuardedSelectionBiased ρ sel S :=
  ⟨fun h => ⟨h.selectionBiased, h.integral_ne_zero, h.integral_ne_top⟩,
   fun h => ⟨h.selectionBiased, h.integral_ne_zero, h.integral_ne_top⟩⟩

theorem stream_firstK_eq (k : ℕ) (S : OpenTheory.Assumptions.StreamSampling X Y) :
    OpenTheory.Assumptions.Stream.firstK k S = OpenTheory.Objects.Stream.firstK k S := rfl

theorem stream_iid_eq (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    OpenTheory.Assumptions.Stream.iid ρ = OpenTheory.Objects.Stream.iid ρ := rfl

theorem prefixFiltration_eq :
    OpenTheory.Assumptions.RandomSize.prefixFiltration (X := X) (Y := Y) =
      OpenTheory.Objects.prefixFiltration (X := X) (Y := Y) := rfl

theorem randomSize_ofRandomIndex_eq (τ : (ℕ → X × Y) → ℕ)
    (S : OpenTheory.Assumptions.StreamSampling X Y) :
    OpenTheory.Assumptions.RandomSize.ofRandomIndex τ S =
      OpenTheory.Objects.RandomSize.ofRandomIndex τ S := rfl

end WorldAxisBridges

/-! ## 5. Sibling Context Bridges (`Assumptions.Generative.Contexts` ↔ `Objects.*`) -/

/-! ### 5.1 `CoupledContext` ↔ `Objects.CoupledSetup` -/

section CoupledBridge

variable {X Y O Θ U Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace U] [MeasurableSpace Ω] {n : ℕ}

/-- Lift a legacy `CoupledContext` whose left dataset marginal agrees with `ctx.setting.sampling`
into `Objects.CoupledSetup`. -/
def CoupledContext.toCoupledSetup (ctx : OpenTheory.Generative.CoupledContext X Y O Θ U Ω n)
    (hleft : ctx.coupledDatasets.map Prod.fst = ctx.setting.sampling) :
    OpenTheory.Objects.CoupledSetup X Y O Θ U ℕ (Fin n → X × Y) Ω where
  base := toBatchSetup ctx.setting
  coupledData := ctx.coupledDatasets
  left_marginal := hleft
  neighbor := ctx.neighbor
  noiseLaw := ctx.noiseLaw
  train := ctx.train

/-- Extract a legacy `CoupledContext` from a batch `Objects.CoupledSetup` equipped with a discrete
step realization `A`. -/
def CoupledContext.fromCoupledSetup
    (c : OpenTheory.Objects.CoupledSetup X Y O Θ U ℕ (Fin n → X × Y) Ω)
    (A : OpenTheory.Objects.Optimizer.DiscreteAlgorithm (Fin n → X × Y) U Θ) :
    OpenTheory.Generative.CoupledContext X Y O Θ U Ω n where
  setting := fromBatchSetup c.base A
  coupledDatasets := c.coupledData
  neighbor := c.neighbor
  noiseLaw := c.noiseLaw
  train := c.train

theorem CoupledContext.toCoupledSetup_isSymmetric_iff
    (ctx : OpenTheory.Generative.CoupledContext X Y O Θ U Ω n)
    (hleft : ctx.coupledDatasets.map Prod.fst = ctx.setting.sampling) :
    (CoupledContext.toCoupledSetup ctx hleft).IsSymmetric ↔ ctx.IsSymmetric :=
  Iff.rfl

theorem CoupledContext.fromCoupledSetup_toCoupledSetup
    (ctx : OpenTheory.Generative.CoupledContext X Y O Θ U Ω n)
    (hleft : ctx.coupledDatasets.map Prod.fst = ctx.setting.sampling) :
    CoupledContext.fromCoupledSetup (CoupledContext.toCoupledSetup ctx hleft)
      (toDiscreteAlgorithm ctx.setting.algorithm) = ctx := by
  cases ctx with
  | mk setting coupledDatasets neighbor noiseLaw train =>
    unfold CoupledContext.fromCoupledSetup CoupledContext.toCoupledSetup
    dsimp only
    rw [fromBatchSetup_toBatchSetup]

end CoupledBridge

/-! ### 5.2 `StreamContext` → `Objects.StreamSetup` -/

section StreamBridge

variable {X Y O Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Θ]

/-- Lift a causal online learner from `StreamContext` into `Objects.Optimizer.Algorithm ℕ (ℕ → X × Y) Θ Θ`. -/
def StreamContext.toAlgorithm (ctx : OpenTheory.Generative.StreamContext X Y O Θ) :
    OpenTheory.Objects.Optimizer.Algorithm ℕ (ℕ → X × Y) Θ Θ where
  init := Measure.dirac (ctx.learner 0 Fin.elim0)
  stateLaw := fun ω t => Measure.dirac (ctx.learner t (fun i : Fin t => ω i.val))
  stateLaw_zero := fun ω => by
    congr 1
    congr 1
    funext i
    exact i.elim0
  params := id

/-- Embed a legacy `StreamContext` together with a reference `World X Y` into `Objects.StreamSetup`. -/
def StreamContext.toStreamSetup (ctx : OpenTheory.Generative.StreamContext X Y O Θ)
    (w : OpenTheory.Objects.World X Y) :
    OpenTheory.Objects.StreamSetup X Y O Θ Θ where
  world := w
  sampling := ctx.stream
  model := ctx.model
  algorithm := StreamContext.toAlgorithm ctx
  loss := fun o y => (ctx.loss o y : EReal)

theorem StreamContext.toStreamSetup_prefixSampling
    (ctx : OpenTheory.Generative.StreamContext X Y O Θ)
    (w : OpenTheory.Objects.World X Y) (k : ℕ) :
    OpenTheory.Objects.Stream.firstK k (StreamContext.toStreamSetup ctx w).sampling =
      ctx.prefixSampling k := rfl

theorem StreamContext.toStreamSetup_paramLaw
    (ctx : OpenTheory.Generative.StreamContext X Y O Θ)
    (w : OpenTheory.Objects.World X Y) (ω : ℕ → X × Y) (t : ℕ) :
    (StreamContext.toStreamSetup ctx w).algorithm.paramLaw ω t =
      Measure.dirac (ctx.learner t (fun i : Fin t => ω i.val)) := by
  unfold OpenTheory.Objects.Optimizer.Algorithm.paramLaw StreamContext.toStreamSetup
    StreamContext.toAlgorithm
  simp

end StreamBridge

/-! ### 5.3 `AdvOnlineContext` ↔ `Objects.AdvOnlineSetup` -/

section AdvOnlineBridge

variable {X Y O Θ : Type*}

/-- Convert a legacy `AdvOnlineContext` to `Objects.AdvOnlineSetup`. -/
def AdvOnlineContext.toAdvOnlineSetup (ctx : OpenTheory.Generative.AdvOnlineContext X Y O Θ) :
    OpenTheory.Objects.AdvOnlineSetup X Y O Θ where
  model := ctx.model
  loss := fun o y => (ctx.loss o y : EReal)
  admissibleSeqs := ctx.admissibleSeqs
  comparatorClass := ctx.comparatorClass

/-- Convert an `Objects.AdvOnlineSetup` back to `AdvOnlineContext` via `EReal.toReal`. -/
def AdvOnlineContext.ofAdvOnlineSetup (s : OpenTheory.Objects.AdvOnlineSetup X Y O Θ) :
    OpenTheory.Generative.AdvOnlineContext X Y O Θ where
  model := s.model
  loss := fun o y => (s.loss o y).toReal
  admissibleSeqs := s.admissibleSeqs
  comparatorClass := s.comparatorClass

@[simp]
theorem AdvOnlineContext.ofAdvOnlineSetup_toAdvOnlineSetup
    (ctx : OpenTheory.Generative.AdvOnlineContext X Y O Θ) :
    AdvOnlineContext.ofAdvOnlineSetup (AdvOnlineContext.toAdvOnlineSetup ctx) = ctx := by
  cases ctx
  unfold AdvOnlineContext.ofAdvOnlineSetup AdvOnlineContext.toAdvOnlineSetup
  simp only [EReal.toReal_coe]

theorem AdvOnlineContext.toAdvOnlineSetup_ofAdvOnlineSetup
    (s : OpenTheory.Objects.AdvOnlineSetup X Y O Θ)
    (hfin : ∀ o y, s.loss o y ≠ ⊤ ∧ s.loss o y ≠ ⊥) :
    AdvOnlineContext.toAdvOnlineSetup (AdvOnlineContext.ofAdvOnlineSetup s) = s := by
  cases s with
  | mk model loss adm comp =>
    unfold AdvOnlineContext.toAdvOnlineSetup AdvOnlineContext.ofAdvOnlineSetup
    dsimp only
    congr 1
    funext o y
    exact EReal.coe_toReal (hfin o y).1 (hfin o y).2

end AdvOnlineBridge

/-! ### 5.4 `RandomSizeContext` → `Objects.StoppedStream` & `Objects.RandomSizeSetup` -/

section RandomSizeBridge

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- Extract the underlying `Objects.StoppedStream` from a legacy `RandomSizeContext`. -/
def RandomSizeContext.toStoppedStream (ctx : OpenTheory.Generative.RandomSizeContext X Y O Θ) :
    OpenTheory.Objects.StoppedStream X Y where
  stream := ctx.stream
  stoppingTime := ctx.stoppingTime
  isStoppingTime := ctx.isStoppingTime
  ae_finite := ctx.ae_finite

/-- Lift a legacy `RandomSizeContext` equipped with a random-size algorithm `alg` into
`Objects.RandomSizeSetup`. -/
def RandomSizeContext.toRandomSizeSetup (ctx : OpenTheory.Generative.RandomSizeContext X Y O Θ)
    (alg : OpenTheory.Objects.Optimizer.Algorithm ℕ
      (Sigma fun n : ℕ => Fin n → X × Y) U Θ) :
    OpenTheory.Objects.RandomSizeSetup X Y O Θ U where
  world := { population := ctx.population, task := ctx.task }
  sampling := (RandomSizeContext.toStoppedStream ctx).sampling
  model := ctx.model
  algorithm := alg
  loss := fun o y => (ctx.loss o y : EReal)

@[simp]
theorem RandomSizeContext.toStoppedStream_finiteTime
    (ctx : OpenTheory.Generative.RandomSizeContext X Y O Θ) (ω : ℕ → X × Y) :
    (RandomSizeContext.toStoppedStream ctx).finiteTime ω = ctx.finiteTime ω := rfl

@[simp]
theorem RandomSizeContext.toStoppedStream_sampling
    (ctx : OpenTheory.Generative.RandomSizeContext X Y O Θ) :
    (RandomSizeContext.toStoppedStream ctx).sampling = ctx.sampling := rfl

@[simp]
theorem RandomSizeContext.toRandomSizeSetup_sampling
    (ctx : OpenTheory.Generative.RandomSizeContext X Y O Θ)
    (alg : OpenTheory.Objects.Optimizer.Algorithm ℕ
      (Sigma fun n : ℕ => Fin n → X × Y) U Θ) :
    (RandomSizeContext.toRandomSizeSetup ctx alg).sampling = ctx.sampling := rfl

end RandomSizeBridge

/-! ### 5.5 `AdaptiveFactoredContext` ↔ `Objects.InteractiveSetup` -/

section InteractiveBridge

variable {Mem Action Obs : Type*}
  [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]

/-- Extract the factored `Objects.InteractiveProtocol` from a legacy `AdaptiveFactoredContext`. -/
def AdaptiveFactoredContext.toInteractiveProtocol
    (ctx : OpenTheory.Generative.AdaptiveFactoredContext Mem Action Obs) :
    OpenTheory.Objects.InteractiveProtocol Mem Action Obs where
  initMem := ctx.initMem
  policy := ctx.policy
  env := ctx.env
  memUpdate := ctx.memUpdate

/-- Convert a legacy `AdaptiveFactoredContext` to `Objects.InteractiveSetup`. -/
def AdaptiveFactoredContext.toInteractiveSetup
    (ctx : OpenTheory.Generative.AdaptiveFactoredContext Mem Action Obs) :
    OpenTheory.Objects.InteractiveSetup Mem Action Obs where
  protocol := AdaptiveFactoredContext.toInteractiveProtocol ctx
  reward := ctx.reward
  benchmarkActions := ctx.benchmarkActions

/-- Convert an `Objects.InteractiveSetup` back to a legacy `AdaptiveFactoredContext`. -/
def AdaptiveFactoredContext.ofInteractiveSetup
    (s : OpenTheory.Objects.InteractiveSetup Mem Action Obs) :
    OpenTheory.Generative.AdaptiveFactoredContext Mem Action Obs where
  initMem := s.protocol.initMem
  policy := s.protocol.policy
  memUpdate := s.protocol.memUpdate
  env := s.protocol.env
  reward := s.reward
  benchmarkActions := s.benchmarkActions

@[simp]
theorem AdaptiveFactoredContext.ofInteractiveSetup_toInteractiveSetup
    (ctx : OpenTheory.Generative.AdaptiveFactoredContext Mem Action Obs) :
    AdaptiveFactoredContext.ofInteractiveSetup
      (AdaptiveFactoredContext.toInteractiveSetup ctx) = ctx := by
  cases ctx
  rfl

@[simp]
theorem AdaptiveFactoredContext.toInteractiveSetup_ofInteractiveSetup
    (s : OpenTheory.Objects.InteractiveSetup Mem Action Obs) :
    AdaptiveFactoredContext.toInteractiveSetup
      (AdaptiveFactoredContext.ofInteractiveSetup s) = s := by
  cases s with
  | mk proto rew bench =>
    cases proto
    rfl

theorem AdaptiveFactoredContext.toInteractiveSetup_expectedReward
    (ctx : OpenTheory.Generative.AdaptiveFactoredContext Mem Action Obs) (t : ℕ) (a : Action) :
    (AdaptiveFactoredContext.toInteractiveSetup ctx).expectedReward t a =
      ctx.expectedReward t a := rfl

theorem AdaptiveFactoredContext.toInteractiveSetup_bestBenchmarkReward
    (ctx : OpenTheory.Generative.AdaptiveFactoredContext Mem Action Obs) (t : ℕ) :
    (AdaptiveFactoredContext.toInteractiveSetup ctx).bestBenchmarkReward t =
      ctx.bestBenchmarkReward t := rfl

end InteractiveBridge

/-! ### 5.6 `SeqContext` & `ICLContext` → `Objects.World.{DecodeMode,SeqChain,MetaICL}` -/

section SeqICLBridge

/-- Convert legacy `Generative.DecodeMode` to `Objects.World.DecodeMode`. -/
def DecodeMode.toObjects : OpenTheory.Generative.DecodeMode → OpenTheory.Objects.World.DecodeMode
  | .teacherForcing => .teacherForcing
  | .closedLoop => .closedLoop

/-- Convert `Objects.World.DecodeMode` back to legacy `Generative.DecodeMode`. -/
def DecodeMode.ofObjects : OpenTheory.Objects.World.DecodeMode → OpenTheory.Generative.DecodeMode
  | .teacherForcing => .teacherForcing
  | .closedLoop => .closedLoop

@[simp]
theorem DecodeMode.ofObjects_toObjects (m : OpenTheory.Generative.DecodeMode) :
    DecodeMode.ofObjects (DecodeMode.toObjects m) = m := by
  cases m <;> rfl

@[simp]
theorem DecodeMode.toObjects_ofObjects (m : OpenTheory.Objects.World.DecodeMode) :
    DecodeMode.toObjects (DecodeMode.ofObjects m) = m := by
  cases m <;> rfl

variable {TaskParam V Θ : Type*} [MeasurableSpace TaskParam] [MeasurableSpace V]

/-- Extract the true finite-horizon `Objects.World.SeqChain` from a legacy `SeqContext`. -/
def SeqContext.toSeqChain (ctx : OpenTheory.Generative.SeqContext V Θ) :
    OpenTheory.Objects.World.SeqChain V ctx.contextLen ctx.horizon :=
  fun t => ctx.nextTokenKernel t.val

/-- Extract the model's finite-horizon `Objects.World.SeqChain` at parameter `θ`. -/
def SeqContext.modelSeqChain (ctx : OpenTheory.Generative.SeqContext V Θ) (θ : Θ) :
    OpenTheory.Objects.World.SeqChain V ctx.contextLen ctx.horizon :=
  fun t => ctx.modelKernel θ t.val

/-- Convert a legacy `ICLContext` into `Objects.World.MetaICL`. -/
def ICLContext.toMetaICL (ctx : OpenTheory.Generative.ICLContext TaskParam V Θ) :
    OpenTheory.Objects.World.MetaICL TaskParam V ctx.seq.contextLen ctx.seq.horizon where
  metaTaskLaw := ctx.metaTaskLaw
  taskPrompt := ctx.taskPromptKernel
  taskNextToken := fun τ t => ctx.taskNextToken τ t.val

@[simp]
theorem ICLContext.toMetaICL_metaPromptLaw (ctx : OpenTheory.Generative.ICLContext TaskParam V Θ) :
    (ICLContext.toMetaICL ctx).metaPromptLaw = ctx.taskPromptKernel ∘ₘ ctx.metaTaskLaw := rfl

end SeqICLBridge

/-! ### 5.7 Generative Contexts (`GenMeas`, `GenMetric`, `GenDiff`, `GenLatent`) -/

section GenerativeContextBridge

/-- Embed a legacy `GenMeasContext` into `Objects.World Unit X` via `World.ofLaw`. -/
def GenMeasContext.toWorld {X Θ : Type*} [MeasurableSpace X]
    (ctx : OpenTheory.Generative.GenMeasContext X Θ) :
    OpenTheory.Objects.World Unit X :=
  OpenTheory.Objects.World.ofLaw ctx.dataLaw

theorem GenMeasContext.toWorld_snd {X Θ : Type*} [MeasurableSpace X]
    (ctx : OpenTheory.Generative.GenMeasContext X Θ) [IsProbabilityMeasure ctx.dataLaw] :
    (GenMeasContext.toWorld ctx).dataLaw.snd = ctx.dataLaw :=
  OpenTheory.Objects.World.ofLaw_snd ctx.dataLaw

/-- Convert legacy `GenMetricContext` to `Objects.World.MetricGen`. -/
def GenMetricContext.toMetricGen {X Θ : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ctx : OpenTheory.Generative.GenMetricContext X Θ) :
    OpenTheory.Objects.World.MetricGen X Θ where
  dataLaw := ctx.toMeas.dataLaw
  genLaw := ctx.toMeas.genLaw

/-- Convert `Objects.World.MetricGen` back to legacy `GenMetricContext`. -/
def GenMetricContext.ofMetricGen {X Θ : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (w : OpenTheory.Objects.World.MetricGen X Θ) :
    OpenTheory.Generative.GenMetricContext X Θ where
  toMeas := { dataLaw := w.dataLaw, genLaw := w.genLaw }

@[simp]
theorem GenMetricContext.ofMetricGen_toMetricGen {X Θ : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ctx : OpenTheory.Generative.GenMetricContext X Θ) :
    GenMetricContext.ofMetricGen (GenMetricContext.toMetricGen ctx) = ctx := by
  cases ctx with
  | mk m =>
    cases m
    rfl

@[simp]
theorem GenMetricContext.toMetricGen_ofMetricGen {X Θ : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (w : OpenTheory.Objects.World.MetricGen X Θ) :
    GenMetricContext.toMetricGen (GenMetricContext.ofMetricGen w) = w := by
  cases w
  rfl

/-- Convert legacy `GenDiffContext` to `Objects.World.DiffGen`. -/
def GenDiffContext.toDiffGen {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ctx : OpenTheory.Generative.GenDiffContext E Θ) :
    OpenTheory.Objects.World.DiffGen E Θ where
  dataLaw := ctx.toMetric.toMeas.dataLaw
  genLaw := ctx.toMetric.toMeas.genLaw
  forwardSemigroup := ctx.forwardSemigroup
  scoreNet := ctx.scoreNet
  trueScore := ctx.trueScore
  timeWeight := ctx.timeWeight
  horizon := ctx.horizon

/-- Convert `Objects.World.DiffGen` back to legacy `GenDiffContext`. -/
def GenDiffContext.ofDiffGen {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (w : OpenTheory.Objects.World.DiffGen E Θ) :
    OpenTheory.Generative.GenDiffContext E Θ where
  toMetric := { toMeas := { dataLaw := w.dataLaw, genLaw := w.genLaw } }
  forwardSemigroup := w.forwardSemigroup
  scoreNet := w.scoreNet
  trueScore := w.trueScore
  timeWeight := w.timeWeight
  horizon := w.horizon

@[simp]
theorem GenDiffContext.ofDiffGen_toDiffGen {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ctx : OpenTheory.Generative.GenDiffContext E Θ) :
    GenDiffContext.ofDiffGen (GenDiffContext.toDiffGen ctx) = ctx := by
  cases ctx with
  | mk met fs sn ts tw hor =>
    cases met with
    | mk m =>
      cases m
      rfl

@[simp]
theorem GenDiffContext.toDiffGen_ofDiffGen {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (w : OpenTheory.Objects.World.DiffGen E Θ) :
    GenDiffContext.toDiffGen (GenDiffContext.ofDiffGen w) = w := by
  cases w with
  | mk met fs sn ts tw hor =>
    cases met
    rfl

/-- Extract the underlying `Objects.World.Latent` world from a legacy `GenLatentContext`. -/
def GenLatentContext.toLatent {X Z Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (ctx : OpenTheory.Generative.GenLatentContext X Z Θ Φ) :
    OpenTheory.Objects.World.Latent X Z where
  dataLaw := ctx.dataLaw
  latentPrior := ctx.latentPrior

@[simp]
theorem GenLatentContext.toLatent_dataLaw {X Z Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (ctx : OpenTheory.Generative.GenLatentContext X Z Θ Φ) :
    (GenLatentContext.toLatent ctx).dataLaw = ctx.dataLaw := rfl

@[simp]
theorem GenLatentContext.toLatent_latentPrior {X Z Θ Φ : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] (ctx : OpenTheory.Generative.GenLatentContext X Z Θ Φ) :
    (GenLatentContext.toLatent ctx).latentPrior = ctx.latentPrior := rfl

end GenerativeContextBridge

/-! ### 5.8 `MultiDistContext` → `Objects.FamilySetup` (`Filter.top` Group-DRO) -/

section MultiDistBridge

/-- Embed a legacy `MultiDistContext` with group-indexed training algorithms into a `Filter.top`-
indexed `Objects.FamilySetup G`. -/
def MultiDistContext.toFamilySetup {G : Type u} {X Y O Θ U : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (ctx : OpenTheory.Generative.MultiDistContext G X Y O Θ n)
    (alg : G → OpenTheory.Objects.Optimizer.Algorithm ℕ (Fin n → X × Y) U Θ) :
    OpenTheory.Objects.FamilySetup G :=
  OpenTheory.Objects.FamilySetup.ofFixedSpaces (⊤ : Filter G)
    (fun _ => Θ) (fun _ => U) (fun _ => ℕ) (fun _ => Fin n → X × Y)
    (fun g =>
      { world := { population := ctx.populations g, task := ctx.tasks g }
        sampling := ctx.samplings g
        model := ctx.model
        algorithm := alg g
        loss := fun o y => (ctx.loss o y : EReal) })

/-- Extract the `i`-th one-example data law from an `Objects.FamilySetup`. -/
def familyDataLawAt {ι : Type u} (F : OpenTheory.Objects.FamilySetup ι) (i : ι) :
    @Measure (F.inSpace i × F.labelSpace i)
      (@Prod.instMeasurableSpace _ _ (F.instMeasIn i) (F.instMeasLabel i)) :=
  letI := F.instMeasIn i
  letI := F.instMeasLabel i
  letI := F.instZeroTime i
  letI := F.instMeasState i
  letI := F.instMeasData i
  (F.setupAt i).world.dataLaw

theorem MultiDistContext.toFamilySetup_dataLaw {G : Type u} {X Y O Θ U : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (ctx : OpenTheory.Generative.MultiDistContext G X Y O Θ n)
    (alg : G → OpenTheory.Objects.Optimizer.Algorithm ℕ (Fin n → X × Y) U Θ) (g : G) :
    familyDataLawAt (MultiDistContext.toFamilySetup ctx alg) g = ctx.groupLaw g := rfl

theorem MultiDistContext.ofSetting_toFamilySetup {X Y O Θ U : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    MultiDistContext.toFamilySetup (OpenTheory.Generative.MultiDistContext.ofSetting s)
      (fun _ => toAlgorithm s.algorithm) =
      OpenTheory.Objects.FamilySetup.const (⊤ : Filter Unit) (toBatchSetup s) := rfl

end MultiDistBridge

/-! ### 5.9 `AdaptContext` → `Objects.AdaptSetup` -/

section AdaptBridge

variable {X Y O Θ ΔΘ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- Lift a legacy `AdaptContext` paired with a downstream `World X Y` into `Objects.AdaptSetup`. -/
def AdaptContext.toAdaptSetup (ctx : OpenTheory.Generative.AdaptContext X Y O Θ ΔΘ U n)
    (downstreamWorld : OpenTheory.Objects.World X Y) :
    OpenTheory.Objects.AdaptSetup X Y O Θ ΔΘ U ℕ (Fin n → X × Y) where
  pretrain := toBatchSetup ctx.pretrainSetting
  downstreamWorld := downstreamWorld
  combine := ctx.combine
  zeroDelta := ctx.zeroDelta
  combine_zero := ctx.combine_zero
  budget := ctx.adaptBudget
  pretrainParam := ctx.pretrainParam

/-- Canonical disintegration lift of `AdaptContext` into `Objects.AdaptSetup` when `Y` is nonempty
standard Borel and `ctx.adaptLaw` is finite: disintegrates `ctx.adaptLaw` losslessly via Mathlib's
`Measure.condKernel`. -/
def AdaptContext.toAdaptSetupOfDisintegration [StandardBorelSpace Y] [Nonempty Y]
    (ctx : OpenTheory.Generative.AdaptContext X Y O Θ ΔΘ U n) [IsFiniteMeasure ctx.adaptLaw] :
    OpenTheory.Objects.AdaptSetup X Y O Θ ΔΘ U ℕ (Fin n → X × Y) :=
  AdaptContext.toAdaptSetup ctx
    { population := ctx.adaptLaw.fst, task := ctx.adaptLaw.condKernel }

@[simp]
theorem AdaptContext.toAdaptSetup_adaptedModel
    (ctx : OpenTheory.Generative.AdaptContext X Y O Θ ΔΘ U n)
    (downstreamWorld : OpenTheory.Objects.World X Y) (δ : ΔΘ) :
    (AdaptContext.toAdaptSetup ctx downstreamWorld).adaptedModel δ = ctx.adaptedModel δ := rfl

theorem AdaptContext.toAdaptSetupOfDisintegration_dataLaw [StandardBorelSpace Y] [Nonempty Y]
    (ctx : OpenTheory.Generative.AdaptContext X Y O Θ ΔΘ U n) [IsFiniteMeasure ctx.adaptLaw] :
    (AdaptContext.toAdaptSetupOfDisintegration ctx).downstreamWorld.dataLaw = ctx.adaptLaw :=
  ctx.adaptLaw.disintegrate ctx.adaptLaw.condKernel

end AdaptBridge

/-! ### 5.10 `SaddleContext` → `Objects.Objective.ObjectiveExpr.saddle` -/

section SaddleBridge

variable {Θ₁ Θ₂ : Type}

/-- Embed a legacy `SaddleContext` into the compositional `Objects.Objective.ObjectiveExpr.saddle`
combinator. -/
def SaddleContext.toObjectiveExpr (ctx : OpenTheory.Generative.SaddleContext Θ₁ Θ₂) :
    OpenTheory.Objects.Objective.ObjectiveExpr Θ₁ :=
  OpenTheory.Objects.Objective.ObjectiveExpr.saddle ctx.domain₁ ctx.domain₂
    (fun θ₁ θ₂ => (ctx.payoff θ₁ θ₂ : EReal))

theorem SaddleContext.toObjectiveExpr_eval (ctx : OpenTheory.Generative.SaddleContext Θ₁ Θ₂)
    (θ₁ : Θ₁) :
    (SaddleContext.toObjectiveExpr ctx).eval θ₁ =
      ⨆ θ₂ ∈ ctx.domain₂, (ctx.payoff θ₁ θ₂ : EReal) := rfl

theorem SaddleContext.toObjectiveExpr_minimaxVal (ctx : OpenTheory.Generative.SaddleContext Θ₁ Θ₂) :
    (⨅ θ₁ ∈ ctx.domain₁, (SaddleContext.toObjectiveExpr ctx).eval θ₁) = ctx.minimaxVal := rfl

theorem SaddleContext.toObjectiveExpr_isMinimax (ctx : OpenTheory.Generative.SaddleContext Θ₁ Θ₂) :
    (SaddleContext.toObjectiveExpr ctx).isMinimax = true := by
  unfold SaddleContext.toObjectiveExpr OpenTheory.Objects.Objective.ObjectiveExpr.isMinimax
  rfl

end SaddleBridge

/-! ### 5.11 `PairedContext` → `Objects.PairedSetup` -/

section PairedBridge

variable {X Y O Θ₁ U₁ Θ₂ U₂ Θ U : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂]
  [MeasurableSpace U] {n₁ n₂ n : ℕ}

/-- Lift a legacy `PairedContext` losslessly into `Objects.PairedSetup`. -/
def PairedContext.toPairedSetup
    (ctx : OpenTheory.Generative.PairedContext X Y O Θ₁ U₁ Θ₂ U₂ n₁ n₂) :
    OpenTheory.Objects.PairedSetup X Y O Θ₁ U₁ ℕ (Fin n₁ → X × Y) Θ₂ U₂ ℕ (Fin n₂ → X × Y) where
  left := toBatchSetup ctx.left
  right := toBatchSetup ctx.right
  same_world := rfl

@[simp]
theorem PairedContext.toPairedSetup_left
    (ctx : OpenTheory.Generative.PairedContext X Y O Θ₁ U₁ Θ₂ U₂ n₁ n₂) :
    (PairedContext.toPairedSetup ctx).left = toBatchSetup ctx.left := rfl

@[simp]
theorem PairedContext.toPairedSetup_right
    (ctx : OpenTheory.Generative.PairedContext X Y O Θ₁ U₁ Θ₂ U₂ n₁ n₂) :
    (PairedContext.toPairedSetup ctx).right = toBatchSetup ctx.right := rfl

theorem PairedContext.toPairedSetup_ofSettingWithAlgorithm
    (s : OpenTheory.Assumptions.Setting X Y O Θ U n)
    (A₂ : OpenTheory.Assumptions.Algorithm (Fin n → X × Y) U Θ) :
    PairedContext.toPairedSetup
        (OpenTheory.Generative.PairedContext.ofSettingWithAlgorithm s A₂) =
      OpenTheory.Objects.PairedSetup.ofWithAlgorithm (toBatchSetup s) (toAlgorithm A₂) := by
  cases s
  rfl

end PairedBridge

/-! ### 5.12 `ScaleContext` → `Objects.FamilySetup` -/

section ScaleBridge

/-- Lift a legacy `Filter`-indexed `ScaleContext` (over `Type 0` carriers) losslessly into
`Objects.FamilySetup ι`. -/
def ScaleContext.toFamilySetup {ι : Type u} {X Y O : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ctx : OpenTheory.Generative.ScaleContext ι X Y O) :
    OpenTheory.Objects.FamilySetup ι where
  indexFilter := ctx.limitFilter
  inSpace := fun _ => X
  labelSpace := fun _ => Y
  outSpace := fun _ => O
  paramSpace := ctx.paramSpace
  stateSpace := ctx.stateSpace
  timeDomain := fun _ => ℕ
  dataSpace := fun i => Fin (ctx.sampleSize i) → X × Y
  instMeasIn := fun _ => inferInstance
  instMeasLabel := fun _ => inferInstance
  instZeroTime := fun _ => inferInstance
  instMeasState := ctx.instMeasState
  instMeasData := fun _ => inferInstance
  setupAt := fun i =>
    letI := ctx.instMeasState i
    toBatchSetup (ctx.setting i)

@[simp]
theorem ScaleContext.toFamilySetup_indexFilter {ι : Type u} {X Y O : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ctx : OpenTheory.Generative.ScaleContext ι X Y O) :
    (ScaleContext.toFamilySetup ctx).indexFilter = ctx.limitFilter := rfl

/-- Extract the `i`-th one-example data law from a legacy `ScaleContext`. -/
def ScaleContext.lawAt {ι : Type u} {X Y O : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ctx : OpenTheory.Generative.ScaleContext ι X Y O) (i : ι) : Measure (X × Y) :=
  letI := ctx.instMeasState i
  (ctx.setting i).law

theorem ScaleContext.toFamilySetup_dataLaw {ι : Type u} {X Y O : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ctx : OpenTheory.Generative.ScaleContext ι X Y O) (i : ι) :
    familyDataLawAt (ScaleContext.toFamilySetup ctx) i = ScaleContext.lawAt ctx i := rfl

theorem ScaleContext.toFamilySetup_const {ι : Type u} {X Y O Θ U : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (F : Filter ι) (s : OpenTheory.Assumptions.Setting X Y O Θ U n) :
    ScaleContext.toFamilySetup (OpenTheory.Generative.ScaleContext.const F s) =
      OpenTheory.Objects.FamilySetup.const F (toBatchSetup s) := rfl

end ScaleBridge

end OpenTheory.Assumptions.Compat
