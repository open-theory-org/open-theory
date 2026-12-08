import Objects.Setup
import Objects.Derived
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Sampling
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Identifiability: What IID Data Determine (`Theorems/Identifiability/Core.lean`)

Layer 5 (`Theorems.Identifiability`) formalizes identifiability theorems on the unified
`Objects.BatchSetup` and `Assumptions.Lattice.BatchRegion` spine, targeting
`Problems.Identifiable` and `Problems.TheoremFamily`:

* `law_eq_of_sampling_eq`: for `n > 0`, an IID dataset law uniquely determines the one-example
  data law `dataLaw s = s.world.population ⊗ₘ s.world.task`;
* `identifiable_law`: IID data identify `dataLaw` on `iidProbMarkovRegion`;
* `identifiable_population`: IID data identify `s.world.population` on `iidProbMarkovRegion`;
* `task_ae_eq_of_sampling_eq`: IID data identify `s.world.task` almost everywhere on the
  population (`CountableOrCountablyGenerated`);
* `identifiable_task_of_fullSupport`: on any finite input space with full-support probability
  population (`∀ x, P {x} ≠ 0`), IID data identify `s.world.task` everywhere;
* `identifiable_task_of_uniform`: uniform finite population corollary;
* `TheoremFamily` exports (`identifiable_law_family`, `identifiable_population_family`,
  `identifiable_task_fullSupport_family`, `identifiable_task_uniform_family`) together with
  the kernel-checked dominance edge `identifiable_task_fullSupport_dominates_uniform`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World
open OpenTheory.Problems
open scoped ENNReal

namespace OpenTheory.Theorems.Identifiability

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-! ## Canonical IID Identifiability Regions -/

/-- Region of batch setups with IID sampling, a probability population, and a Markov task kernel. -/
def iidProbMarkovRegion (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (n : ℕ) : BatchRegion X Y O Θ U n :=
  {s | Sampling.IID (dataLaw s) s.sampling ∧
    Population.Probability s.world.population ∧ IsMarkovKernel s.world.task}

/-- Region of batch setups on a finite input space with IID sampling, a full-support probability
population (`∀ x, P {x} ≠ 0`), and a Markov task kernel. -/
def iidFullSupportMarkovRegion (X Y O Θ U : Type*) [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (n : ℕ) : BatchRegion X Y O Θ U n :=
  {s | Sampling.IID (dataLaw s) s.sampling ∧
    Population.Probability s.world.population ∧
    (∀ x : X, s.world.population {x} ≠ 0) ∧
    IsMarkovKernel s.world.task}

/-- Region of batch setups on a finite input space with IID sampling, a uniform population, and
a Markov task kernel. -/
def iidUniformMarkovRegion (X Y O Θ U : Type*) [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (n : ℕ) : BatchRegion X Y O Θ U n :=
  {s | Sampling.IID (dataLaw s) s.sampling ∧
    Population.Uniform s.world.population ∧ IsMarkovKernel s.world.task}

theorem iidFullSupportMarkovRegion_subset_iidProbMarkovRegion [Fintype X] :
    iidFullSupportMarkovRegion X Y O Θ U n ⊆ iidProbMarkovRegion X Y O Θ U n :=
  fun _ ⟨hs, hP, _, hκ⟩ => ⟨hs, hP, hκ⟩

theorem iidUniformMarkovRegion_subset_iidFullSupportMarkovRegion
    [Fintype X] [Nonempty X] [MeasurableSingletonClass X] :
    iidUniformMarkovRegion X Y O Θ U n ⊆ iidFullSupportMarkovRegion X Y O Θ U n := by
  rintro s ⟨hs, hU, hκ⟩
  refine ⟨hs, hU.probability, fun x => ?_, hκ⟩
  rw [hU, Ne, uniformOn_eq_zero_iff Set.finite_univ]
  simp

theorem iidUniformMarkovRegion_subset_iidProbMarkovRegion
    [Fintype X] [Nonempty X] [MeasurableSingletonClass X] :
    iidUniformMarkovRegion X Y O Θ U n ⊆ iidProbMarkovRegion X Y O Θ U n :=
  iidUniformMarkovRegion_subset_iidFullSupportMarkovRegion.trans
    iidFullSupportMarkovRegion_subset_iidProbMarkovRegion

/-! ## Core Identifiability Theorems -/

/-- With at least one example, an IID dataset law determines the one-example data law: it is the
pushforward along the first coordinate. -/
theorem law_eq_of_sampling_eq (hn : 0 < n) {s s' : BatchSetup X Y O Θ U n}
    [IsProbabilityMeasure (dataLaw s)] [IsProbabilityMeasure (dataLaw s')]
    (hs : Sampling.IID (dataLaw s) s.sampling) (hs' : Sampling.IID (dataLaw s') s'.sampling)
    (h : s.sampling = s'.sampling) : dataLaw s = dataLaw s' := by
  unfold Sampling.IID StatLean.StatisticalLearning.sampleLaw at hs hs'
  rw [← (measurePreserving_eval (fun _ : Fin n => dataLaw s) ⟨0, hn⟩).map_eq,
    ← (measurePreserving_eval (fun _ : Fin n => dataLaw s') ⟨0, hn⟩).map_eq, ← hs, ← hs', h]

/-- The one-example data law `dataLaw s` is a probability measure whenever the population is a
probability measure and the task is a Markov kernel. -/
theorem isProbabilityMeasure_dataLaw (s : BatchSetup X Y O Θ U n)
    (hP : Population.Probability s.world.population) (hκ : IsMarkovKernel s.world.task) :
    IsProbabilityMeasure (dataLaw s) := by
  have : IsProbabilityMeasure s.world.population := hP
  unfold dataLaw World.dataLaw
  infer_instance

/-- **Identifiability of the joint example law:** IID data with `n > 0` identify `dataLaw`. -/
theorem identifiable_law (hn : 0 < n) :
    Identifiable (iidProbMarkovRegion X Y O Θ U n) (fun s => dataLaw s) := by
  rintro s ⟨hs, hP, hκ⟩ s' ⟨hs', hP', hκ'⟩ h
  have := isProbabilityMeasure_dataLaw s hP hκ
  have := isProbabilityMeasure_dataLaw s' hP' hκ'
  exact law_eq_of_sampling_eq hn hs hs' h

/-- **Identifiability of the input population:** IID data with `n > 0` identify `s.world.population`
as the first marginal of `dataLaw s`. -/
theorem identifiable_population (hn : 0 < n) :
    Identifiable (iidProbMarkovRegion X Y O Θ U n) (fun s => s.world.population) := by
  intro s hs s' hs' h
  have hlaw := identifiable_law hn s hs s' hs' h
  have : IsProbabilityMeasure s.world.population := hs.2.1
  have : IsProbabilityMeasure s'.world.population := hs'.2.1
  have := hs.2.2
  have := hs'.2.2
  simp only [dataLaw, World.dataLaw] at hlaw
  show s.world.population = s'.world.population
  rw [← Measure.fst_compProd s.world.population s.world.task, hlaw, Measure.fst_compProd]

/-- **Almost-everywhere task identifiability:** on `iidProbMarkovRegion`, two IID batch setups with
the same dataset law have tasks agreeing almost everywhere on their common population. -/
theorem task_ae_eq_of_sampling_eq [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (hn : 0 < n) {s s' : BatchSetup X Y O Θ U n}
    (hs : s ∈ iidProbMarkovRegion X Y O Θ U n)
    (hs' : s' ∈ iidProbMarkovRegion X Y O Θ U n)
    (h : s.sampling = s'.sampling) : s.world.task =ᵐ[s.world.population] s'.world.task := by
  have hlaw := identifiable_law hn s hs s' hs' h
  have hpop : s.world.population = s'.world.population := identifiable_population hn s hs s' hs' h
  have : IsProbabilityMeasure s.world.population := hs.2.1
  have := hs.2.2
  have := hs'.2.2
  simp only [dataLaw, World.dataLaw] at hlaw
  rw [← hpop] at hlaw
  exact Kernel.ae_eq_of_compProd_eq hlaw

/-- **Full-support finite-input task identifiability:** whenever every point of finite `X` has
strictly positive population mass, IID data with `n > 0` identify `s.world.task` everywhere. -/
theorem identifiable_task_of_fullSupport [Fintype X] [MeasurableSingletonClass X] (hn : 0 < n) :
    Identifiable (iidFullSupportMarkovRegion X Y O Θ U n) (fun s => s.world.task) := by
  intro s hs s' hs' h
  have hae := task_ae_eq_of_sampling_eq hn
    (iidFullSupportMarkovRegion_subset_iidProbMarkovRegion hs)
    (iidFullSupportMarkovRegion_subset_iidProbMarkovRegion hs') h
  rw [Filter.EventuallyEq, ae_iff_of_countable] at hae
  ext1 x
  exact hae x (hs.2.2.1 x)

/-- **Uniform finite-input task identifiability:** specialization of
`identifiable_task_of_fullSupport` to uniform populations on finite nonempty input spaces. -/
theorem identifiable_task_of_uniform [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
    (hn : 0 < n) :
    Identifiable (iidUniformMarkovRegion X Y O Θ U n) (fun s => s.world.task) :=
  (identifiable_task_of_fullSupport hn).mono
    iidUniformMarkovRegion_subset_iidFullSupportMarkovRegion

/-! ## `TheoremFamily` Exports & Kernel-Checked Dominance Edges -/

/-- Canonical guarantee signature for exact cross-setting identifiability claims. -/
def identifiabilitySignature : GuaranteeSignature where
  observable := .identifiability
  operator := .testabilityNoGo
  quantifier := .deterministic
  modality := .exact

/-- Lift a binary `Identifiable R target` property into a `ClaimSpec` over `BatchSetup` whose
`Holds` condition is definitionally equivalent to `Identifiable R target`. -/
def identifiableSpec {α : Type*} (R : BatchRegion X Y O Θ U n)
    (target : BatchSetup X Y O Θ U n → α) : ClaimSpec (BatchSetup X Y O Θ U n) where
  region := R
  conclusion := fun s => ∀ s' ∈ R, s.sampling = s'.sampling → target s = target s'
  family := .identifiability
  signature := identifiabilitySignature

theorem holds_identifiableSpec_iff {α : Type*} {R : BatchRegion X Y O Θ U n}
    {target : BatchSetup X Y O Θ U n → α} :
    Holds (identifiableSpec R target).region (identifiableSpec R target).conclusion ↔
      Identifiable R target :=
  Iff.rfl

/-- `TheoremFamily`: IID data (`n > 0`) identify the one-example data law `dataLaw`. -/
def identifiable_law_family (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (hn : 0 < n) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  toClaimSpec := identifiableSpec (iidProbMarkovRegion X Y O Θ U n) (fun s => dataLaw s)
  proved := identifiable_law hn

/-- `TheoremFamily`: IID data (`n > 0`) identify the input population `s.world.population`. -/
def identifiable_population_family (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (hn : 0 < n) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  toClaimSpec := identifiableSpec (iidProbMarkovRegion X Y O Θ U n) (fun s => s.world.population)
  proved := identifiable_population hn

/-- `TheoremFamily`: IID data (`n > 0`) identify `s.world.task` on full-support finite spaces. -/
def identifiable_task_fullSupport_family (X Y O Θ U : Type*) [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} (hn : 0 < n) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  toClaimSpec := identifiableSpec (iidFullSupportMarkovRegion X Y O Θ U n) (fun s => s.world.task)
  proved := identifiable_task_of_fullSupport hn

/-- `TheoremFamily`: IID data (`n > 0`) identify `s.world.task` on uniform finite spaces. -/
def identifiable_task_uniform_family (X Y O Θ U : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} (hn : 0 < n) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  toClaimSpec := identifiableSpec (iidUniformMarkovRegion X Y O Θ U n) (fun s => s.world.task)
  proved := identifiable_task_of_uniform hn

/-- **Kernel-checked dominance edge:** full-support finite task identifiability dominates
uniform finite task identifiability (`identifiable_task_fullSupport ⪰ identifiable_task_uniform`). -/
theorem identifiable_task_fullSupport_dominates_uniform [Fintype X] [Nonempty X]
    [MeasurableSingletonClass X] {n : ℕ} (hn : 0 < n) :
    Dominates
      (identifiable_task_fullSupport_family X Y O Θ U hn).toClaimSpec
      (identifiable_task_uniform_family X Y O Θ U hn).toClaimSpec := by
  refine ⟨iidUniformMarkovRegion_subset_iidFullSupportMarkovRegion, ?_⟩
  intro s _ hfull s' hs' heq
  exact hfull s' (iidUniformMarkovRegion_subset_iidFullSupportMarkovRegion hs') heq

end OpenTheory.Theorems.Identifiability
