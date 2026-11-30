import Theory.Pillars
import Assumptions.Sampling
import Assumptions.Population
import Mathlib.Probability.Kernel.CompProdEqIff

/-! # T1 identifiability: what IID data determine

Pillar T1 asks whether the law of the dataset determines what must be learned
(`Pillars.Identifiable R target`: two settings of `R` with the same dataset law have the same
`target`). On the IID region, with at least one example, it does:

| Theorem | Region | Identified |
| --- | --- | --- |
| `identifiable_law` | IID, probability population, Markov task | the law of one example |
| `identifiable_population` | same | the population |
| `task_ae_eq_of_sampling_eq` | same | the task, almost everywhere on the population |
| `identifiable_task_of_uniform` | IID, uniform population on a finite input space | the task |

The proofs reuse Mathlib: a coordinate of a product measure is its factor
(`measurePreserving_eval`), the input marginal of `P ⊗ₘ κ` is `P` (`Measure.fst_compProd`), and
`P ⊗ₘ κ` determines `κ` `P`-almost everywhere (`Kernel.ae_eq_of_compProd_eq`, for countable
inputs or countably generated labels). Off the support of the population the task is not
identified, and no algorithm can learn it there: that is the T5 bound
`Regions.minimaxExcess_ge_extrapolation`. -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace OpenTheory.Regions

open Assumptions Pillars

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- With at least one example, an IID dataset law determines the law of one example: it is the
law of the first coordinate. -/
theorem law_eq_of_sampling_eq (hn : 0 < n) {s s' : Setting X Y O Θ U n}
    [IsProbabilityMeasure s.law] [IsProbabilityMeasure s'.law]
    (hs : Sampling.IID s.law s.sampling) (hs' : Sampling.IID s'.law s'.sampling)
    (h : s.sampling = s'.sampling) : s.law = s'.law := by
  unfold Sampling.IID StatLean.StatisticalLearning.sampleLaw at hs hs'
  rw [← (measurePreserving_eval (fun _ : Fin n => s.law) ⟨0, hn⟩).map_eq,
    ← (measurePreserving_eval (fun _ : Fin n => s'.law) ⟨0, hn⟩).map_eq, ← hs, ← hs', h]

/-- The law of one example is a probability measure when the population is one and the task is
a Markov kernel. -/
theorem isProbabilityMeasure_law (s : Setting X Y O Θ U n)
    (hP : Population.Probability s.population) (hκ : IsMarkovKernel s.task) :
    IsProbabilityMeasure s.law := by
  have : IsProbabilityMeasure s.population := hP
  unfold Setting.law dataLaw
  infer_instance

/-- **T1: IID data identify the law of one example.** -/
theorem identifiable_law (hn : 0 < n) :
    Identifiable {s : Setting X Y O Θ U n | Sampling.IID s.law s.sampling ∧
      Population.Probability s.population ∧ IsMarkovKernel s.task} (fun s => s.law) := by
  rintro s ⟨hs, hP, hκ⟩ s' ⟨hs', hP', hκ'⟩ h
  have := isProbabilityMeasure_law s hP hκ
  have := isProbabilityMeasure_law s' hP' hκ'
  exact law_eq_of_sampling_eq hn hs hs' h

/-- **T1: IID data identify the population** (the input marginal of the law of one example). -/
theorem identifiable_population (hn : 0 < n) :
    Identifiable {s : Setting X Y O Θ U n | Sampling.IID s.law s.sampling ∧
      Population.Probability s.population ∧ IsMarkovKernel s.task} (fun s => s.population) := by
  intro s hs s' hs' h
  have hlaw := identifiable_law hn s hs s' hs' h
  have : IsProbabilityMeasure s.population := hs.2.1
  have : IsProbabilityMeasure s'.population := hs'.2.1
  have := hs.2.2
  have := hs'.2.2
  simp only [Setting.law, dataLaw] at hlaw
  show s.population = s'.population
  rw [← Measure.fst_compProd s.population s.task, hlaw, Measure.fst_compProd]

/-- **T1: IID data identify the task on the support of the population**: two IID settings with
the same dataset law have tasks that agree almost everywhere on their (common) population. -/
theorem task_ae_eq_of_sampling_eq [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (hn : 0 < n) {s s' : Setting X Y O Θ U n}
    (hs : s ∈ {s : Setting X Y O Θ U n | Sampling.IID s.law s.sampling ∧
      Population.Probability s.population ∧ IsMarkovKernel s.task})
    (hs' : s' ∈ {s : Setting X Y O Θ U n | Sampling.IID s.law s.sampling ∧
      Population.Probability s.population ∧ IsMarkovKernel s.task})
    (h : s.sampling = s'.sampling) : s.task =ᵐ[s.population] s'.task := by
  have hlaw := identifiable_law hn s hs s' hs' h
  have hpop : s.population = s'.population := identifiable_population hn s hs s' hs' h
  have : IsProbabilityMeasure s.population := hs.2.1
  have := hs.2.2
  have := hs'.2.2
  simp only [Setting.law, dataLaw] at hlaw
  rw [← hpop] at hlaw
  exact Kernel.ae_eq_of_compProd_eq hlaw

/-- **T1 on the uniform region: IID data identify the task.** With a uniform population on a
finite input space every input has positive mass, so the almost-everywhere identification of
`task_ae_eq_of_sampling_eq` is exact. This covers the elementary instances (sparse parity,
modular addition), whose populations are uniform. -/
theorem identifiable_task_of_uniform [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
    (hn : 0 < n) :
    Identifiable {s : Setting X Y O Θ U n | Sampling.IID s.law s.sampling ∧
      Population.Uniform s.population ∧ IsMarkovKernel s.task} (fun s => s.task) := by
  rintro s ⟨hs, hU, hκ⟩ s' ⟨hs', hU', hκ'⟩ h
  have hmem : ∀ {t : Setting X Y O Θ U n}, Sampling.IID t.law t.sampling →
      Population.Uniform t.population → IsMarkovKernel t.task →
      t ∈ {s : Setting X Y O Θ U n | Sampling.IID s.law s.sampling ∧
        Population.Probability s.population ∧ IsMarkovKernel s.task} :=
    fun ht hUt hκt => ⟨ht, hUt.probability, hκt⟩
  have hae := task_ae_eq_of_sampling_eq hn (hmem hs hU hκ) (hmem hs' hU' hκ') h
  rw [Filter.EventuallyEq, ae_iff_of_countable] at hae
  ext1 x
  refine hae x ?_
  rw [hU, Ne, uniformOn_eq_zero_iff Set.finite_univ]
  simp

end OpenTheory.Regions
