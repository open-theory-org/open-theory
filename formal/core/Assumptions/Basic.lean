import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.GiryMonad
import StatLean.StatisticalLearning.Core.Defs

/-! # The assumption space

A point of the assumption space is one fully specified learning problem, a `Setting`. Its six
fields are the six axes:

| Axis | Field | Mathematical object |
| --- | --- | --- |
| Population | `population` | the law `P_X` of one input |
| Task | `task` | the Markov kernel `P_{Y∣X}` from inputs to labels |
| Sampling | `sampling` | the law of the whole dataset `S` of size `n` |
| Architecture | `model` | the parameterization `θ ↦ f_θ` |
| Algorithm | `algorithm` | initialization law and transition kernels of the training state |
| Objective | `loss` | the loss of an output against a label |

Population and task describe the world: the law of one example is `population ⊗ₘ task`, and
`exists_population_task` shows that every law on `X × Y` is of this form, so the two axes lose
nothing. Sampling describes how the data reaches the learner and is a separate axis: IID draws
are one primitive among several (`Assumptions.Sampling`).

The same schema covers supervised learning (`Y` a label), regression, generative modelling
(`X = Unit`, so the task is the data law itself) and conditional generation (`X` a prompt).
Settings where the data depends on the learner, as in reinforcement learning, are not covered.

A **region** is a set of settings, defined by primitives of the six axes. A theorem on a
region is `Holds R G`; generalizing it means proving it on a larger region (`Holds.mono`).

Measure-theoretic objects reuse Mathlib (`Kernel`, `⊗ₘ`, `Measure.bind`, `condKernel`); risks
reuse StatLean (`risk`, `empRisk`, `bestRisk`). Measurability is not built into the fields: a
non-measurable field gives Mathlib's junk values, and theorems state measurability when they use
it. -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace OpenTheory.Assumptions

/-- The algorithm axis. A training process on a state space `U` (parameters together with any
optimizer state such as momenta), with an initialization law, a transition law for each step
`t` and dataset `d`, and the parameters read from the state. Deterministic optimizers have Dirac
transitions; stochastic ones (SGD, dropout, noisy dynamics) do not. -/
structure Algorithm (D U Θ : Type*) [MeasurableSpace U] where
  init : Measure U
  step : ℕ → D → U → Measure U
  params : U → Θ

namespace Algorithm

variable {D U Θ : Type*} [MeasurableSpace U]

/-- The law of the training state after `t` steps on the dataset `d`. -/
def stateLaw (A : Algorithm D U Θ) (d : D) : ℕ → Measure U
  | 0 => A.init
  | t + 1 => (A.stateLaw d t).bind (A.step t d)

/-- The law of the parameters after `t` steps on the dataset `d`. -/
def paramLaw [MeasurableSpace Θ] (A : Algorithm D U Θ) (d : D) (t : ℕ) : Measure Θ :=
  (A.stateLaw d t).map A.params

end Algorithm

/-- A point of the assumption space: one fully specified learning problem with `n` examples,
inputs `X`, labels `Y`, model outputs `O`, parameters `Θ` and training states `U`. -/
structure Setting (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (n : ℕ) where
  population : Measure X
  task : Kernel X Y
  sampling : Measure (Fin n → X × Y)
  model : Θ → X → O
  algorithm : Algorithm (Fin n → X × Y) U Θ
  loss : O → Y → ℝ

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- The law of one example: the population, then a label from the task. -/
def dataLaw (P : Measure X) (κ : Kernel X Y) : Measure (X × Y) := P ⊗ₘ κ

/-- Population and task lose nothing: every finite law on `X × Y`, with `Y` standard Borel, is
its input marginal followed by a Markov kernel (Mathlib's disintegration). -/
theorem exists_population_task [StandardBorelSpace Y] [Nonempty Y] (ρ : Measure (X × Y))
    [IsFiniteMeasure ρ] :
    ∃ (P : Measure X) (κ : Kernel X Y), IsMarkovKernel κ ∧ dataLaw P κ = ρ :=
  ⟨ρ.fst, ρ.condKernel, inferInstance, ρ.disintegrate ρ.condKernel⟩

/-- A region of the assumption space: a set of settings. -/
abbrev Region (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (n : ℕ) :=
  Set (Setting X Y O Θ U n)

/-- A guarantee `G` holds on the region `R`. -/
def Holds (R : Region X Y O Θ U n) (G : Setting X Y O Θ U n → Prop) : Prop :=
  ∀ s ∈ R, G s

/-- A guarantee on a region holds on every subregion: an instance inherits every theorem of
the families that contain it. -/
theorem Holds.mono {R R' : Region X Y O Θ U n} {G : Setting X Y O Θ U n → Prop}
    (h : Holds R' G) (hsub : R ⊆ R') : Holds R G :=
  fun s hs => h s (hsub hs)

/-- Two guarantees on two regions give their conjunction on the intersection. -/
theorem Holds.inter {R R' : Region X Y O Θ U n} {G G' : Setting X Y O Θ U n → Prop}
    (h : Holds R G) (h' : Holds R' G') : Holds (R ∩ R') (fun s => G s ∧ G' s) :=
  fun s hs => ⟨h s hs.1, h' s hs.2⟩

namespace Setting

variable (s : Setting X Y O Θ U n)

/-- The law of one example. -/
def law : Measure (X × Y) := dataLaw s.population s.task

/-- The loss of the parameters `θ` on one example. -/
def pointLoss (θ : Θ) (z : X × Y) : ℝ := s.loss (s.model θ z.1) z.2

/-- Population risk of the parameters `θ` (StatLean `risk`). -/
def risk (θ : Θ) : ℝ := StatLean.StatisticalLearning.risk s.law s.pointLoss θ

/-- Empirical risk of `θ` on the dataset `d` (StatLean `empRisk`). -/
def empRisk (d : Fin n → X × Y) (θ : Θ) : ℝ :=
  StatLean.StatisticalLearning.empRisk s.pointLoss d θ

/-- Best risk reachable by the architecture (StatLean `bestRisk` over all parameters). -/
def classRisk : ℝ := StatLean.StatisticalLearning.bestRisk s.law Set.univ s.pointLoss

/-- Bayes risk: the best risk of any measurable predictor `X → O`. -/
def bayesRisk [MeasurableSpace O] : ℝ :=
  StatLean.StatisticalLearning.bestRisk s.law {f : X → O | Measurable f}
    (fun f z => s.loss (f z.1) z.2)

/-- The same setting trained by another algorithm (used to compare algorithms on one region). -/
def withAlgorithm (A : Algorithm (Fin n → X × Y) U Θ) : Setting X Y O Θ U n :=
  { s with algorithm := A }

end Setting

end OpenTheory.Assumptions
