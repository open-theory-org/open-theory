import Assumptions.Basic
import Foundations.Optimization.Optimizers
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Algorithm axis: initialization and training dynamics

Primitives on `A : Algorithm D U Θ`. Updates reuse TorchLean's optimizer equations
(`Optim.GD.step`; SGD, momentum, Adam and AdamW are in `Foundations.Optimization.Optimizers`).

| Primitive | Meaning |
| --- | --- |
| `InitLaw`, `GaussianInit`, `DeterministicInit` | the initialization law |
| `Deterministic` | every transition is a Dirac mass |
| `GradientDescent` | full-batch GD on a per-dataset gradient field |
| `SGD` | one uniformly random example per step (a genuinely stochastic transition) |

Gradient flow is continuous-time and lives in `Theory.Training.Optimization.GradientFlow`. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OpenTheory.Assumptions.Algorithm

variable {D U Θ : Type*} [MeasurableSpace U]

/-- The initialization law is `ν`. -/
def InitLaw (A : Algorithm D U Θ) (ν : Measure U) : Prop := A.init = ν

/-- The initial state is `u₀`. -/
def DeterministicInit (A : Algorithm D U Θ) (u₀ : U) : Prop := A.init = Measure.dirac u₀

/-- IID centred Gaussian initialization of `p` coordinates with variance `v`. -/
def GaussianInit {p : ℕ} (A : Algorithm D (Fin p → ℝ) Θ) (v : ℝ≥0) : Prop :=
  A.init = Measure.pi fun _ => gaussianReal 0 v

/-- Every step applies the deterministic update `upd`. -/
def Deterministic (A : Algorithm D U Θ) (upd : ℕ → D → U → U) : Prop :=
  ∀ t d u, A.step t d u = Measure.dirac (upd t d u)

/-- Full-batch gradient descent with step `η` on the gradient field `grad d` of the dataset
`d`, with TorchLean's update `Optim.GD.step`. The state is the parameter vector. -/
def GradientDescent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (A : Algorithm D E E) (η : ℝ) (grad : D → E → E) : Prop :=
  A.params = id ∧ Deterministic A fun _ d => Optim.GD.step η (grad d)

/-- Single-example SGD: each step draws one example index uniformly and takes a gradient step on
it. `grad z` is the gradient field of the loss on the example `z`. -/
def SGD {E Z : Type} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (A : Algorithm (Fin n → Z) E E) (η : ℝ) (grad : Z → E → E) : Prop :=
  A.params = id ∧ ∀ t d u,
    A.step t d u = (uniformOn (Set.univ : Set (Fin n))).map
      (fun i => Optim.GD.step η (grad (d i)) u)

/-- Gradient descent is deterministic. -/
theorem GradientDescent.deterministic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {A : Algorithm D E E} {η : ℝ} {grad : D → E → E}
    (h : GradientDescent A η grad) : Deterministic A fun _ d => Optim.GD.step η (grad d) :=
  h.2

end OpenTheory.Assumptions.Algorithm
