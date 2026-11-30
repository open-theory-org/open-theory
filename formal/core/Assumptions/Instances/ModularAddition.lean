import Assumptions.Task
import Assumptions.Population
import Assumptions.Sampling

/-! # Instance: modular addition

The family behind grokking. Inputs are pairs in `ZMod p`, the population is uniform, the label
is `a + b`, and the training set is `n` distinct pairs drawn without replacement. Architecture,
algorithm and objective are left free: the region fixes three axes and spans the other three.

Proved structure: the target is the group law (`target_groupLaw`), hence an additive morphism
(`target_isAddHom`), it is equivariant under
translating either summand (`target_equivariant`), and invariant under moving mass between them
(`target_invariant`); the population is a probability measure. -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace OpenTheory.Assumptions.Instances.ModularAddition

variable (p : ℕ) [NeZero p]

/-- The target `(a, b) ↦ a + b`. -/
def target (x : ZMod p × ZMod p) : ZMod p := x.1 + x.2

/-- The noiseless task kernel. -/
def task : Kernel (ZMod p × ZMod p) (ZMod p) :=
  Kernel.deterministic (target p) (measurable_of_countable _)

instance : IsMarkovKernel (task p) := by
  unfold task
  infer_instance

/-- Modular addition modulo `p` with `n` training pairs, for any architecture, algorithm and
objective. -/
def region (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Region (ZMod p × ZMod p) (ZMod p) O Θ U n :=
  {s | Population.Uniform s.population ∧ s.task = task p ∧
    Sampling.WithoutReplacement (task p) s.sampling}

theorem task_deterministic : Task.Deterministic (task p) (target p) :=
  fun x => Kernel.deterministic_apply _ x

omit [NeZero p] in
theorem target_groupLaw : Task.GroupLaw (target p) := rfl

omit [NeZero p] in
/-- Translating the first summand translates the label. -/
theorem target_equivariant :
    Task.Equivariant (fun (g : ZMod p) (x : ZMod p × ZMod p) => (x.1 + g, x.2))
      (fun g y => y + g) (target p) := by
  intro g x
  simp only [target]
  ring

omit [NeZero p] in
/-- Moving `g` from the second summand to the first leaves the label unchanged. -/
theorem target_invariant :
    Task.Invariant (fun (g : ZMod p) (x : ZMod p × ZMod p) => (x.1 + g, x.2 - g)) (target p) := by
  intro g x
  simp only [target]
  ring

omit [NeZero p] in
/-- The target is a morphism of abelian groups `(ZMod p)² →+ ZMod p`. -/
theorem target_isAddHom : Task.IsAddHom (target p) := (target_groupLaw p).isAddHom

theorem population_probability {P : Measure (ZMod p × ZMod p)} (h : Population.Uniform P) :
    Population.Probability P :=
  h.probability

end OpenTheory.Assumptions.Instances.ModularAddition
