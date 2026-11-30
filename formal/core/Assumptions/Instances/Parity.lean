import Assumptions.Task
import Assumptions.Population
import Assumptions.Sampling

/-! # Instance: sparse parity and XOR

Inputs are `d` bits, uniform; the label is the parity of the bits in `J`; examples are IID.
`xor` is the case `d = 2`, `J = {0, 1}`. The target is a `|J|`-junta (`target_junta`), an additive morphism (`target_isAddHom`), and it
factors through the restriction to `J` (`target_factorsThrough`). -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace OpenTheory.Assumptions.Instances.Parity

variable (d : ℕ) (J : Finset (Fin d))

/-- The parity of the bits in `J`. -/
def target (x : Fin d → ZMod 2) : ZMod 2 := ∑ i ∈ J, x i

/-- The noiseless task kernel. -/
def task : Kernel (Fin d → ZMod 2) (ZMod 2) :=
  Kernel.deterministic (target d J) (measurable_of_countable _)

/-- Sparse parity on `d` bits with `n` IID examples, for any architecture, algorithm and
objective. -/
def region (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Region (Fin d → ZMod 2) (ZMod 2) O Θ U n :=
  {s | Population.Uniform s.population ∧ s.task = task d J ∧
    Sampling.IID (dataLaw s.population s.task) s.sampling}

/-- XOR of two bits. -/
def xor (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Region (Fin 2 → ZMod 2) (ZMod 2) O Θ U n :=
  region 2 Finset.univ O Θ U n

theorem task_deterministic : Task.Deterministic (task d J) (target d J) :=
  fun x => Kernel.deterministic_apply _ x

theorem target_junta : Task.Junta J (target d J) :=
  fun _ _ h => Finset.sum_congr rfl h

/-- The target is an additive morphism `(ZMod 2)^d →+ ZMod 2`: a linear functional over `𝔽₂`. -/
theorem target_isAddHom : Task.IsAddHom (target d J) :=
  ⟨{ toFun := target d J
     map_zero' := by simp [target]
     map_add' := fun x y => by simp [target, Finset.sum_add_distrib] }, rfl⟩

theorem target_factorsThrough : Task.FactorsThrough (target d J) (fun x (i : J) => x i) :=
  (target_junta d J).factorsThrough

end OpenTheory.Assumptions.Instances.Parity
