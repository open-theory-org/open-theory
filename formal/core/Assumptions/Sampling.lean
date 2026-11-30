import Assumptions.Basic
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Sampling axis: how the dataset reaches the learner

Primitives on the dataset law `S : Measure (Fin n → X × Y)`, relative to the law of one
example `ρ = population ⊗ₘ task` or to the task kernel `κ`:

| Primitive | The dataset is |
| --- | --- |
| `IID` | `n` independent draws from `ρ` (StatLean `sampleLaw`, i.e. `Measure.pi`) |
| `Independent` | independent draws, example `i` from its own law `ρ i` (stratified, heterogeneous) |
| `MixtureOfIID` | IID given a random law drawn from `M` (de Finetti form of exchangeability) |
| `FixedDesign` | fixed inputs `x`, independent labels from `κ` |
| `WithoutReplacement` | `n` distinct inputs drawn uniformly from a finite space, then labelled |
| `Exchangeable` | any law invariant under reordering the examples |
| `Contaminated` | IID from the Huber mixture `(1 - ε) ρ + ε Q` |
| `Shifted` | IID from a law `Q` other than the one the risk is measured on |

`WithoutReplacement` is the standard protocol for finite tasks such as modular addition, where a
fraction of all input pairs is the training set; it is not IID. Design-based sampling of a
committed pool from a public seed is `Foundations.Probability.DesignSampling`. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OpenTheory.Assumptions.Sampling

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- Label fixed inputs independently from the task kernel. -/
def labelled (κ : Kernel X Y) [IsFiniteKernel κ] (x : Fin n → X) : Measure (Fin n → X × Y) :=
  Measure.pi fun i => (κ (x i)).map (Prod.mk (x i))

/-- `n` IID examples from `ρ`. -/
def IID (ρ : Measure (X × Y)) (S : Measure (Fin n → X × Y)) : Prop :=
  S = StatLean.StatisticalLearning.sampleLaw ρ n

/-- Independent examples with possibly different laws. -/
def Independent (ρ : Fin n → Measure (X × Y)) [∀ i, SigmaFinite (ρ i)]
    (S : Measure (Fin n → X × Y)) : Prop :=
  S = Measure.pi ρ

/-- IID given a law drawn at random from `M`. -/
def MixtureOfIID (M : Measure (Measure (X × Y))) (S : Measure (Fin n → X × Y)) : Prop :=
  S = M.bind fun ρ => StatLean.StatisticalLearning.sampleLaw ρ n

/-- IID sampling is independent sampling with one common law. -/
theorem iid_iff_independent {ρ : Measure (X × Y)} [SigmaFinite ρ]
    {S : Measure (Fin n → X × Y)} : IID ρ S ↔ Independent (fun _ => ρ) S := Iff.rfl

/-- Fixed design: the inputs are `x`, the labels are independent draws from `κ`. -/
def FixedDesign (κ : Kernel X Y) [IsFiniteKernel κ] (x : Fin n → X)
    (S : Measure (Fin n → X × Y)) : Prop :=
  S = labelled κ x

/-- `n` distinct inputs, uniformly at random from the finite input space, then labelled. -/
def WithoutReplacement [Finite X] (κ : Kernel X Y) [IsFiniteKernel κ]
    (S : Measure (Fin n → X × Y)) : Prop :=
  S = (uniformOn {x : Fin n → X | Function.Injective x}).bind (labelled κ)

/-- The dataset law does not depend on the order of the examples. -/
def Exchangeable (S : Measure (Fin n → X × Y)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), S.map (fun d => d ∘ σ) = S

/-- Huber contamination: IID draws from `(1 - ε) ρ + ε Q`. -/
def Contaminated (ρ Q : Measure (X × Y)) (ε : ℝ≥0∞) (S : Measure (Fin n → X × Y)) : Prop :=
  IID ((1 - ε) • ρ + ε • Q) S

/-- Distribution shift: IID draws from `Q` (the risk is measured on the setting's own law). -/
def Shifted (Q : Measure (X × Y)) (S : Measure (Fin n → X × Y)) : Prop := IID Q S

/-- Contamination with `ε = 0` is IID sampling. -/
theorem contaminated_zero {ρ Q : Measure (X × Y)} {S : Measure (Fin n → X × Y)} :
    Contaminated ρ Q 0 S ↔ IID ρ S := by
  simp [Contaminated]

/-- IID sampling is exchangeable. -/
theorem IID.exchangeable {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Measure (Fin n → X × Y)} (h : IID ρ S) : Exchangeable S := by
  intro σ
  subst h
  have hp := measurePreserving_arrowCongr' (fun _ : Fin n => ρ) (fun _ => ρ) σ.symm
    (MeasurableEquiv.refl (X × Y)) (fun _ => MeasurePreserving.id ρ)
  have hσ : (fun d : Fin n → X × Y => d ∘ σ) =
      MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl (X × Y)) := by
    funext d
    rfl
  rw [hσ]
  exact hp.map_eq

end OpenTheory.Assumptions.Sampling
