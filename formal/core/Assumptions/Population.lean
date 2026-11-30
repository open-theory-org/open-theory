import Assumptions.Basic
import Mathlib.Probability.UniformOn
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Distributions.Pareto
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-! # Population axis: structure of `P_X`

The axis is built the same way as the task axis: named laws, constructors that build new laws
from old ones, and properties of a law.

| Kind | Primitives | Mathlib |
| --- | --- | --- |
| named law | every law of `Mathlib/Probability/Distributions` (checked by `check_atlas.py`), plus `Dirac`, `Uniform`, `ContinuousUniform`, `OfPMF`, `RandomGraph` | `dirac`, `uniformOn`, `cond`, `PMF.toMeasure`, `bernoulliMeasure`, `binomial`, `poissonMeasure`, `geometricMeasure`, `gaussianReal`, `stdGaussian`, `multivariateGaussian`, `expMeasure`, `gammaMeasure`, `betaMeasure`, `cauchyMeasure`, `paretoMeasure`, `setBernoulli`, `binomialRandom` |
| constructor | `Product`, `IIDCoordinates`, `Pushforward` (latent-variable / generative), `Mixture`, `WithDensity`, `Conditioned` | `Measure.pi`, `Measure.map`, `Measure.join`, `withDensity`, `cond` |
| property | `Probability`, `Gaussian`, `BoundedSupport`, `FiniteSupport`, `SubGaussianCoordinates`, `FiniteMoment`, `Invariant`, `LowDimensional`, `HasDensity` | `IsProbabilityMeasure`, `IsGaussian`, `HasSubgaussianMGF`, `MemLp`, `SMulInvariantMeasure` |

`Pushforward` is how structure of the inputs is expressed: the manifold hypothesis is a
pushforward of a low-dimensional law by a smooth map, and the task-axis primitives apply to the
map. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

namespace OpenTheory.Assumptions.Population

variable {X : Type*} [MeasurableSpace X]

/-! ## Named laws -/

/-- A point mass. -/
def Dirac (x₀ : X) (P : Measure X) : Prop := P = Measure.dirac x₀

/-- Uniform on a finite input space. -/
def Uniform [Fintype X] (P : Measure X) : Prop := P = uniformOn Set.univ

/-- Uniform on a set `s` for a reference measure (Mathlib `cond`): Lebesgue-uniform on a box. -/
def ContinuousUniform (μ : Measure X) (s : Set X) (P : Measure X) : Prop := P = μ[|s]

/-- The law of a probability mass function. -/
def OfPMF (p : PMF X) (P : Measure X) : Prop := P = p.toMeasure

/-- Two-point (Bernoulli) law: `x` with probability `p`, `y` otherwise. -/
def Bernoulli (x y : X) (p : I) (P : Measure X) : Prop := P = bernoulliMeasure x y p

def Binomial (n : ℕ) (p : I) (P : Measure ℕ) : Prop := P = binomial n p

def Poisson (r : ℝ≥0) (P : Measure ℕ) : Prop := P = poissonMeasure r

def Geometric (p : I) (P : Measure ℕ) : Prop := P = geometricMeasure p

def GaussianReal (m : ℝ) (v : ℝ≥0) (P : Measure ℝ) : Prop := P = gaussianReal m v

/-- Standard Gaussian on a finite-dimensional inner product space. -/
def StdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (P : Measure E) : Prop :=
  P = stdGaussian E

/-- Gaussian with mean `μ` and covariance `S` on `EuclideanSpace ℝ ι`. -/
def MultivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (P : Measure (EuclideanSpace ℝ ι)) : Prop :=
  P = multivariateGaussian μ S

def Exponential (r : ℝ) (P : Measure ℝ) : Prop := P = expMeasure r

def Gamma (a r : ℝ) (P : Measure ℝ) : Prop := P = gammaMeasure a r

def Beta (a b : ℝ) (P : Measure ℝ) : Prop := P = betaMeasure a b

def Cauchy (x₀ : ℝ) (γ : ℝ≥0) (P : Measure ℝ) : Prop := P = cauchyMeasure x₀ γ

def Pareto (t r : ℝ) (P : Measure ℝ) : Prop := P = paretoMeasure t r

/-- A random subset of `u`, each element kept independently with probability `p`. -/
def SetBernoulli {ι : Type*} (u : Set ι) (p : I) (P : Measure (Set ι)) : Prop :=
  P = setBernoulli u p

/-- Erdős–Rényi random graphs `G(V, p)`: inputs are graphs. -/
def RandomGraph (V : Type*) (p : I) (P : Measure (SimpleGraph V)) : Prop :=
  P = SimpleGraph.binomialRandom V p

/-! ## Constructors -/

/-- Independent coordinates with the given marginals. -/
def Product {ι R : Type*} [Fintype ι] [MeasurableSpace R] (P : Measure (ι → R))
    (Q : ι → Measure R) [∀ i, SigmaFinite (Q i)] : Prop :=
  P = Measure.pi Q

/-- IID coordinates with common marginal `Q`. -/
def IIDCoordinates {ι R : Type*} [Fintype ι] [MeasurableSpace R] (P : Measure (ι → R))
    (Q : Measure R) [SigmaFinite Q] : Prop :=
  Product P (fun _ => Q)

/-- Latent-variable (generative) population: `x = g z` with `z ∼ Q`. -/
def Pushforward {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) (g : Z → X) (P : Measure X) :
    Prop :=
  P = Q.map g

/-- A mixture of laws, mixed by `M` (Mathlib's `Measure.join`). -/
def Mixture (M : Measure (Measure X)) (P : Measure X) : Prop := P = M.join

/-- Density `ρ` with respect to a reference measure `μ`. -/
def WithDensity (μ : Measure X) (ρ : X → ℝ≥0∞) (P : Measure X) : Prop := P = μ.withDensity ρ

/-- A reference law conditioned on the event `s`. -/
def Conditioned (μ : Measure X) (s : Set X) (P : Measure X) : Prop := P = μ[|s]

/-! ## Properties -/

/-- The input law is a probability measure. -/
def Probability (P : Measure X) : Prop := IsProbabilityMeasure P

/-- A Gaussian law: every continuous linear form is a real Gaussian. -/
def Gaussian {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] (P : Measure E) : Prop :=
  IsGaussian P

/-- Inputs have norm at most `B` almost surely. -/
def BoundedSupport [Norm X] (B : ℝ) (P : Measure X) : Prop := ∀ᵐ x ∂P, ‖x‖ ≤ B

/-- The law is carried by a finite set. -/
def FiniteSupport (P : Measure X) : Prop := ∃ s : Set X, s.Finite ∧ P sᶜ = 0

/-- Each coordinate is sub-Gaussian with variance proxy `c`. -/
def SubGaussianCoordinates {ι : Type*} (c : ℝ≥0) (P : Measure (ι → ℝ)) : Prop :=
  ∀ i, HasSubgaussianMGF (fun x => x i) c P

/-- The input has a finite moment of order `p` (Mathlib `MemLp`). -/
def FiniteMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (p : ℝ≥0∞)
    (P : Measure E) : Prop :=
  MemLp id p P

/-- The input law is invariant under the action of `G`. -/
def Invariant (G : Type*) [SMul G X] (P : Measure X) : Prop := SMulInvariantMeasure G X P

/-- The inputs lie in a linear subspace of dimension at most `k` almost surely. -/
def LowDimensional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (P : Measure E) : Prop :=
  ∃ V : Submodule ℝ E, Module.finrank ℝ V ≤ k ∧ P (V : Set E)ᶜ = 0

/-- The input law has a density with respect to the reference measure of `X`. -/
def HasDensity {X : Type*} [MeasureSpace X] (P : Measure X) : Prop := P ≪ volume

/-! ## Relations -/

/-- The uniform law on a nonempty finite space is a probability measure. -/
theorem Uniform.probability [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
    {P : Measure X} (h : Uniform P) : Probability P := by
  rw [Probability, h]
  infer_instance

/-- The uniform law on a finite space has finite support. -/
theorem Uniform.finiteSupport [Fintype X] {P : Measure X} (_h : Uniform P) : FiniteSupport P :=
  ⟨Set.univ, Set.finite_univ, by simp⟩

/-- A point mass has finite support. -/
theorem Dirac.finiteSupport [MeasurableSingletonClass X] {x₀ : X} {P : Measure X}
    (h : Dirac x₀ P) : FiniteSupport P :=
  ⟨{x₀}, Set.finite_singleton x₀, by subst h; simp⟩

/-- A point mass is a probability law. -/
theorem Dirac.probability {x₀ : X} {P : Measure X} (h : Dirac x₀ P) : Probability P := by
  rw [Probability, h]
  infer_instance

/-- The uniform law on `s` is the reference measure conditioned on `s`. -/
theorem continuousUniform_iff_conditioned {μ : Measure X} {s : Set X} {P : Measure X} :
    ContinuousUniform μ s P ↔ Conditioned μ s P := Iff.rfl

/-- A standard Gaussian is Gaussian. -/
theorem StdGaussian.gaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure E}
    (h : StdGaussian P) : Gaussian P := by
  rw [Gaussian, h]
  infer_instance

end OpenTheory.Assumptions.Population
