import Foundations.Data.Spectrum
import Objects.Protocol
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
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum

/-! # World Population Axis: Parametric Laws, Constructors, Tail/Geometric & Spectral Predicates

Layer 3 (`Assumptions.World.Population`) formalization of population structure on `P : Measure X`:
* Named Mathlib distributions (`Dirac`, `Uniform`, `ContinuousUniform`, `OfPMF`, `Bernoulli`,
  `Binomial`, `Poisson`, `Geometric`, `GaussianReal`, `StdGaussian`, `MultivariateGaussian`,
  `Exponential`, `Gamma`, `Beta`, `Cauchy`, `Pareto`, `SetBernoulli`, `RandomGraph`);
* Distributional constructors (`Product`, `IIDCoordinates`, `Pushforward`, `Mixture`,
  `WithDensity`, `Conditioned`);
* Tail, geometric, symmetry, and density properties (`Probability`, `Gaussian`, `BoundedSupport`,
  `FiniteSupport`, `SubGaussianCoordinates`, `FiniteMoment`, `Invariant`, `LowDimensional`,
  `HasDensity`);
* Canonical spectral-gap predicates (`HasSpectrumGap`, `HasSpectralGap`, `HasMatrixSpectralGap`,
  `S2-GAP-9`) lifting `OpenTheory.SpectralGap` onto covariance/Gram operators and signal matrices.

Uses `namespace OpenTheory.Assumptions.World.Population` for zero collision with legacy
`OpenTheory.Assumptions.Population`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory
open scoped NNReal ENNReal unitInterval

namespace OpenTheory.Assumptions.World.Population

variable {X : Type*} [MeasurableSpace X]

/-! ## Named Parametric Laws -/

/-- A point mass at `x₀`. -/
def Dirac (x₀ : X) (P : Measure X) : Prop :=
  P = Measure.dirac x₀

/-- Uniform distribution on a finite input space. -/
def Uniform [Fintype X] (P : Measure X) : Prop :=
  P = uniformOn Set.univ

/-- Uniform distribution on a set `s` for reference measure `μ`. -/
def ContinuousUniform (μ : Measure X) (s : Set X) (P : Measure X) : Prop :=
  P = μ[|s]

/-- Law induced by a probability mass function. -/
def OfPMF (p : PMF X) (P : Measure X) : Prop :=
  P = p.toMeasure

/-- Two-point Bernoulli law: `x` with probability `p`, `y` otherwise. -/
def Bernoulli (x y : X) (p : I) (P : Measure X) : Prop :=
  P = bernoulliMeasure x y p

def Binomial (n : ℕ) (p : I) (P : Measure ℕ) : Prop :=
  P = binomial n p

def Poisson (r : ℝ≥0) (P : Measure ℕ) : Prop :=
  P = poissonMeasure r

def Geometric (p : I) (P : Measure ℕ) : Prop :=
  P = geometricMeasure p

def GaussianReal (m : ℝ) (v : ℝ≥0) (P : Measure ℝ) : Prop :=
  P = gaussianReal m v

/-- Standard Gaussian on a finite-dimensional real inner product space. -/
def StdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (P : Measure E) : Prop :=
  P = stdGaussian E

/-- Multivariate Gaussian with mean `μ` and covariance matrix `S` on `EuclideanSpace ℝ ι`. -/
def MultivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (P : Measure (EuclideanSpace ℝ ι)) : Prop :=
  P = multivariateGaussian μ S

def Exponential (r : ℝ) (P : Measure ℝ) : Prop :=
  P = expMeasure r

def Gamma (a r : ℝ) (P : Measure ℝ) : Prop :=
  P = gammaMeasure a r

def Beta (a b : ℝ) (P : Measure ℝ) : Prop :=
  P = betaMeasure a b

def Cauchy (x₀ : ℝ) (γ : ℝ≥0) (P : Measure ℝ) : Prop :=
  P = cauchyMeasure x₀ γ

def Pareto (t r : ℝ) (P : Measure ℝ) : Prop :=
  P = paretoMeasure t r

/-- Random subset of `u`, retaining each element independently with probability `p`. -/
def SetBernoulli {ι : Type*} (u : Set ι) (p : I) (P : Measure (Set ι)) : Prop :=
  P = setBernoulli u p

/-- Erdős–Rényi random graphs `G(V, p)`. -/
def RandomGraph (V : Type*) (p : I) (P : Measure (SimpleGraph V)) : Prop :=
  P = SimpleGraph.binomialRandom V p

/-! ## Distributional Constructors -/

/-- Independent coordinates with marginals `Q`. -/
def Product {ι R : Type*} [Fintype ι] [MeasurableSpace R] (P : Measure (ι → R))
    (Q : ι → Measure R) [∀ i, SigmaFinite (Q i)] : Prop :=
  P = Measure.pi Q

/-- IID coordinates with common marginal `Q`. -/
def IIDCoordinates {ι R : Type*} [Fintype ι] [MeasurableSpace R] (P : Measure (ι → R))
    (Q : Measure R) [SigmaFinite Q] : Prop :=
  Product P (fun _ => Q)

/-- Latent-variable / generative pushforward population `x = g z` with `z ~ Q`. -/
def Pushforward {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) (g : Z → X) (P : Measure X) :
    Prop :=
  P = Q.map g

/-- Mixture of laws mixed by `M` (`Measure.join`). -/
def Mixture (M : Measure (Measure X)) (P : Measure X) : Prop :=
  P = M.join

/-- Density `ρ` with respect to a reference measure `μ`. -/
def WithDensity (μ : Measure X) (ρ : X → ℝ≥0∞) (P : Measure X) : Prop :=
  P = μ.withDensity ρ

/-- Reference law conditioned on event `s`. -/
def Conditioned (μ : Measure X) (s : Set X) (P : Measure X) : Prop :=
  P = μ[|s]

/-! ## Tail, Geometric, Symmetry, and Density Properties -/

/-- The input law is a probability measure. -/
def Probability (P : Measure X) : Prop :=
  IsProbabilityMeasure P

/-- Gaussian law: every continuous linear form is a real Gaussian. -/
def Gaussian {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] (P : Measure E) : Prop :=
  IsGaussian P

/-- Almost-sure norm bound `‖x‖ ≤ B`. -/
def BoundedSupport [Norm X] (B : ℝ) (P : Measure X) : Prop :=
  ∀ᵐ x ∂P, ‖x‖ ≤ B

/-- Supported on a finite set. -/
def FiniteSupport (P : Measure X) : Prop :=
  ∃ s : Set X, s.Finite ∧ P sᶜ = 0

/-- Coordinatewise sub-Gaussian MGF with variance proxy `c`. -/
def SubGaussianCoordinates {ι : Type*} (c : ℝ≥0) (P : Measure (ι → ℝ)) : Prop :=
  ∀ i, HasSubgaussianMGF (fun x => x i) c P

/-- Finite `L^p` moment (`MemLp id p P`). -/
def FiniteMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (p : ℝ≥0∞)
    (P : Measure E) : Prop :=
  MemLp id p P

/-- Invariant under an action of `G`. -/
def Invariant (G : Type*) [SMul G X] (P : Measure X) : Prop :=
  SMulInvariantMeasure G X P

/-- Supported on a linear subspace of dimension at most `k`. -/
def LowDimensional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (k : ℕ) (P : Measure E) : Prop :=
  ∃ V : Submodule ℝ E, Module.finrank ℝ V ≤ k ∧ P (V : Set E)ᶜ = 0

/-- Absolutely continuous with respect to ambient `volume`. -/
def HasDensity {X : Type*} [MeasureSpace X] (P : Measure X) : Prop :=
  P ≪ volume

/-! ## Canonical Spectral-Gap Predicates (`S2-GAP-9`) -/

/-- Rank-`r` spectral gap on an ordered spectrum `eig : Fin d → ℝ` witnessing `OpenTheory.SpectralGap`:
the top `r` eigenvalues are at least `g.leading`, while the remaining tail eigenvalues are at most
`g.bulk` (`g.leading ≥ g.bulk + g.gap`, `g.gap > 0`). -/
def HasSpectrumGap {d : ℕ} (eig : Fin d → ℝ) (r : ℕ) (g : SpectralGap) : Prop :=
  0 < r ∧ r ≤ d ∧
    (∀ i : Fin d, i.val < r → g.leading ≤ eig i) ∧
    (∀ i : Fin d, r ≤ i.val → eig i ≤ g.bulk)

/-- Canonical spectral gap on a symmetric operator `T : E →ₗ[ℝ] E` (data covariance / Gram
operator on a finite-dimensional real inner product space), reusing Mathlib's sorted eigenvalues
`hT.eigenvalues rfl`. -/
def HasSpectralGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (r : ℕ)
    (g : SpectralGap) : Prop :=
  HasSpectrumGap (hT.eigenvalues rfl) r g

/-- Canonical spectral gap on a Hermitian/symmetric real matrix `A : Matrix ι ι ℝ` (such as a
covariance matrix or signal Gram matrix `W₀ᵀ W₀`), reusing Mathlib's sorted `hA.eigenvalues₀`. -/
def HasMatrixSpectralGap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (r : ℕ) (g : SpectralGap) : Prop :=
  HasSpectrumGap hA.eigenvalues₀ r g

/-- Strict separation between leading (`i < r`) and bulk (`r ≤ j`) eigenvalues under
`HasSpectrumGap`. -/
theorem HasSpectrumGap.strict_separation {d r : ℕ} {eig : Fin d → ℝ} {g : SpectralGap}
    (h : HasSpectrumGap eig r g) {i j : Fin d} (hi : i.val < r) (hj : r ≤ j.val) :
    eig j + g.gap ≤ eig i ∧ eig j < eig i := by
  have hlead : g.leading ≤ eig i := h.2.2.1 i hi
  have hbulk : eig j ≤ g.bulk := h.2.2.2 j hj
  have hsep : g.bulk + g.gap ≤ g.leading := g.separated
  have hpos : 0 < g.gap := g.gap_pos
  exact ⟨by linarith, by linarith⟩

/-- For any antitone spectrum (such as `LinearMap.IsSymmetric.eigenvalues` or
`Matrix.IsHermitian.eigenvalues₀`), checking the boundary indices `r - 1` and `r` suffices for
`HasSpectrumGap`. -/
theorem hasSpectrumGap_of_antitone {d r : ℕ} {eig : Fin d → ℝ} (hanti : Antitone eig)
    {g : SpectralGap} (hr0 : 0 < r) (hrd : r ≤ d)
    (hlead : g.leading ≤ eig ⟨r - 1, by omega⟩)
    (hbulk : ∀ hlt : r < d, eig ⟨r, hlt⟩ ≤ g.bulk) :
    HasSpectrumGap eig r g := by
  refine ⟨hr0, hrd, ?_, ?_⟩
  · intro i hi
    have hle : i ≤ ⟨r - 1, by omega⟩ := by
      change i.val ≤ r - 1
      omega
    exact le_trans hlead (hanti hle)
  · intro i hi
    have hlt : r < d := lt_of_le_of_lt hi i.isLt
    have hle : ⟨r, hlt⟩ ≤ i := hi
    exact le_trans (hanti hle) (hbulk hlt)

/-- Boundary criterion for `HasSpectralGap` on a symmetric operator (via
`LinearMap.IsSymmetric.eigenvalues_antitone`). -/
theorem hasSpectralGap_of_boundary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {r : ℕ} {g : SpectralGap}
    (hr0 : 0 < r) (hrd : r ≤ Module.finrank ℝ E)
    (hlead : g.leading ≤ hT.eigenvalues rfl ⟨r - 1, by omega⟩)
    (hbulk : ∀ hlt : r < Module.finrank ℝ E, hT.eigenvalues rfl ⟨r, hlt⟩ ≤ g.bulk) :
    HasSpectralGap T hT r g :=
  hasSpectrumGap_of_antitone (hT.eigenvalues_antitone rfl) hr0 hrd hlead hbulk

/-! ## Relations -/

theorem Uniform.probability [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
    {P : Measure X} (h : Uniform P) : Probability P := by
  rw [Probability, h]
  infer_instance

theorem Uniform.finiteSupport [Fintype X] {P : Measure X} (h : Uniform P) : FiniteSupport P := by
  rw [h]
  exact ⟨Set.univ, Set.finite_univ, by simp⟩

theorem Dirac.finiteSupport [MeasurableSingletonClass X] {x₀ : X} {P : Measure X}
    (h : Dirac x₀ P) : FiniteSupport P :=
  ⟨{x₀}, Set.finite_singleton x₀, by subst h; simp⟩

theorem Dirac.probability {x₀ : X} {P : Measure X} (h : Dirac x₀ P) : Probability P := by
  rw [Probability, h]
  infer_instance

theorem continuousUniform_iff_conditioned {μ : Measure X} {s : Set X} {P : Measure X} :
    ContinuousUniform μ s P ↔ Conditioned μ s P :=
  Iff.rfl

theorem StdGaussian.gaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure E}
    (h : StdGaussian P) : Gaussian P := by
  rw [Gaussian, h]
  infer_instance

end OpenTheory.Assumptions.World.Population
