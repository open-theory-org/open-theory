import Assumptions.Generated.Hom.Analysis
import Assumptions.Generated.Predicate.Algebra
import Assumptions.Generated.Predicate.Analysis
import Assumptions.Generated.Predicate.Computability
import Assumptions.Generated.Predicate.Data
import Assumptions.Generated.Predicate.Geometry
import Assumptions.Generated.Predicate.Init
import Assumptions.Generated.Predicate.LinearAlgebra
import Assumptions.Generated.Predicate.Logic
import Assumptions.Generated.Predicate.MeasureTheory
import Assumptions.Generated.Predicate.NumberTheory
import Assumptions.Generated.Predicate.Order
import Assumptions.Generated.Predicate.Topology
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Calculus.Conformal.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.FunLike.Embedding
import Mathlib.Basic.SProd
import Mathlib.Computability.AkraBazzi.GrowsPolynomially
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.WithBot
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Real

/-! # Generated: implications between predicates, Analysis

Generated by `tools/atlas/generate.py` (enumerator `tools/atlas/Enumerate.lean`). Do not
edit: rerun the generator. Each theorem: a predicate implies another (proved by the Mathlib lemma or instance it names), or a bundled map satisfies a predicate.
-/

set_option linter.unusedVariables false
-- a universe structure inherited from the Mathlib declaration (as in Mathlib itself)
set_option linter.checkUnivs false

universe u_1 u_2 u_3 u_4 u_5

/-- A map of type `AffineIsometry` satisfies `AntilipschitzWith` (Mathlib `AffineIsometry.antilipschitzWith`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometry.satAntilipschitzWith {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometry 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatAntilipschitzWith 1 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometry.antilipschitzWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `AffineIsometry` satisfies `Continuous` (Mathlib `AffineIsometry.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometry.satContinuous {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometry 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometry.continuous _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `AffineIsometry` satisfies `Isometry` (Mathlib `AffineIsometry.isometry`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometry.satIsometry {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometry 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatIsometry f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometry.isometry _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `AffineIsometry` satisfies `LipschitzWith` (Mathlib `AffineIsometry.lipschitzWith`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometry.satLipschitzWith {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometry 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatLipschitzWith 1 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometry.lipschitzWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `AffineIsometryEquiv` satisfies `AntilipschitzWith` (Mathlib `AffineIsometryEquiv.antilipschitzWith`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv.satAntilipschitzWith {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatAntilipschitzWith 1 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometryEquiv.antilipschitzWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `AffineIsometryEquiv` satisfies `Continuous` (Mathlib `AffineIsometryEquiv.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv.satContinuous {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometryEquiv.continuous _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `AffineIsometryEquiv` satisfies `Function.Bijective` (Mathlib `AffineIsometryEquiv.bijective`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv.satFunctionBijective {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionBijective f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometryEquiv.bijective _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `AffineIsometryEquiv` satisfies `Function.Injective` (Mathlib `EmbeddingLike.injective`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv.satFunctionInjective {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionInjective f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.EmbeddingLike.injective _ _ _ _ _ φ

/-- A map of type `AffineIsometryEquiv` satisfies `Function.Surjective` (Mathlib `AffineIsometryEquiv.surjective`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv.satFunctionSurjective {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionSurjective f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometryEquiv.surjective _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `AffineIsometryEquiv` satisfies `Isometry` (Mathlib `AffineIsometryEquiv.isometry`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv.satIsometry {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatIsometry f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometryEquiv.isometry _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `AffineIsometryEquiv` satisfies `LipschitzWith` (Mathlib `AffineIsometryEquiv.lipschitzWith`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv.satLipschitzWith {𝕜 : Type u_1} {V : Type u_2} {V₂ : Type u_3} {P : Type u_4} {P₂ : Type u_5} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P] [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂] {f : P → P₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsAffineIsometryEquiv 𝕜 V V₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatLipschitzWith 1 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.AffineIsometryEquiv.lipschitzWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `CompletelyPositiveMap` satisfies `Continuous` (Mathlib `ContinuousMapClass.map_continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsCompletelyPositiveMap.satContinuous {A₁ : Type u_1} {A₂ : Type u_2} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [PartialOrder A₁] [PartialOrder A₂] [StarOrderedRing A₁] [StarOrderedRing A₂] {f : A₁ → A₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsCompletelyPositiveMap f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.ContinuousMapClass.map_continuous _ _ _ _ _ _ _ φ

/-- A map of type `CompletelyPositiveMap` satisfies `Monotone` (Mathlib `OrderHomClass.mono`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsCompletelyPositiveMap.satMonotone {A₁ : Type u_1} {A₂ : Type u_2} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [PartialOrder A₁] [PartialOrder A₂] [StarOrderedRing A₁] [StarOrderedRing A₂] {f : A₁ → A₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsCompletelyPositiveMap f) :
    OpenTheory.Assumptions.Generated.Task.SatMonotone f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.OrderHomClass.mono _ _ _ _ _ _ _ φ

/-- A map of type `ContDiffMapSupportedIn` satisfies `ContDiff` (Mathlib `ContDiffMapSupportedIn.contDiff`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsContDiffMapSupportedIn.satContDiff {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {K : TopologicalSpace.Compacts E} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsContDiffMapSupportedIn n K f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiff ℝ ↑n f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.ContDiffMapSupportedIn.contDiff _ _ _ _ _ _ _ _ φ

/-- A map of type `ContDiffMapSupportedIn` satisfies `Continuous` (Mathlib `ContinuousMapClass.map_continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsContDiffMapSupportedIn.satContinuous {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {K : TopologicalSpace.Compacts E} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsContDiffMapSupportedIn n K f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.ContinuousMapClass.map_continuous _ _ _ _ _ _ _ φ

/-- A map of type `ContDiffMapSupportedIn` satisfies `HasCompactSupport` (Mathlib `ContDiffMapSupportedIn.hasCompactSupport`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsContDiffMapSupportedIn.satHasCompactSupport {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {K : TopologicalSpace.Compacts E} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsContDiffMapSupportedIn n K f) :
    OpenTheory.Assumptions.Generated.Task.SatHasCompactSupport f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.ContDiffMapSupportedIn.hasCompactSupport _ _ _ _ _ _ _ _ φ

/-- A map of type `ContDiffMapSupportedIn` satisfies `Set.EqOn` (Mathlib `ContDiffMapSupportedIn.zero_on_compl`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsContDiffMapSupportedIn.satSetEqOn {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {K : TopologicalSpace.Compacts E} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsContDiffMapSupportedIn n K f) :
    OpenTheory.Assumptions.Generated.Task.SatSetEqOn 0 ((↑K)ᶜ) f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.ContDiffMapSupportedIn.zero_on_compl _ _ _ _ _ _ _ _ φ

/-- A map of type `ContinuousLinearMapWOT` satisfies `Continuous` (Mathlib `ContinuousMapClass.map_continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsContinuousLinearMapWOT.satContinuous {𝕜₁ : Type u_1} {𝕜₂ : Type u_2} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} {E : Type u_3} {F : Type u_4} [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E] [AddCommGroup F] [TopologicalSpace F] [Module 𝕜₂ F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsContinuousLinearMapWOT 𝕜₁ 𝕜₂ σ f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.ContinuousMapClass.map_continuous _ _ _ _ _ _ _ φ

/-- A map of type `HilbertBasis` satisfies `Orthonormal` (Mathlib `HilbertBasis.orthonormal`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsHilbertBasis.satOrthonormal {ι : Type u_1} {𝕜 : Type u_2} [RCLike 𝕜] {E : Type u_3} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f : ι → E}
    (h : OpenTheory.Assumptions.Generated.Task.IsHilbertBasis 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatOrthonormal 𝕜 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.HilbertBasis.orthonormal _ _ _ _ _ _ φ

/-- A map of type `LinearIsometry` satisfies `AntilipschitzWith` (Mathlib `IsometryClass.antilipschitzWith`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometry.satAntilipschitzWith {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometry R R₂ σ₁₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatAntilipschitzWith 1 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.IsometryClass.antilipschitzWith _ _ _ _ _ _ _ φ

/-- A map of type `LinearIsometry` satisfies `Continuous` (Mathlib `ContinuousMapClass.map_continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometry.satContinuous {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometry R R₂ σ₁₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.ContinuousMapClass.map_continuous _ _ _ _ _ _ _ φ

/-- A map of type `LinearIsometry` satisfies `Isometry` (Mathlib `LinearIsometry.isometry`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometry.satIsometry {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometry R R₂ σ₁₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatIsometry f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.LinearIsometry.isometry _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `LinearIsometry` satisfies `LipschitzWith` (Mathlib `IsometryClass.lipschitzWith`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometry.satLipschitzWith {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometry R R₂ σ₁₂ f) :
    OpenTheory.Assumptions.Generated.Task.SatLipschitzWith 1 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.IsometryClass.lipschitzWith _ _ _ _ _ _ _ φ

/-- A map of type `LinearIsometryEquiv` satisfies `AntilipschitzWith` (Mathlib `IsometryClass.antilipschitzWith`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv.satAntilipschitzWith {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv R R₂ σ₁₂ σ₂₁ f) :
    OpenTheory.Assumptions.Generated.Task.SatAntilipschitzWith 1 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.IsometryClass.antilipschitzWith _ _ _ _ _ _ _ φ

/-- A map of type `LinearIsometryEquiv` satisfies `Continuous` (Mathlib `HomeomorphClass.map_continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv.satContinuous {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv R R₂ σ₁₂ σ₂₁ f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.HomeomorphClass.map_continuous _ _ _ _ _ _ _ φ

/-- A map of type `LinearIsometryEquiv` satisfies `Function.Bijective` (Mathlib `EquivLike.bijective`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv.satFunctionBijective {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv R R₂ σ₁₂ σ₂₁ f) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionBijective f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.EquivLike.bijective _ _ _ _ φ

/-- A map of type `LinearIsometryEquiv` satisfies `Function.Injective` (Mathlib `EmbeddingLike.injective`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv.satFunctionInjective {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv R R₂ σ₁₂ σ₂₁ f) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionInjective f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.EmbeddingLike.injective _ _ _ _ _ φ

/-- A map of type `LinearIsometryEquiv` satisfies `Function.Surjective` (Mathlib `LinearIsometryEquiv.surjective`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv.satFunctionSurjective {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv R R₂ σ₁₂ σ₂₁ f) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionSurjective f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.LinearIsometryEquiv.surjective _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `LinearIsometryEquiv` satisfies `Isometry` (Mathlib `LinearIsometryEquiv.isometry`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv.satIsometry {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv R R₂ σ₁₂ σ₂₁ f) :
    OpenTheory.Assumptions.Generated.Task.SatIsometry f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.LinearIsometryEquiv.isometry _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ

/-- A map of type `LinearIsometryEquiv` satisfies `LipschitzWith` (Mathlib `IsometryClass.lipschitzWith`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv.satLipschitzWith {R : Type u_1} {R₂ : Type u_2} {E : Type u_3} {E₂ : Type u_4} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂] {f : E → E₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsLinearIsometryEquiv R R₂ σ₁₂ σ₂₁ f) :
    OpenTheory.Assumptions.Generated.Task.SatLipschitzWith 1 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.IsometryClass.lipschitzWith _ _ _ _ _ _ _ φ

/-- A map of type `NormedAddGroupHom` satisfies `Continuous` (Mathlib `ContinuousMapClass.map_continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsNormedAddGroupHom.satContinuous {V₁ : Type u_1} {V₂ : Type u_2} [SeminormedAddCommGroup V₁] [SeminormedAddCommGroup V₂] {f : V₁ → V₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsNormedAddGroupHom f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.ContinuousMapClass.map_continuous _ _ _ _ _ _ _ φ

/-- A map of type `NormedAddGroupHom` satisfies `UniformContinuous` (Mathlib `NormedAddGroupHom.uniformContinuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsNormedAddGroupHom.satUniformContinuous {V₁ : Type u_1} {V₂ : Type u_2} [SeminormedAddCommGroup V₁] [SeminormedAddCommGroup V₂] {f : V₁ → V₂}
    (h : OpenTheory.Assumptions.Generated.Task.IsNormedAddGroupHom f) :
    OpenTheory.Assumptions.Generated.Task.SatUniformContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.NormedAddGroupHom.uniformContinuous _ _ _ _ φ

/-- A map of type `OrthonormalBasis` satisfies `Orthonormal` (Mathlib `OrthonormalBasis.orthonormal`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsOrthonormalBasis.satOrthonormal {ι : Type u_1} {𝕜 : Type u_2} [RCLike 𝕜] {E : Type u_3} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] {f : ι → E}
    (h : OpenTheory.Assumptions.Generated.Task.IsOrthonormalBasis 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatOrthonormal 𝕜 f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.OrthonormalBasis.orthonormal _ _ _ _ _ _ _ φ

/-- A map of type `RKHS.H₀` satisfies `Function.HasFiniteSupport` (Mathlib `Finsupp.hasFiniteSupport`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsRKHSH.satFunctionHasFiniteSupport {𝕜 : Type u_1} [RCLike 𝕜] {X : Type u_2} {V : Type u_3} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {K : Matrix X X (V →L[𝕜] V)} {f : X × V → 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.IsRKHSH K f) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionHasFiniteSupport f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.Finsupp.hasFiniteSupport _ _ _ φ

/-- A map of type `SchwartzMap` satisfies `Continuous` (Mathlib `SchwartzMap.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsSchwartzMap.satContinuous {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsSchwartzMap f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.SchwartzMap.continuous _ _ _ _ _ _ φ

/-- A map of type `SchwartzMap` satisfies `Differentiable` (Mathlib `SchwartzMap.differentiable`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsSchwartzMap.satDifferentiable {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsSchwartzMap f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiable ℝ f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.SchwartzMap.differentiable _ _ _ _ _ _ φ

/-- A map of type `SchwartzMap` satisfies `Function.HasTemperateGrowth` (Mathlib `SchwartzMap.hasTemperateGrowth`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsSchwartzMap.satFunctionHasTemperateGrowth {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsSchwartzMap f) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionHasTemperateGrowth f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.SchwartzMap.hasTemperateGrowth _ _ _ _ _ _ φ

/-- A map of type `TestFunction` satisfies `ContDiff` (Mathlib `TestFunction.contDiff`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsTestFunction.satContDiff {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : TopologicalSpace.Opens E} {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsTestFunction Ω n f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiff ℝ ↑n f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.TestFunction.contDiff _ _ _ _ _ _ _ _ φ

/-- A map of type `TestFunction` satisfies `Continuous` (Mathlib `ContinuousMapClass.map_continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsTestFunction.satContinuous {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : TopologicalSpace.Opens E} {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsTestFunction Ω n f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.ContinuousMapClass.map_continuous _ _ _ _ _ _ _ φ

/-- A map of type `TestFunction` satisfies `HasCompactSupport` (Mathlib `TestFunction.hasCompactSupport`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsTestFunction.satHasCompactSupport {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : TopologicalSpace.Opens E} {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsTestFunction Ω n f) :
    OpenTheory.Assumptions.Generated.Task.SatHasCompactSupport f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.TestFunction.hasCompactSupport _ _ _ _ _ _ _ _ φ

/-- A map of type `TestFunction` satisfies `Set.EqOn` (Mathlib `TestFunction.zero_on_compl`). -/
theorem OpenTheory.Assumptions.Generated.Task.IsTestFunction.satSetEqOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : TopologicalSpace.Opens E} {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.IsTestFunction Ω n f) :
    OpenTheory.Assumptions.Generated.Task.SatSetEqOn 0 ((↑Ω)ᶜ) f :=
  by obtain ⟨φ, rfl⟩ := h; exact @_root_.TestFunction.zero_on_compl _ _ _ _ _ _ _ _ φ

/-- `AnalyticAt` implies `AnalyticWithinAt` (Mathlib `AnalyticAt.analyticWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satAnalyticWithinAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt 𝕜 s x f :=
  @_root_.AnalyticAt.analyticWithinAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticAt` implies `ContDiffAt` (Mathlib `AnalyticAt.contDiffAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satContDiffAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {n : WithTop ℕ∞} [CompleteSpace F]
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 n x f :=
  @_root_.AnalyticAt.contDiffAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticAt` implies `ContinuousAt` (Mathlib `AnalyticAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satContinuousAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.AnalyticAt.continuousAt _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticAt` implies `DifferentiableAt` (Mathlib `AnalyticAt.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satDifferentiableAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.AnalyticAt.differentiableAt _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticAt` implies `DifferentiableWithinAt` (Mathlib `AnalyticAt.differentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satDifferentiableWithinAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f :=
  @_root_.AnalyticAt.differentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticAt` implies `HasFPowerSeriesAt` (Mathlib `AnalyticAt.hasFPowerSeriesAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satHasFPowerSeriesAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 (FormalMultilinearSeries.ofScalars 𝕜 fun (n : ℕ) ↦ iteratedDeriv n f x / ↑n.factorial) x f :=
  @_root_.AnalyticAt.hasFPowerSeriesAt _ _ _ _ _ _ h

/-- `AnalyticAt` implies `HasStrictDerivAt` (Mathlib `AnalyticAt.hasStrictDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satHasStrictDerivAt {𝕜 : Type u_2} [NontriviallyNormedField 𝕜] {F : Type u_1} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictDerivAt (deriv f x) x f :=
  @_root_.AnalyticAt.hasStrictDerivAt _ _ _ _ _ _ _ h

/-- `AnalyticAt` implies `HasStrictFDerivAt` (Mathlib `AnalyticAt.hasStrictFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satHasStrictFDerivAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕜 (fderiv 𝕜 f x) x f :=
  @_root_.AnalyticAt.hasStrictFDerivAt _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticAt` implies `InnerProductSpace.HarmonicAt` (Mathlib `AnalyticAt.harmonicAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satInnerProductSpaceHarmonicAt {F : Type u_1} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F} {x : ℂ} [CompleteSpace F]
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt ℂ x f) :
    OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicAt x f :=
  @_root_.AnalyticAt.harmonicAt _ _ _ _ _ _ h

/-- `AnalyticAt` implies `MeromorphicAt` (Mathlib `AnalyticAt.meromorphicAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satMeromorphicAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicAt x f :=
  @_root_.AnalyticAt.meromorphicAt _ _ _ _ _ _ _ h

/-- `AnalyticAt` implies `MeromorphicNFAt` (Mathlib `AnalyticAt.meromorphicNFAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticAt.satMeromorphicNFAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicNFAt x f :=
  @_root_.AnalyticAt.meromorphicNFAt _ _ _ _ _ _ _ h

/-- `AnalyticOn` implies `AnalyticAt`, when `s ∈ nhds z` (Mathlib `AnalyticOn.analyticAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOn.satAnalyticAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {z : E} {s : Set E} (hU : s ∈ nhds z)
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 z f :=
  @_root_.AnalyticOn.analyticAt _ _ _ _ _ _ _ _ _ _ _ hU h

/-- `AnalyticOn` implies `ContDiff` (Mathlib `AnalyticOn.contDiff`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOn.satContDiff {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 Set.univ f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 n f :=
  @_root_.AnalyticOn.contDiff _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOn` implies `ContDiffOn` (Mathlib `AnalyticOn.contDiffOn_of_completeSpace`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOn.satContDiffOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {n : WithTop ℕ∞} [CompleteSpace F]
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 n s f :=
  @_root_.AnalyticOn.contDiffOn_of_completeSpace _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOn` implies `ContinuousOn` (Mathlib `AnalyticOn.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOn.satContinuousOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn s f :=
  @_root_.AnalyticOn.continuousOn _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOn` implies `DifferentiableOn` (Mathlib `AnalyticOn.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOn.satDifferentiableOn {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f :=
  @_root_.AnalyticOn.differentiableOn _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOn` implies `HasFTaylorSeriesUpToOn`, when `UniqueDiffOn 𝕜 s` (Mathlib `AnalyticOn.hasFTaylorSeriesUpToOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOn.satHasFTaylorSeriesUpToOn {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E} {n : WithTop ℕ∞} (hu : UniqueDiffOn 𝕜 s)
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 n (ftaylorSeriesWithin 𝕜 f s) s f :=
  @_root_.AnalyticOn.hasFTaylorSeriesUpToOn _ _ _ _ _ _ _ _ _ _ _ h hu

/-- `AnalyticOnNhd` implies `AnalyticOn` (Mathlib `AnalyticOnNhd.analyticOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd.satAnalyticOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 s f :=
  @_root_.AnalyticOnNhd.analyticOn _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOnNhd` implies `ContDiff` (Mathlib `AnalyticOnNhd.contDiff`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd.satContDiff {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 Set.univ f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 n f :=
  @_root_.AnalyticOnNhd.contDiff _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOnNhd` implies `ContDiffOn` (Mathlib `AnalyticOnNhd.contDiffOn_of_completeSpace`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd.satContDiffOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {n : WithTop ℕ∞} [CompleteSpace F]
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 n s f :=
  @_root_.AnalyticOnNhd.contDiffOn_of_completeSpace _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOnNhd` implies `Continuous` (Mathlib `AnalyticOnNhd.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd.satContinuous {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 Set.univ f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  @_root_.AnalyticOnNhd.continuous _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOnNhd` implies `ContinuousOn` (Mathlib `AnalyticOnNhd.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd.satContinuousOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn s f :=
  @_root_.AnalyticOnNhd.continuousOn _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOnNhd` implies `DifferentiableOn` (Mathlib `AnalyticOnNhd.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd.satDifferentiableOn {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f :=
  @_root_.AnalyticOnNhd.differentiableOn _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOnNhd` implies `HasFTaylorSeriesUpToOn` (Mathlib `AnalyticOnNhd.hasFTaylorSeriesUpToOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd.satHasFTaylorSeriesUpToOn {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E} [CompleteSpace F] {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 n (ftaylorSeries 𝕜 f) s f :=
  @_root_.AnalyticOnNhd.hasFTaylorSeriesUpToOn _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticOnNhd` implies `MeromorphicNFOn` (Mathlib `AnalyticOnNhd.meromorphicNFOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd.satMeromorphicNFOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 U f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicNFOn U f :=
  @_root_.AnalyticOnNhd.meromorphicNFOn _ _ _ _ _ _ _ h

/-- `AnalyticOnNhd` implies `MeromorphicOn` (Mathlib `AnalyticOnNhd.meromorphicOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd.satMeromorphicOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 U f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicOn U f :=
  @_root_.AnalyticOnNhd.meromorphicOn _ _ _ _ _ _ _ h

/-- `AnalyticWithinAt` implies `ContDiffWithinAt` (Mathlib `AnalyticWithinAt.contDiffWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt.satContDiffWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞} [CompleteSpace F]
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 n s x f :=
  @_root_.AnalyticWithinAt.contDiffWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticWithinAt` implies `ContinuousWithinAt` (Mathlib `AnalyticWithinAt.continuousWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt.satContinuousWithinAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousWithinAt s x f :=
  @_root_.AnalyticWithinAt.continuousWithinAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `AnalyticWithinAt` implies `DifferentiableWithinAt` (Mathlib `AnalyticWithinAt.differentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt.satDifferentiableWithinAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 (insert x s) x f :=
  @_root_.AnalyticWithinAt.differentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `ApproximatesLinearOn` implies `ContinuousOn` (Mathlib `ApproximatesLinearOn.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatApproximatesLinearOn.satContinuousOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {s : Set E} {c : NNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatApproximatesLinearOn 𝕜 (f') s c f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn s f :=
  @_root_.ApproximatesLinearOn.continuousOn _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `ApproximatesLinearOn` implies `Set.SurjOn`, when `0 ≤ ε`, `Metric.closedBall b ε ⊆ s` (Mathlib `ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatApproximatesLinearOn.satSetSurjOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} [CompleteSpace E] {s : Set E} {c : NNReal} {f' : E →L[𝕜] F} {f'symm : f'.NonlinearRightInverse} {ε : ℝ} {b : E} (ε0 : 0 ≤ ε) (hε : Metric.closedBall b ε ⊆ s)
    (h : OpenTheory.Assumptions.Generated.Task.SatApproximatesLinearOn 𝕜 (f') s c f) :
    OpenTheory.Assumptions.Generated.Task.SatSetSurjOn (Metric.closedBall b ε) (Metric.closedBall (f b) (((↑f'symm.nnnorm)⁻¹ - ↑c) * ε)) f :=
  @_root_.ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ ε0 hε

/-- `Asymptotics.IsBigO` implies `Asymptotics.IsBigOTVS` (Mathlib `Asymptotics.IsBigO.isBigOTVS`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO.satAsymptoticsIsBigOTVS {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : α → E} {g : α → F} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOTVS 𝕜 F l g f :=
  @_root_.Asymptotics.IsBigO.isBigOTVS _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsBigO` implies `Asymptotics.IsLittleO`, when `g =o[l] k` (Mathlib `Asymptotics.IsBigO.trans_isLittleO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO.satAsymptoticsIsLittleO {α : Type u_1} {E : Type u_2} {G : Type u_3} {F' : Type u_4} [Norm E] [Norm G] [SeminormedAddCommGroup F'] {l : Filter α} {f : α → E} {g : α → F'} {k : α → G} (hgk : g =o[l] k)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO (F') l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO G l k f :=
  @_root_.Asymptotics.IsBigO.trans_isLittleO _ _ _ _ _ _ _ _ _ _ _ h hgk

/-- `Asymptotics.IsBigO` implies `Filter.Tendsto`, when `Filter.Tendsto g'' l (nhds 0)` (Mathlib `Asymptotics.IsBigO.trans_tendsto`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO.satFilterTendsto {α : Type u_1} {E'' : Type u_2} {F'' : Type u_3} [NormedAddCommGroup E''] [NormedAddCommGroup F''] {f'' : α → E''} {g'' : α → F''} {l : Filter α} (hg : Filter.Tendsto g'' l (nhds 0))
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO (F'') l (g'') f'') :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto l (nhds 0) f'' :=
  @_root_.Asymptotics.IsBigO.trans_tendsto _ _ _ _ _ _ _ _ h hg

/-- `Asymptotics.IsBigO` implies `HasFDerivAt`, when `1 < n` (Mathlib `Asymptotics.IsBigO.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO.satHasFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x₀ : E} {n : ℕ} (hn : 1 < n)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO ℝ (nhds x₀) (fun (x : E) ↦ ‖x - x₀‖ ^ n) f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 0 x₀ f :=
  @_root_.Asymptotics.IsBigO.hasFDerivAt _ _ _ _ _ _ _ _ _ _ _ h hn

/-- `Asymptotics.IsBigO` implies `HasFDerivWithinAt`, when `x₀ ∈ s`, `1 < n` (Mathlib `Asymptotics.IsBigO.hasFDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO.satHasFDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x₀ : E} {s : Set E} {n : ℕ} (hx₀ : x₀ ∈ s) (hn : 1 < n)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO ℝ (nhdsWithin x₀ s) (fun (x : E) ↦ ‖x - x₀‖ ^ n) f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 0 s x₀ f :=
  @_root_.Asymptotics.IsBigO.hasFDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h hx₀ hn

/-- `Asymptotics.IsBigO` implies `LSeriesSummable`, when `x < s.re` (Mathlib `LSeriesSummable_of_isBigO_rpow`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO.satLSeriesSummable {f : ℕ → ℂ} {x : ℝ} {s : ℂ} (hs : x < s.re)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO ℝ Filter.atTop (fun (n : ℕ) ↦ ↑n ^ (x - 1)) f) :
    OpenTheory.Assumptions.Generated.Task.SatLSeriesSummable s f :=
  @_root_.LSeriesSummable_of_isBigO_rpow _ _ _ hs h

/-- `Asymptotics.IsBigO` implies `Summable`, when `Summable g` (Mathlib `summable_of_isBigO_nat`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO.satSummable {E : Type u_1} [SeminormedAddCommGroup E] [CompleteSpace E] {f : ℕ → E} {g : ℕ → ℝ} (hg : Summable g)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO ℝ Filter.atTop g f) :
    OpenTheory.Assumptions.Generated.Task.SatSummable (SummationFilter.unconditional ℕ) f :=
  @_root_.summable_of_isBigO_nat _ _ _ _ _ hg h

/-- `Asymptotics.IsBigOTVS` implies `Asymptotics.IsBigO` (Mathlib `Asymptotics.IsBigOTVS.isBigO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOTVS.satAsymptoticsIsBigO {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : α → E} {g : α → F} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOTVS 𝕜 F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO F l g f :=
  @_root_.Asymptotics.IsBigOTVS.isBigO _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsBigOTVS` implies `Asymptotics.IsLittleOTVS`, when `g =o[𝕜; l] k` (Mathlib `Asymptotics.IsBigOTVS.trans_isLittleOTVS`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOTVS.satAsymptoticsIsLittleOTVS {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} {G : Type u_5} [NontriviallyNormedField 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G] {l : Filter α} {f : α → E} {g : α → F} {k : α → G} (hgk : g =o[𝕜; l] k)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOTVS 𝕜 F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleOTVS 𝕜 G l k f :=
  @_root_.Asymptotics.IsBigOTVS.trans_isLittleOTVS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hgk

/-- `Asymptotics.IsBigOWith` implies `Asymptotics.IsBigO` (Mathlib `Asymptotics.IsBigOWith.isBigO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOWith.satAsymptoticsIsBigO {α : Type u_1} {E : Type u_2} {F : Type u_3} [Norm E] [Norm F] {c : ℝ} {f : α → E} {g : α → F} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOWith F c l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO F l g f :=
  @_root_.Asymptotics.IsBigOWith.isBigO _ _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsBigOWith` implies `Asymptotics.IsLittleO`, when `g =o[l] k`, `0 < c` (Mathlib `Asymptotics.IsBigOWith.trans_isLittleO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOWith.satAsymptoticsIsLittleO {α : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4} [Norm E] [Norm F] [Norm G] {c : ℝ} {f : α → E} {g : α → F} {k : α → G} {l : Filter α} (hgk : g =o[l] k) (hc : 0 < c)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOWith F c l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO G l k f :=
  @_root_.Asymptotics.IsBigOWith.trans_isLittleO _ _ _ _ _ _ _ _ _ _ _ _ h hgk hc

/-- `Asymptotics.IsEquivalent` implies `AkraBazziRecurrence.GrowsPolynomially` (Mathlib `AkraBazziRecurrence.GrowsPolynomially.of_isEquivalent_const`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent.satAkraBazziRecurrenceGrowsPolynomially {f : ℝ → ℝ} {c : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent Filter.atTop (fun (x : ℝ) ↦ c) f) :
    OpenTheory.Assumptions.Generated.Task.SatAkraBazziRecurrenceGrowsPolynomially f :=
  @_root_.AkraBazziRecurrence.GrowsPolynomially.of_isEquivalent_const _ _ h

/-- `Asymptotics.IsEquivalent` implies `Asymptotics.IsBigO` (Mathlib `Asymptotics.IsEquivalent.isBigO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent.satAsymptoticsIsBigO {α : Type u_1} {β : Type u_2} [NormedAddCommGroup β] {u : α → β} {v : α → β} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent l v u) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO β l v u :=
  @_root_.Asymptotics.IsEquivalent.isBigO _ _ _ _ _ _ h

/-- `Asymptotics.IsEquivalent` implies `Asymptotics.IsLittleO`, when `g₁ =o[l] g₂` (Mathlib `Asymptotics.IsEquivalent.trans_isLittleO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent.satAsymptoticsIsLittleO {α : Type u_1} {β : Type u_2} {β₂ : Type u_3} [NormedAddCommGroup β] [Norm β₂] {l : Filter α} {f : α → β} {g₁ : α → β} {g₂ : α → β₂} (h₂ : g₁ =o[l] g₂)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent l g₁ f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO β₂ l g₂ f :=
  @_root_.Asymptotics.IsEquivalent.trans_isLittleO _ _ _ _ _ _ _ _ _ h h₂

/-- `Asymptotics.IsEquivalent` implies `Asymptotics.IsTheta` (Mathlib `Asymptotics.IsEquivalent.isTheta`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent.satAsymptoticsIsTheta {α : Type u_1} {β : Type u_2} [NormedAddCommGroup β] {u : α → β} {v : α → β} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent l v u) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsTheta β l v u :=
  @_root_.Asymptotics.IsEquivalent.isTheta _ _ _ _ _ _ h

/-- `Asymptotics.IsEquivalent` implies `Filter.Tendsto` (Mathlib `Asymptotics.IsEquivalent.tendsto_const`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent.satFilterTendsto {α : Type u_1} {β : Type u_2} [NormedAddCommGroup β] {u : α → β} {l : Filter α} {c : β}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent l (Function.const α c) u) :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto l (nhds c) u :=
  @_root_.Asymptotics.IsEquivalent.tendsto_const _ _ _ _ _ _ h

/-- `Asymptotics.IsEquivalent` implies `Summable`, when `Summable g` (Mathlib `summable_of_isEquivalent`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent.satSummable {ι : Type u_1} {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : ι → E} {g : ι → E} (hg : Summable g)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsEquivalent Filter.cofinite g f) :
    OpenTheory.Assumptions.Generated.Task.SatSummable (SummationFilter.unconditional ι) f :=
  @_root_.summable_of_isEquivalent _ _ _ _ _ _ _ hg h

/-- `Asymptotics.IsLittleO` implies `Asymptotics.IsBigO` (Mathlib `Asymptotics.IsLittleO.isBigO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO.satAsymptoticsIsBigO {α : Type u_1} {E : Type u_2} {F : Type u_3} [Norm E] [Norm F] {f : α → E} {g : α → F} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO F l g f :=
  @_root_.Asymptotics.IsLittleO.isBigO _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsLittleO` implies `Asymptotics.IsBigOWith` (Mathlib `Asymptotics.IsLittleO.isBigOWith`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO.satAsymptoticsIsBigOWith {α : Type u_1} {E : Type u_2} {F : Type u_3} [Norm E] [Norm F] {f : α → E} {g : α → F} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOWith F 1 l g f :=
  @_root_.Asymptotics.IsLittleO.isBigOWith _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsLittleO` implies `Asymptotics.IsLittleOTVS` (Mathlib `Asymptotics.IsLittleO.isLittleOTVS`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO.satAsymptoticsIsLittleOTVS {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : α → E} {g : α → F} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleOTVS 𝕜 F l g f :=
  @_root_.Asymptotics.IsLittleO.isLittleOTVS _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsLittleO` implies `Filter.Tendsto`, when `Filter.Tendsto g'' l (nhds 0)` (Mathlib `Asymptotics.IsLittleO.trans_tendsto`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO.satFilterTendsto {α : Type u_1} {E'' : Type u_2} {F'' : Type u_3} [NormedAddCommGroup E''] [NormedAddCommGroup F''] {f'' : α → E''} {g'' : α → F''} {l : Filter α} (hg : Filter.Tendsto g'' l (nhds 0))
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO (F'') l (g'') f'') :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto l (nhds 0) f'' :=
  @_root_.Asymptotics.IsLittleO.trans_tendsto _ _ _ _ _ _ _ _ h hg

/-- `Asymptotics.IsLittleOTVS` implies `Asymptotics.IsBigOTVS` (Mathlib `Asymptotics.IsLittleOTVS.isBigOTVS`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleOTVS.satAsymptoticsIsBigOTVS {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} [NontriviallyNormedField 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] {l : Filter α} {f : α → E} {g : α → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleOTVS 𝕜 F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOTVS 𝕜 F l g f :=
  @_root_.Asymptotics.IsLittleOTVS.isBigOTVS _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsLittleOTVS` implies `Asymptotics.IsLittleO` (Mathlib `Asymptotics.isLittleOTVS.isLittleO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleOTVS.satAsymptoticsIsLittleO {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : α → E} {g : α → F} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleOTVS 𝕜 F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO F l g f :=
  @_root_.Asymptotics.isLittleOTVS.isLittleO _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsTheta` implies `Asymptotics.IsBigO` (Mathlib `Asymptotics.IsTheta.isBigO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsTheta.satAsymptoticsIsBigO {α : Type u_1} {E : Type u_2} {F : Type u_3} {f : α → E} {g : α → F} {l : Filter α} [Norm E] [Norm F]
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsTheta F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO F l g f :=
  @_root_.Asymptotics.IsTheta.isBigO _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsTheta` implies `Asymptotics.IsLittleO`, when `g =o[l] k` (Mathlib `Asymptotics.IsTheta.trans_isLittleO`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsTheta.satAsymptoticsIsLittleO {α : Type u_1} {E : Type u_2} {G : Type u_3} {F' : Type u_4} [Norm E] [Norm G] [SeminormedAddCommGroup F'] {l : Filter α} {f : α → E} {g : α → F'} {k : α → G} (h₂ : g =o[l] k)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsTheta (F') l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleO G l k f :=
  @_root_.Asymptotics.IsTheta.trans_isLittleO _ _ _ _ _ _ _ _ _ _ _ h h₂

/-- `Asymptotics.IsTheta` implies `Asymptotics.IsThetaTVS` (Mathlib `Asymptotics.IsTheta.isThetaTVS`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsTheta.satAsymptoticsIsThetaTVS {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : α → E} {g : α → F} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsTheta F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsThetaTVS 𝕜 F l g f :=
  @_root_.Asymptotics.IsTheta.isThetaTVS _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsThetaTVS` implies `Asymptotics.IsBigOTVS` (Mathlib `Asymptotics.IsThetaTVS.isBigOTVS`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsThetaTVS.satAsymptoticsIsBigOTVS {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} [NontriviallyNormedField 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] {l : Filter α} {f : α → E} {g : α → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsThetaTVS 𝕜 F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigOTVS 𝕜 F l g f :=
  @_root_.Asymptotics.IsThetaTVS.isBigOTVS _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Asymptotics.IsThetaTVS` implies `Asymptotics.IsLittleOTVS`, when `g =o[𝕜; l] k` (Mathlib `Asymptotics.IsThetaTVS.trans_isLittleOTVS`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsThetaTVS.satAsymptoticsIsLittleOTVS {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} {G : Type u_5} [NontriviallyNormedField 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G] {l : Filter α} {f : α → E} {g : α → F} {k : α → G} (hgk : g =o[𝕜; l] k)
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsThetaTVS 𝕜 F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsLittleOTVS 𝕜 G l k f :=
  @_root_.Asymptotics.IsThetaTVS.trans_isLittleOTVS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hgk

/-- `Asymptotics.IsThetaTVS` implies `Asymptotics.IsTheta` (Mathlib `Asymptotics.IsThetaTVS.isTheta`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsThetaTVS.satAsymptoticsIsTheta {α : Type u_1} {𝕜 : Type u_2} {E : Type u_3} {F : Type u_4} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : α → E} {g : α → F} {l : Filter α}
    (h : OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsThetaTVS 𝕜 F l g f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsTheta F l g f :=
  @_root_.Asymptotics.IsThetaTVS.isTheta _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `BoxIntegral.HasIntegral` implies `BoxIntegral.Integrable` (Mathlib `BoxIntegral.HasIntegral.integrable`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatBoxIntegralHasIntegral.satBoxIntegralIntegrable {ι : Type u_1} {E : Type u_2} {F : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {I : BoxIntegral.Box ι} [Fintype ι] {l : BoxIntegral.IntegrationParams} {f : (ι → ℝ) → E} {vol : BoxIntegral.BoxAdditiveMap ι (E →L[ℝ] F) ⊤} {y : F}
    (h : OpenTheory.Assumptions.Generated.Task.SatBoxIntegralHasIntegral F I l vol y f) :
    OpenTheory.Assumptions.Generated.Task.SatBoxIntegralIntegrable F I l vol f :=
  @_root_.BoxIntegral.HasIntegral.integrable _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `BoxIntegral.Integrable` implies `BoxIntegral.HasIntegral` (Mathlib `BoxIntegral.Integrable.hasIntegral`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatBoxIntegralIntegrable.satBoxIntegralHasIntegral {ι : Type u_1} {E : Type u_2} {F : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {I : BoxIntegral.Box ι} [Fintype ι] {l : BoxIntegral.IntegrationParams} {f : (ι → ℝ) → E} {vol : BoxIntegral.BoxAdditiveMap ι (E →L[ℝ] F) ⊤}
    (h : OpenTheory.Assumptions.Generated.Task.SatBoxIntegralIntegrable F I l vol f) :
    OpenTheory.Assumptions.Generated.Task.SatBoxIntegralHasIntegral F I l vol (BoxIntegral.integral I l f vol) f :=
  @_root_.BoxIntegral.Integrable.hasIntegral _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `CPolynomialAt` implies `AnalyticAt` (Mathlib `CPolynomialAt.analyticAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt.satAnalyticAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f :=
  @_root_.CPolynomialAt.analyticAt _ _ _ _ _ _ _ _ _ _ h

/-- `CPolynomialAt` implies `AnalyticWithinAt` (Mathlib `CPolynomialAt.analyticWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt.satAnalyticWithinAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt 𝕜 s x f :=
  @_root_.CPolynomialAt.analyticWithinAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `CPolynomialAt` implies `ContDiffAt` (Mathlib `CPolynomialAt.contDiffAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt.satContDiffAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 n x f :=
  @_root_.CPolynomialAt.contDiffAt _ _ _ _ _ _ _ _ _ _ h _

/-- `CPolynomialAt` implies `ContinuousAt` (Mathlib `CPolynomialAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt.satContinuousAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.CPolynomialAt.continuousAt _ _ _ _ _ _ _ _ _ _ h

/-- `CPolynomialOn` implies `AnalyticOn` (Mathlib `CPolynomialOn.analyticOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn.satAnalyticOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 s f :=
  @_root_.CPolynomialOn.analyticOn _ _ _ _ _ _ _ _ _ _ h

/-- `CPolynomialOn` implies `AnalyticOnNhd` (Mathlib `CPolynomialOn.analyticOnNhd`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn.satAnalyticOnNhd {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 s f :=
  @_root_.CPolynomialOn.analyticOnNhd _ _ _ _ _ _ _ _ _ _ h

/-- `CPolynomialOn` implies `ContDiffOn` (Mathlib `CPolynomialOn.contDiffOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn.satContDiffOn {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 n s f :=
  @_root_.CPolynomialOn.contDiffOn _ _ _ _ _ _ _ _ _ _ h _

/-- `CPolynomialOn` implies `Continuous` (Mathlib `CPolynomialOn.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn.satContinuous {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn 𝕜 Set.univ f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  @_root_.CPolynomialOn.continuous _ _ _ _ _ _ _ _ _ h

/-- `CPolynomialOn` implies `ContinuousOn` (Mathlib `CPolynomialOn.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn.satContinuousOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn s f :=
  @_root_.CPolynomialOn.continuousOn _ _ _ _ _ _ _ _ _ _ h

/-- `Complex.CanonicalDecomp` implies `Filter.EventuallyEq` (Mathlib `Complex.CanonicalDecomp.eventuallyEq`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatComplexCanonicalDecomp.satFilterEventuallyEq {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {g : ℂ → E} {R : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatComplexCanonicalDecomp g R f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterEventuallyEq (Filter.codiscreteWithin (Metric.closedBall 0 R)) ((∏ᶠ (u : ℂ), Complex.canonicalFactor R u ^ (-(MeromorphicOn.divisor f (Metric.ball 0 R)) u)) • g) f :=
  @_root_.Complex.CanonicalDecomp.eventuallyEq _ _ _ _ _ _ h

/-- `Complex.CanonicalDecomp` implies `MeromorphicOn` (Mathlib `Complex.CanonicalDecomp.meromorphicOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatComplexCanonicalDecomp.satMeromorphicOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {g : ℂ → E} {R : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatComplexCanonicalDecomp g R f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicOn (Metric.closedBall 0 R) f :=
  @_root_.Complex.CanonicalDecomp.meromorphicOn _ _ _ _ _ _ h

/-- `Complex.ECanonicalDecomp` implies `Filter.EventuallyEq` (Mathlib `Complex.ECanonicalDecomp.eventuallyEq`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatComplexECanonicalDecomp.satFilterEventuallyEq {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {g : ℂ → E} {R : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatComplexECanonicalDecomp g R f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterEventuallyEq (Filter.codiscreteWithin (Metric.closedBall 0 R)) (((∏ᶠ (u : ℂ), Complex.canonicalFactor R u ^ (-(MeromorphicOn.divisor f (Metric.ball 0 R)) u)) * ∏ᶠ (v : ℂ), (fun (x : ℂ) ↦ x - v) ^ (MeromorphicOn.divisor f (Metric.sphere 0 R)) v) • g) f :=
  @_root_.Complex.ECanonicalDecomp.eventuallyEq _ _ _ _ _ _ h

/-- `Complex.ECanonicalDecomp` implies `MeromorphicOn` (Mathlib `Complex.ECanonicalDecomp.meromorphicOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatComplexECanonicalDecomp.satMeromorphicOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {g : ℂ → E} {R : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatComplexECanonicalDecomp g R f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicOn (Metric.closedBall 0 R) f :=
  @_root_.Complex.ECanonicalDecomp.meromorphicOn _ _ _ _ _ _ h

/-- `Complex.IsExactOn` implies `DifferentiableOn`, when `IsOpen U` (Mathlib `Complex.IsExactOn.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatComplexIsExactOn.satDifferentiableOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U)
    (h : OpenTheory.Assumptions.Generated.Task.SatComplexIsExactOn U f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn ℂ U f :=
  @_root_.Complex.IsExactOn.differentiableOn _ _ _ _ _ _ hU h

/-- `ConcaveOn` implies `ContinuousOn` (Mathlib `ConcaveOn.continuousOn_intrinsicInterior`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConcaveOn.satContinuousOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : E → ℝ} [FiniteDimensional ℝ E]
    (h : OpenTheory.Assumptions.Generated.Task.SatConcaveOn ℝ C f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn (intrinsicInterior ℝ C) f :=
  @_root_.ConcaveOn.continuousOn_intrinsicInterior _ _ _ _ _ _ h

/-- `ConcaveOn` implies `LocallyLipschitz` (Mathlib `ConcaveOn.locallyLipschitz`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConcaveOn.satLocallyLipschitz {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} [FiniteDimensional ℝ E]
    (h : OpenTheory.Assumptions.Generated.Task.SatConcaveOn ℝ Set.univ f) :
    OpenTheory.Assumptions.Generated.Task.SatLocallyLipschitz f :=
  @_root_.ConcaveOn.locallyLipschitz _ _ _ _ _ h

/-- `ConcaveOn` implies `LocallyLipschitzOn` (Mathlib `ConcaveOn.locallyLipschitzOn_interior`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConcaveOn.satLocallyLipschitzOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : E → ℝ} [FiniteDimensional ℝ E]
    (h : OpenTheory.Assumptions.Generated.Task.SatConcaveOn ℝ C f) :
    OpenTheory.Assumptions.Generated.Task.SatLocallyLipschitzOn (interior C) f :=
  @_root_.ConcaveOn.locallyLipschitzOn_interior _ _ _ _ _ _ h

/-- `ConcaveOn` implies `QuasiconcaveOn` (Mathlib `ConcaveOn.quasiconcaveOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConcaveOn.satQuasiconcaveOn {𝕜 : Type u_1} {E : Type u_2} {β : Type u_3} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [Module 𝕜 E] [Module 𝕜 β] [PosSMulMono 𝕜 β] {s : Set E} {f : E → β}
    (h : OpenTheory.Assumptions.Generated.Task.SatConcaveOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatQuasiconcaveOn 𝕜 s f :=
  @_root_.ConcaveOn.quasiconcaveOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Conformal` implies `ConformalAt` (Mathlib `Conformal.conformalAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConformal.satConformalAt {X : Type u_1} {Y : Type u_2} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ X] [NormedSpace ℝ Y] {f : X → Y} {x : X}
    (h : OpenTheory.Assumptions.Generated.Task.SatConformal f) :
    OpenTheory.Assumptions.Generated.Task.SatConformalAt x f :=
  @_root_.Conformal.conformalAt _ _ _ _ _ _ _ h _

/-- `Conformal` implies `Differentiable` (Mathlib `Conformal.differentiable`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConformal.satDifferentiable {X : Type u_1} {Y : Type u_2} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ X] [NormedSpace ℝ Y] {f : X → Y}
    (h : OpenTheory.Assumptions.Generated.Task.SatConformal f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiable ℝ f :=
  @_root_.Conformal.differentiable _ _ _ _ _ _ _ h

/-- `ConformalAt` implies `DifferentiableAt` (Mathlib `ConformalAt.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConformalAt.satDifferentiableAt {X : Type u_1} {Y : Type u_2} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ X] [NormedSpace ℝ Y] {f : X → Y} {x : X}
    (h : OpenTheory.Assumptions.Generated.Task.SatConformalAt x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt ℝ x f :=
  @_root_.ConformalAt.differentiableAt _ _ _ _ _ _ _ _ h

/-- `ContDiff` implies `AnalyticOnNhd` (Mathlib `ContDiff.analyticOnNhd`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satAnalyticOnNhd {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 ⊤ f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 s f :=
  @_root_.ContDiff.analyticOnNhd _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiff` implies `ContDiffAt` (Mathlib `ContDiff.contDiffAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satContDiffAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 n f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 n x f :=
  @_root_.ContDiff.contDiffAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiff` implies `ContDiffOn` (Mathlib `ContDiff.contDiffOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satContDiffOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 n f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 n s f :=
  @_root_.ContDiff.contDiffOn _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiff` implies `ContDiffWithinAt` (Mathlib `ContDiff.contDiffWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satContDiffWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 n f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 n s x f :=
  @_root_.ContDiff.contDiffWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiff` implies `ContMDiff` (Mathlib `ContDiff.contMDiff`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satContMDiff {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {E' : Type u_3} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {n : WithTop ℕ∞} {f : E → E'}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 n f) :
    OpenTheory.Assumptions.Generated.Task.SatContMDiff 𝕜 E E (modelWithCornersSelf 𝕜 E) (E') (E') (modelWithCornersSelf 𝕜 E') n f :=
  @_root_.ContDiff.contMDiff _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiff` implies `Continuous` (Mathlib `ContDiff.continuous_zero`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satContinuous {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 0 f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  @_root_.ContDiff.continuous_zero _ _ _ _ _ _ _ _ _ h

/-- `ContDiff` implies `Differentiable` (Mathlib `ContDiff.differentiable_one`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satDifferentiable {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 1 f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiable 𝕜 f :=
  @_root_.ContDiff.differentiable_one _ _ _ _ _ _ _ _ _ h

/-- `ContDiff` implies `HasFTaylorSeriesUpTo` (Mathlib `ContDiff.ftaylorSeries`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satHasFTaylorSeriesUpTo {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 n f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo 𝕜 n (ftaylorSeries 𝕜 f) f :=
  @_root_.ContDiff.ftaylorSeries _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiff` implies `HasStrictDerivAt`, when `n ≠ 0` (Mathlib `ContDiff.hasStrictDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satHasStrictDerivAt {n : WithTop ℕ∞} {𝕂 : Type u_1} [RCLike 𝕂] {F' : Type u_2} [NormedAddCommGroup F'] [NormedSpace 𝕂 F'] {f : 𝕂 → F'} {x : 𝕂} (hn : n ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕂 n f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictDerivAt (deriv f x) x f :=
  @_root_.ContDiff.hasStrictDerivAt _ _ _ _ _ _ _ _ h hn

/-- `ContDiff` implies `HasStrictFDerivAt`, when `n ≠ 0` (Mathlib `ContDiff.hasStrictFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satHasStrictFDerivAt {n : WithTop ℕ∞} {𝕂 : Type u_1} [RCLike 𝕂] {E' : Type u_2} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] {F' : Type u_3} [NormedAddCommGroup F'] [NormedSpace 𝕂 F'] {f : E' → F'} {x : E'} (hn : n ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕂 n f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕂 (fderiv 𝕂 f x) x f :=
  @_root_.ContDiff.hasStrictFDerivAt _ _ _ _ _ _ _ _ _ _ _ h hn

/-- `ContDiff` implies `LocallyLipschitz` (Mathlib `ContDiff.locallyLipschitz`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiff.satLocallyLipschitz {𝕂 : Type u_1} [RCLike 𝕂] {E' : Type u_2} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] {F' : Type u_3} [NormedAddCommGroup F'] [NormedSpace 𝕂 F'] {f : E' → F'}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕂 1 f) :
    OpenTheory.Assumptions.Generated.Task.SatLocallyLipschitz f :=
  @_root_.ContDiff.locallyLipschitz _ _ _ _ _ _ _ _ _ h

/-- `ContDiffAt` implies `AnalyticAt` (Mathlib `ContDiffAt.analyticAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satAnalyticAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 ⊤ x f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f :=
  @_root_.ContDiffAt.analyticAt _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffAt` implies `ContDiffPointwiseHolderAt`, when `↑k < n` (Mathlib `ContDiffAt.contDiffPointwiseHolderAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satContDiffPointwiseHolderAt {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F} {a : E} {n : WithTop ℕ∞} (hk : ↑k < n) {α : ↑unitInterval}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt ℝ n a f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffPointwiseHolderAt k α a f :=
  @_root_.ContDiffAt.contDiffPointwiseHolderAt _ _ _ _ _ _ _ _ _ _ h hk _

/-- `ContDiffAt` implies `ContDiffWithinAt` (Mathlib `ContDiffAt.contDiffWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satContDiffWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 n x f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 n s x f :=
  @_root_.ContDiffAt.contDiffWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffAt` implies `ContMDiffAt` (Mathlib `ContDiffAt.contMDiffAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satContMDiffAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {E' : Type u_3} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {n : WithTop ℕ∞} {f : E → E'} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 n x f) :
    OpenTheory.Assumptions.Generated.Task.SatContMDiffAt 𝕜 E E (modelWithCornersSelf 𝕜 E) (E') (E') (modelWithCornersSelf 𝕜 E') n x f :=
  @_root_.ContDiffAt.contMDiffAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffAt` implies `ContinuousAt` (Mathlib `ContDiffAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satContinuousAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 n x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.ContDiffAt.continuousAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffAt` implies `DifferentiableAt` (Mathlib `ContDiffAt.differentiableAt_one`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 1 x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.ContDiffAt.differentiableAt_one _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffAt` implies `HasStrictDerivAt`, when `n ≠ 0` (Mathlib `ContDiffAt.hasStrictDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satHasStrictDerivAt {n : WithTop ℕ∞} {𝕂 : Type u_1} [RCLike 𝕂] {F' : Type u_2} [NormedAddCommGroup F'] [NormedSpace 𝕂 F'] {f : 𝕂 → F'} {x : 𝕂} (hn : n ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕂 n x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictDerivAt (deriv f x) x f :=
  @_root_.ContDiffAt.hasStrictDerivAt _ _ _ _ _ _ _ _ h hn

/-- `ContDiffAt` implies `HasStrictFDerivAt`, when `n ≠ 0` (Mathlib `ContDiffAt.hasStrictFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satHasStrictFDerivAt {n : WithTop ℕ∞} {𝕂 : Type u_1} [RCLike 𝕂] {E' : Type u_2} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] {F' : Type u_3} [NormedAddCommGroup F'] [NormedSpace 𝕂 F'] {f : E' → F'} {x : E'} (hn : n ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕂 n x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕂 (fderiv 𝕂 f x) x f :=
  @_root_.ContDiffAt.hasStrictFDerivAt _ _ _ _ _ _ _ _ _ _ _ h hn

/-- `ContDiffAt` implies `InnerProductSpace.HarmonicAt` (Mathlib `ContDiffAt.harmonicAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satInnerProductSpaceHarmonicAt {F : Type u_1} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F} {x : ℂ}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt ℂ 2 x f) :
    OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicAt x f :=
  @_root_.ContDiffAt.harmonicAt _ _ _ _ _ h

/-- `ContDiffAt` implies `IsSymmSndFDerivAt` (Mathlib `ContDiffAt.isSymmSndFDerivAt_of_omega`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffAt.satIsSymmSndFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} {F : Type u_3} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 ⊤ x f) :
    OpenTheory.Assumptions.Generated.Task.SatIsSymmSndFDerivAt 𝕜 x f :=
  @_root_.ContDiffAt.isSymmSndFDerivAt_of_omega _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffOn` implies `AbsolutelyContinuousOnInterval` (Mathlib `ContDiffOn.absolutelyContinuousOnInterval`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffOn.satAbsolutelyContinuousOnInterval {a : ℝ} {b : ℝ} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffOn ℝ 1 (Set.uIcc a b) f) :
    OpenTheory.Assumptions.Generated.Task.SatAbsolutelyContinuousOnInterval a b f :=
  @_root_.ContDiffOn.absolutelyContinuousOnInterval _ _ _ _ _ _ h

/-- `ContDiffOn` implies `AnalyticOn` (Mathlib `ContDiffOn.analyticOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffOn.satAnalyticOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 ⊤ s f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 s f :=
  @_root_.ContDiffOn.analyticOn _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffOn` implies `ContDiffAt`, when `s ∈ nhds x` (Mathlib `ContDiffOn.contDiffAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffOn.satContDiffAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞} (hx : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 n s f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 n x f :=
  @_root_.ContDiffOn.contDiffAt _ _ _ _ _ _ _ _ _ _ _ _ h hx

/-- `ContDiffOn` implies `ContDiffWithinAt`, when `x ∈ s` (Mathlib `ContDiffOn.contDiffWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffOn.satContDiffWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞} (hx : x ∈ s)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 n s f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 n s x f :=
  @_root_.ContDiffOn.contDiffWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h hx

/-- `ContDiffOn` implies `ContMDiffOn` (Mathlib `ContDiffOn.contMDiffOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffOn.satContMDiffOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {E' : Type u_3} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {n : WithTop ℕ∞} {f : E → E'} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 n s f) :
    OpenTheory.Assumptions.Generated.Task.SatContMDiffOn 𝕜 E E (modelWithCornersSelf 𝕜 E) (E') (E') (modelWithCornersSelf 𝕜 E') n s f :=
  @_root_.ContDiffOn.contMDiffOn _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffOn` implies `ContinuousOn` (Mathlib `ContDiffOn.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffOn.satContinuousOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 n s f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn s f :=
  @_root_.ContDiffOn.continuousOn _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffOn` implies `DifferentiableOn` (Mathlib `ContDiffOn.differentiableOn_one`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffOn.satDifferentiableOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 1 s f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f :=
  @_root_.ContDiffOn.differentiableOn_one _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffOn` implies `HasFTaylorSeriesUpToOn`, when `UniqueDiffOn 𝕜 s` (Mathlib `ContDiffOn.ftaylorSeriesWithin`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffOn.satHasFTaylorSeriesUpToOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {n : WithTop ℕ∞} (hs : UniqueDiffOn 𝕜 s)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 n s f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 n (ftaylorSeriesWithin 𝕜 f s) s f :=
  @_root_.ContDiffOn.ftaylorSeriesWithin _ _ _ _ _ _ _ _ _ _ _ h hs

/-- `ContDiffOn` implies `LocallyLipschitzOn`, when `Convex ℝ s` (Mathlib `ContDiffOn.locallyLipschitzOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffOn.satLocallyLipschitzOn {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} (hs : Convex ℝ s)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffOn ℝ 1 s f) :
    OpenTheory.Assumptions.Generated.Task.SatLocallyLipschitzOn s f :=
  @_root_.ContDiffOn.locallyLipschitzOn _ _ _ _ _ _ _ _ hs h

/-- `ContDiffPointwiseHolderAt` implies `ContDiffAt` (Mathlib `ContDiffPointwiseHolderAt.contDiffAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffPointwiseHolderAt.satContDiffAt {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ↑unitInterval} {f : E → F} {a : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffPointwiseHolderAt k α a f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffAt ℝ ↑k a f :=
  @_root_.ContDiffPointwiseHolderAt.contDiffAt _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffPointwiseHolderAt` implies `ContinuousAt` (Mathlib `ContDiffPointwiseHolderAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffPointwiseHolderAt.satContinuousAt {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ↑unitInterval} {f : E → F} {a : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffPointwiseHolderAt k α a f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt a f :=
  @_root_.ContDiffPointwiseHolderAt.continuousAt _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffPointwiseHolderAt` implies `DifferentiableAt`, when `k ≠ 0` (Mathlib `ContDiffPointwiseHolderAt.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffPointwiseHolderAt.satDifferentiableAt {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ↑unitInterval} {f : E → F} {a : E} (hk : k ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffPointwiseHolderAt k α a f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt ℝ a f :=
  @_root_.ContDiffPointwiseHolderAt.differentiableAt _ _ _ _ _ _ _ _ _ _ h hk

/-- `ContDiffWithinAt` implies `AnalyticWithinAt` (Mathlib `ContDiffWithinAt.analyticWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt.satAnalyticWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 ⊤ s x f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt 𝕜 s x f :=
  @_root_.ContDiffWithinAt.analyticWithinAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffWithinAt` implies `ContDiffAt`, when `s ∈ nhds x` (Mathlib `ContDiffWithinAt.contDiffAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt.satContDiffAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞} (hx : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 n s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffAt 𝕜 n x f :=
  @_root_.ContDiffWithinAt.contDiffAt _ _ _ _ _ _ _ _ _ _ _ _ h hx

/-- `ContDiffWithinAt` implies `ContMDiffWithinAt` (Mathlib `ContDiffWithinAt.contMDiffWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt.satContMDiffWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {E' : Type u_3} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {n : WithTop ℕ∞} {f : E → E'} {s : Set E} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 n s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContMDiffWithinAt 𝕜 E E (modelWithCornersSelf 𝕜 E) (E') (E') (modelWithCornersSelf 𝕜 E') n s x f :=
  @_root_.ContDiffWithinAt.contMDiffWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffWithinAt` implies `ContinuousWithinAt` (Mathlib `ContDiffWithinAt.continuousWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt.satContinuousWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 n s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousWithinAt s x f :=
  @_root_.ContDiffWithinAt.continuousWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `ContDiffWithinAt` implies `DifferentiableWithinAt`, when `n ≠ 0` (Mathlib `ContDiffWithinAt.differentiableWithinAt'`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt.satDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 n s x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 (insert x s) x f :=
  @_root_.ContDiffWithinAt.differentiableWithinAt' _ _ _ _ _ _ _ _ _ _ _ _ h hn

/-- `ContDiffWithinAt` implies `IsSymmSndFDerivWithinAt`, when `UniqueDiffOn 𝕜 s`, `x ∈ s` (Mathlib `ContDiffWithinAt.isSymmSndFDerivWithinAt_of_omega`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt.satIsSymmSndFDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} {F : Type u_3} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s)
    (h : OpenTheory.Assumptions.Generated.Task.SatContDiffWithinAt 𝕜 ⊤ s x f) :
    OpenTheory.Assumptions.Generated.Task.SatIsSymmSndFDerivWithinAt 𝕜 s x f :=
  @_root_.ContDiffWithinAt.isSymmSndFDerivWithinAt_of_omega _ _ _ _ _ _ _ _ _ _ _ h hs hx

/-- `ConvexIndependent` implies `Function.Injective` (Mathlib `ConvexIndependent.injective`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConvexIndependent.satFunctionInjective {𝕜 : Type u_1} {E : Type u_2} {ι : Type u_3} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] {p : ι → E}
    (h : OpenTheory.Assumptions.Generated.Task.SatConvexIndependent 𝕜 p) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionInjective p :=
  @_root_.ConvexIndependent.injective _ _ _ _ _ _ _ _ h

/-- `ConvexOn` implies `ContinuousOn` (Mathlib `ConvexOn.continuousOn_interior`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConvexOn.satContinuousOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : E → ℝ} [FiniteDimensional ℝ E]
    (h : OpenTheory.Assumptions.Generated.Task.SatConvexOn ℝ C f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn (interior C) f :=
  @_root_.ConvexOn.continuousOn_interior _ _ _ _ _ _ h

/-- `ConvexOn` implies `DifferentiableWithinAt`, when `x ∈ interior S` (Mathlib `ConvexOn.differentiableWithinAt_Iio_of_mem_interior`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConvexOn.satDifferentiableWithinAt {S : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hxs : x ∈ interior S)
    (h : OpenTheory.Assumptions.Generated.Task.SatConvexOn ℝ S f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt ℝ (Set.Iio x) x f :=
  @_root_.ConvexOn.differentiableWithinAt_Iio_of_mem_interior _ _ _ h hxs

/-- `ConvexOn` implies `HasDerivWithinAt`, when `x ∈ interior S` (Mathlib `ConvexOn.hasDerivWithinAt_rightDeriv_of_mem_interior`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConvexOn.satHasDerivWithinAt {S : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hxs : x ∈ interior S)
    (h : OpenTheory.Assumptions.Generated.Task.SatConvexOn ℝ S f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt (derivWithin f (Set.Ioi x) x) (Set.Ioi x) x f :=
  @_root_.ConvexOn.hasDerivWithinAt_rightDeriv_of_mem_interior _ _ _ h hxs

/-- `ConvexOn` implies `LocallyLipschitz` (Mathlib `ConvexOn.locallyLipschitz`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConvexOn.satLocallyLipschitz {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} [FiniteDimensional ℝ E]
    (h : OpenTheory.Assumptions.Generated.Task.SatConvexOn ℝ Set.univ f) :
    OpenTheory.Assumptions.Generated.Task.SatLocallyLipschitz f :=
  @_root_.ConvexOn.locallyLipschitz _ _ _ _ _ h

/-- `ConvexOn` implies `LocallyLipschitzOn` (Mathlib `ConvexOn.locallyLipschitzOn_intrinsicInterior`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConvexOn.satLocallyLipschitzOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : E → ℝ} [FiniteDimensional ℝ E]
    (h : OpenTheory.Assumptions.Generated.Task.SatConvexOn ℝ C f) :
    OpenTheory.Assumptions.Generated.Task.SatLocallyLipschitzOn (intrinsicInterior ℝ C) f :=
  @_root_.ConvexOn.locallyLipschitzOn_intrinsicInterior _ _ _ _ _ _ h

/-- `ConvexOn` implies `QuasiconvexOn` (Mathlib `ConvexOn.quasiconvexOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatConvexOn.satQuasiconvexOn {𝕜 : Type u_1} {E : Type u_2} {β : Type u_3} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [Module 𝕜 E] [Module 𝕜 β] [PosSMulMono 𝕜 β] {s : Set E} {f : E → β}
    (h : OpenTheory.Assumptions.Generated.Task.SatConvexOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatQuasiconvexOn 𝕜 s f :=
  @_root_.ConvexOn.quasiconvexOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `DiffContOnCl` implies `ContinuousOn` (Mathlib `DiffContOnCl.continuousOn_ball`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl.satContinuousOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : E → F} [NormedSpace ℝ E] {x : E} {r : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl 𝕜 (Metric.ball x r) f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn (Metric.closedBall x r) f :=
  @_root_.DiffContOnCl.continuousOn_ball _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `DiffContOnCl` implies `DifferentiableAt`, when `s ∈ nhds x` (Mathlib `DiffContOnCl.differentiableAt'`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl.satDifferentiableAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : E → F} {s : Set E} {x : E} (hx : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.DiffContOnCl.differentiableAt' _ _ _ _ _ _ _ _ _ _ _ h hx

/-- `DiffContOnCl` implies `DifferentiableOn` (Mathlib `DiffContOnCl.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl.satDifferentiableOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f :=
  @_root_.DiffContOnCl.differentiableOn _ _ _ _ _ _ _ _ _ _ h

/-- `DiffContOnCl` implies `HasFPowerSeriesOnBall`, when `0 < R` (Mathlib `DiffContOnCl.hasFPowerSeriesOnBall`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl.satHasFPowerSeriesOnBall {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {R : NNReal} {c : ℂ} {f : ℂ → E} (hR : 0 < R)
    (h : OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl ℂ (Metric.ball c ↑R) f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall ℂ (cauchyPowerSeries f c ↑R) c ↑R f :=
  @_root_.DiffContOnCl.hasFPowerSeriesOnBall _ _ _ _ _ _ _ h hR

/-- `Differentiable` implies `AnalyticAt` (Mathlib `Differentiable.analyticAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiable.satAnalyticAt {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {z : ℂ}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiable ℂ f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticAt ℂ z f :=
  @_root_.Differentiable.analyticAt _ _ _ _ _ h _

/-- `Differentiable` implies `Complex.IsExactOn` (Mathlib `Differentiable.isExactOn_univ`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiable.satComplexIsExactOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} [CompleteSpace E]
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiable ℂ f) :
    OpenTheory.Assumptions.Generated.Task.SatComplexIsExactOn Set.univ f :=
  @_root_.Differentiable.isExactOn_univ _ _ _ _ _ h

/-- `Differentiable` implies `ContDiff` (Mathlib `Differentiable.contDiff`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiable.satContDiff {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiable ℂ f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiff ℂ n f :=
  @_root_.Differentiable.contDiff _ _ _ _ _ h _

/-- `Differentiable` implies `Continuous` (Mathlib `Differentiable.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiable.satContinuous {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiable 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  @_root_.Differentiable.continuous _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Differentiable` implies `DiffContOnCl` (Mathlib `Differentiable.diffContOnCl`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiable.satDiffContOnCl {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiable 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl 𝕜 s f :=
  @_root_.Differentiable.diffContOnCl _ _ _ _ _ _ _ _ _ _ h

/-- `Differentiable` implies `DifferentiableAt` (Mathlib `Differentiable.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiable.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiable 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.Differentiable.differentiableAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Differentiable` implies `DifferentiableOn` (Mathlib `Differentiable.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiable.satDifferentiableOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiable 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f :=
  @_root_.Differentiable.differentiableOn _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Differentiable` implies `HasFPowerSeriesOnBall`, when `0 < R` (Mathlib `Differentiable.hasFPowerSeriesOnBall`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiable.satHasFPowerSeriesOnBall {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {z : ℂ} {R : NNReal} (hR : 0 < R)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiable ℂ f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall ℂ (cauchyPowerSeries f z ↑R) z ⊤ f :=
  @_root_.Differentiable.hasFPowerSeriesOnBall _ _ _ _ _ h _ _ hR

/-- `Differentiable` implies `MDifferentiable` (Mathlib `Differentiable.mdifferentiable`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiable.satMDifferentiable {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {E' : Type u_3} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {f : E → E'}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiable 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatMDifferentiable 𝕜 E E (modelWithCornersSelf 𝕜 E) (E') (E') (modelWithCornersSelf 𝕜 E') f :=
  @_root_.Differentiable.mdifferentiable _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableAt` implies `ContinuousAt` (Mathlib `DifferentiableAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt.satContinuousAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E} [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.DifferentiableAt.continuousAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableAt` implies `DifferentiableWithinAt` (Mathlib `DifferentiableAt.differentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt.satDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f :=
  @_root_.DifferentiableAt.differentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableAt` implies `HasDerivAt` (Mathlib `DifferentiableAt.hasDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt.satHasDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (deriv f x) x f :=
  @_root_.DifferentiableAt.hasDerivAt _ _ _ _ _ _ _ h

/-- `DifferentiableAt` implies `HasFDerivAt` (Mathlib `DifferentiableAt.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt.satHasFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (fderiv 𝕜 f x) x f :=
  @_root_.DifferentiableAt.hasFDerivAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableAt` implies `HasGradientAt` (Mathlib `DifferentiableAt.hasGradientAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt.satHasGradientAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {x : F}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasGradientAt (gradient f x) x f :=
  @_root_.DifferentiableAt.hasGradientAt _ _ _ _ _ _ _ _ h

/-- `DifferentiableAt` implies `LineDifferentiableAt` (Mathlib `DifferentiableAt.lineDifferentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt.satLineDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → F} {x : E} {v : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableAt 𝕜 x v f :=
  @_root_.DifferentiableAt.lineDifferentiableAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableAt` implies `MDifferentiableAt` (Mathlib `DifferentiableAt.mdifferentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt.satMDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {E' : Type u_3} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {f : E → E'} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f) :
    OpenTheory.Assumptions.Generated.Task.SatMDifferentiableAt 𝕜 E E (modelWithCornersSelf 𝕜 E) (E') (E') (modelWithCornersSelf 𝕜 E') x f :=
  @_root_.DifferentiableAt.mdifferentiableAt _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableOn` implies `AnalyticAt`, when `s ∈ nhds z` (Mathlib `DifferentiableOn.analyticAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satAnalyticAt {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {s : Set ℂ} {f : ℂ → E} {z : ℂ} (hz : s ∈ nhds z)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn ℂ s f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticAt ℂ z f :=
  @_root_.DifferentiableOn.analyticAt _ _ _ _ _ _ _ h hz

/-- `DifferentiableOn` implies `AnalyticOn`, when `IsOpen s` (Mathlib `DifferentiableOn.analyticOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satAnalyticOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {s : Set ℂ} {f : ℂ → E} (hs : IsOpen s)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn ℂ s f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOn ℂ s f :=
  @_root_.DifferentiableOn.analyticOn _ _ _ _ _ _ h hs

/-- `DifferentiableOn` implies `AnalyticOnNhd`, when `IsOpen s` (Mathlib `DifferentiableOn.analyticOnNhd`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satAnalyticOnNhd {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {s : Set ℂ} {f : ℂ → E} (hs : IsOpen s)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn ℂ s f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd ℂ s f :=
  @_root_.DifferentiableOn.analyticOnNhd _ _ _ _ _ _ h hs

/-- `DifferentiableOn` implies `Complex.IsConservativeOn` (Mathlib `DifferentiableOn.isConservativeOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satComplexIsConservativeOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {U : Set ℂ}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn ℂ U f) :
    OpenTheory.Assumptions.Generated.Task.SatComplexIsConservativeOn U f :=
  @_root_.DifferentiableOn.isConservativeOn _ _ _ _ _ h

/-- `DifferentiableOn` implies `Complex.IsExactOn` (Mathlib `DifferentiableOn.isExactOn_ball`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satComplexIsExactOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ℂ} {r : ℝ} {f : ℂ → E} [CompleteSpace E]
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn ℂ (Metric.ball c r) f) :
    OpenTheory.Assumptions.Generated.Task.SatComplexIsExactOn (Metric.ball c r) f :=
  @_root_.DifferentiableOn.isExactOn_ball _ _ _ _ _ _ _ h

/-- `DifferentiableOn` implies `ContDiffOn`, when `IsOpen s` (Mathlib `DifferentiableOn.contDiffOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satContDiffOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {s : Set ℂ} {f : ℂ → E} {n : WithTop ℕ∞} (hs : IsOpen s)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn ℂ s f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffOn ℂ n s f :=
  @_root_.DifferentiableOn.contDiffOn _ _ _ _ _ _ _ h hs

/-- `DifferentiableOn` implies `ContinuousOn` (Mathlib `DifferentiableOn.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satContinuousOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {s : Set E} [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn s f :=
  @_root_.DifferentiableOn.continuousOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableOn` implies `DiffContOnCl` (Mathlib `DifferentiableOn.diffContOnCl`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satDiffContOnCl {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 (closure s) f) :
    OpenTheory.Assumptions.Generated.Task.SatDiffContOnCl 𝕜 s f :=
  @_root_.DifferentiableOn.diffContOnCl _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableOn` implies `DifferentiableAt`, when `s ∈ nhds x` (Mathlib `DifferentiableOn.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E} {s : Set E} (hs : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.DifferentiableOn.differentiableAt _ _ _ _ _ _ _ _ _ _ _ _ _ h hs

/-- `DifferentiableOn` implies `HasDerivAt`, when `s ∈ nhds x` (Mathlib `DifferentiableOn.hasDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satHasDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {x : 𝕜} {s : Set 𝕜} (hs : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (deriv f x) x f :=
  @_root_.DifferentiableOn.hasDerivAt _ _ _ _ _ _ _ _ h hs

/-- `DifferentiableOn` implies `HasFDerivAt`, when `s ∈ nhds x` (Mathlib `DifferentiableOn.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satHasFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E} {s : Set E} (hs : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (fderiv 𝕜 f x) x f :=
  @_root_.DifferentiableOn.hasFDerivAt _ _ _ _ _ _ _ _ _ _ _ _ _ h hs

/-- `DifferentiableOn` implies `HasFPowerSeriesOnBall`, when `0 < R` (Mathlib `DifferentiableOn.hasFPowerSeriesOnBall`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satHasFPowerSeriesOnBall {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {R : NNReal} {c : ℂ} {f : ℂ → E} (hR : 0 < R)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn ℂ (Metric.closedBall c ↑R) f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall ℂ (cauchyPowerSeries f c ↑R) c ↑R f :=
  @_root_.DifferentiableOn.hasFPowerSeriesOnBall _ _ _ _ _ _ _ h hR

/-- `DifferentiableOn` implies `HasGradientAt`, when `s ∈ nhds x` (Mathlib `DifferentiableOn.hasGradientAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satHasGradientAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {x : F} {s : Set F} (hs : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatHasGradientAt (gradient f x) x f :=
  @_root_.DifferentiableOn.hasGradientAt _ _ _ _ _ _ _ _ _ h hs

/-- `DifferentiableOn` implies `MDifferentiableOn` (Mathlib `DifferentiableOn.mdifferentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn.satMDifferentiableOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {E' : Type u_3} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {f : E → E'} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatMDifferentiableOn 𝕜 E E (modelWithCornersSelf 𝕜 E) (E') (E') (modelWithCornersSelf 𝕜 E') s f :=
  @_root_.DifferentiableOn.mdifferentiableOn _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableWithinAt` implies `ContinuousWithinAt` (Mathlib `DifferentiableWithinAt.continuousWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt.satContinuousWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E} {s : Set E} [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousWithinAt s x f :=
  @_root_.DifferentiableWithinAt.continuousWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableWithinAt` implies `DifferentiableAt`, when `s ∈ nhds x` (Mathlib `DifferentiableWithinAt.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E} {s : Set E} (hs : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.DifferentiableWithinAt.differentiableAt _ _ _ _ _ _ _ _ _ _ _ _ _ h hs

/-- `DifferentiableWithinAt` implies `HasDerivWithinAt` (Mathlib `DifferentiableWithinAt.hasDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt.satHasDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {x : 𝕜} {s : Set 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt (derivWithin f s x) s x f :=
  @_root_.DifferentiableWithinAt.hasDerivWithinAt _ _ _ _ _ _ _ _ h

/-- `DifferentiableWithinAt` implies `HasFDerivWithinAt` (Mathlib `DifferentiableWithinAt.hasFDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt.satHasFDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 (fderivWithin 𝕜 f s x) s x f :=
  @_root_.DifferentiableWithinAt.hasFDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableWithinAt` implies `HasGradientWithinAt` (Mathlib `DifferentiableWithinAt.hasGradientWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt.satHasGradientWithinAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {x : F} {s : Set F}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasGradientWithinAt (gradientWithin f s x) s x f :=
  @_root_.DifferentiableWithinAt.hasGradientWithinAt _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableWithinAt` implies `LineDifferentiableWithinAt` (Mathlib `DifferentiableWithinAt.lineDifferentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt.satLineDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → F} {s : Set E} {x : E} {v : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableWithinAt 𝕜 s x v f :=
  @_root_.DifferentiableWithinAt.lineDifferentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `DifferentiableWithinAt` implies `MDifferentiableWithinAt` (Mathlib `DifferentiableWithinAt.mdifferentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt.satMDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {E' : Type u_3} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {f : E → E'} {s : Set E} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f) :
    OpenTheory.Assumptions.Generated.Task.SatMDifferentiableWithinAt 𝕜 E E (modelWithCornersSelf 𝕜 E) (E') (E') (modelWithCornersSelf 𝕜 E') s x f :=
  @_root_.DifferentiableWithinAt.mdifferentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `Function.IsRadial` implies `Function.Even` (Mathlib `Function.IsRadial.even`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatFunctionIsRadial.satFunctionEven {E : Type u_1} {F : Type u_2} [SeminormedAddGroup E] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatFunctionIsRadial f) :
    OpenTheory.Assumptions.Generated.Task.SatFunctionEven f :=
  @_root_.Function.IsRadial.even _ _ _ _ h

/-- `HasConstantSpeedOnWith` implies `LocallyBoundedVariationOn` (Mathlib `HasConstantSpeedOnWith.hasLocallyBoundedVariationOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasConstantSpeedOnWith.satLocallyBoundedVariationOn {E : Type u_1} [TopologicalSpace E] [WeakPseudoEMetricSpace E] {f : ℝ → E} {s : Set ℝ} {l : NNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasConstantSpeedOnWith s l f) :
    OpenTheory.Assumptions.Generated.Task.SatLocallyBoundedVariationOn s f :=
  @_root_.HasConstantSpeedOnWith.hasLocallyBoundedVariationOn _ _ _ _ _ _ h

/-- `HasDerivAt` implies `ContinuousAt` (Mathlib `HasDerivAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAt.satContinuousAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.HasDerivAt.continuousAt _ _ _ _ _ _ _ _ h

/-- `HasDerivAt` implies `DifferentiableAt` (Mathlib `HasDerivAt.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAt.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.HasDerivAt.differentiableAt _ _ _ _ _ _ _ _ h

/-- `HasDerivAt` implies `Filter.Tendsto`, when `f' ≠ 0` (Mathlib `HasDerivAt.tendsto_nhdsNE`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAt.satFilterTendsto {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} (hf' : f' ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto (nhdsWithin x {x}ᶜ) (nhdsWithin (f x) {f x}ᶜ) f :=
  @_root_.HasDerivAt.tendsto_nhdsNE _ _ _ _ _ _ _ _ h hf'

/-- `HasDerivAt` implies `HasDerivAtFilter`, when `L ≤ nhds x ×ˢ pure x` (Mathlib `HasDerivAt.hasDerivAtFilter`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAt.satHasDerivAtFilter {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} {L : Filter (𝕜 × 𝕜)} (hL : L ≤ nhds x ×ˢ pure x)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAtFilter (f') L f :=
  @_root_.HasDerivAt.hasDerivAtFilter _ _ _ _ _ _ _ _ _ h hL

/-- `HasDerivAt` implies `HasDerivWithinAt` (Mathlib `HasDerivAt.hasDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAt.satHasDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} {s : Set 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt (f') s x f :=
  @_root_.HasDerivAt.hasDerivWithinAt _ _ _ _ _ _ _ _ _ h

/-- `HasDerivAt` implies `HasFDerivAt` (Mathlib `HasDerivAt.complexToReal_fderiv'`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAt.satHasFDerivAt {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {x : ℂ} {f' : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt ℝ (Complex.reCLM.smulRight f' + Complex.I • Complex.imCLM.smulRight f') x f :=
  @_root_.HasDerivAt.complexToReal_fderiv' _ _ _ _ _ _ h

/-- `HasDerivAt` implies `HasGradientAt` (Mathlib `HasDerivAt.hasGradientAt'`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAt.satHasGradientAt {g : ℝ → ℝ} {g' : ℝ} {u : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (g') u g) :
    OpenTheory.Assumptions.Generated.Task.SatHasGradientAt (g') u g :=
  @_root_.HasDerivAt.hasGradientAt' _ _ _ h

/-- `HasDerivAtFilter` implies `Filter.Tendsto`, when `L ≤ nhds x` (Mathlib `HasDerivAtFilter.tendsto_nhds`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAtFilter.satFilterTendsto {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} {L : Filter 𝕜} (hL : L ≤ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAtFilter (f') (L ×ˢ pure x) f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto L (nhds (f x)) f :=
  @_root_.HasDerivAtFilter.tendsto_nhds _ _ _ _ _ _ _ _ _ hL h

/-- `HasDerivAtFilter` implies `HasFDerivAtFilter` (Mathlib `HasDerivAtFilter.hasFDerivAtFilter`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAtFilter.satHasFDerivAtFilter {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : 𝕜 → F} {f' : F} {L : Filter (𝕜 × 𝕜)} [ContinuousSMul 𝕜 F]
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAtFilter (f') L f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAtFilter 𝕜 (ContinuousLinearMap.toSpanSingleton 𝕜 f') L f :=
  @_root_.HasDerivAtFilter.hasFDerivAtFilter _ _ _ _ _ _ _ _ _ _ h

/-- `HasDerivAtFilter` implies `HasGradientAtFilter` (Mathlib `HasDerivAtFilter.hasGradientAtFilter'`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivAtFilter.satHasGradientAtFilter {g : ℝ → ℝ} {g' : ℝ} {u : ℝ} {L' : Filter ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivAtFilter (g') (L' ×ˢ pure u) g) :
    OpenTheory.Assumptions.Generated.Task.SatHasGradientAtFilter (g') u (L') g :=
  @_root_.HasDerivAtFilter.hasGradientAtFilter' _ _ _ _ h

/-- `HasDerivWithinAt` implies `ContinuousWithinAt` (Mathlib `HasDerivWithinAt.continuousWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt.satContinuousWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} {s : Set 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousWithinAt s x f :=
  @_root_.HasDerivWithinAt.continuousWithinAt _ _ _ _ _ _ _ _ _ h

/-- `HasDerivWithinAt` implies `DifferentiableWithinAt` (Mathlib `HasDerivWithinAt.differentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt.satDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} {s : Set 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f :=
  @_root_.HasDerivWithinAt.differentiableWithinAt _ _ _ _ _ _ _ _ _ h

/-- `HasDerivWithinAt` implies `Filter.Tendsto`, when `f' ≠ 0` (Mathlib `HasDerivWithinAt.tendsto_nhdsWithin_nhdsNE`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt.satFilterTendsto {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {s : Set 𝕜} {x : 𝕜} (hf' : f' ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto (nhdsWithin x (s \ {x})) (nhdsWithin (f x) {f x}ᶜ) f :=
  @_root_.HasDerivWithinAt.tendsto_nhdsWithin_nhdsNE _ _ _ _ _ _ _ _ _ h hf'

/-- `HasDerivWithinAt` implies `HasDerivAt`, when `s ∈ nhds x` (Mathlib `HasDerivWithinAt.hasDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt.satHasDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜} {s : Set 𝕜} (hs : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (f') x f :=
  @_root_.HasDerivWithinAt.hasDerivAt _ _ _ _ _ _ _ _ _ h hs

/-- `HasDerivWithinAt` implies `HasFDerivWithinAt` (Mathlib `HasDerivWithinAt.complexToReal_fderiv`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt.satHasFDerivWithinAt {f : ℂ → ℂ} {s : Set ℂ} {f' : ℂ} {x : ℂ}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt ℝ (f' • 1) s x f :=
  @_root_.HasDerivWithinAt.complexToReal_fderiv _ _ _ _ h

/-- `HasFDerivAt` implies `ContinuousAt` (Mathlib `HasFDerivAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt.satContinuousAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E} [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.HasFDerivAt.continuousAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivAt` implies `DifferentiableAt` (Mathlib `HasFDerivAt.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.HasFDerivAt.differentiableAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivAt` implies `Filter.Tendsto`, when `∃ (C : NNReal), AntilipschitzWith C ⇑f'` (Mathlib `HasFDerivAt.tendsto_nhdsNE`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt.satFilterTendsto {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {x : E} (hf' : ∃ (C : NNReal), AntilipschitzWith C ⇑f')
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto (nhdsWithin x {x}ᶜ) (nhdsWithin (f x) {f x}ᶜ) f :=
  @_root_.HasFDerivAt.tendsto_nhdsNE _ _ _ _ _ _ _ _ _ _ _ h hf'

/-- `HasFDerivAt` implies `HasDerivAt` (Mathlib `HasFDerivAt.hasDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt.satHasDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : 𝕜 → F} {x : 𝕜} [ContinuousSMul 𝕜 F] {f' : 𝕜 →L[𝕜] F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (f' 1) x f :=
  @_root_.HasFDerivAt.hasDerivAt _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivAt` implies `HasFDerivAtFilter`, when `L ≤ nhds x ×ˢ pure x` (Mathlib `HasFDerivAt.hasFDerivAtFilter`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt.satHasFDerivAtFilter {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E} {L : Filter (E × E)} (hL : L ≤ nhds x ×ˢ pure x)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAtFilter 𝕜 (f') L f :=
  @_root_.HasFDerivAt.hasFDerivAtFilter _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hL

/-- `HasFDerivAt` implies `HasFDerivWithinAt` (Mathlib `HasFDerivAt.hasFDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt.satHasFDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 (f') s x f :=
  @_root_.HasFDerivAt.hasFDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivAt` implies `HasGradientAt` (Mathlib `HasFDerivAt.hasGradientAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt.satHasGradientAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {x : F} {frechet : StrongDual 𝕜 F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 frechet x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasGradientAt ((InnerProductSpace.toDual 𝕜 F).symm frechet) x f :=
  @_root_.HasFDerivAt.hasGradientAt _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivAt` implies `HasLineDerivAt` (Mathlib `HasFDerivAt.hasLineDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt.satHasLineDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → F} {x : E} {L : E →L[𝕜] F} {v : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 L x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasLineDerivAt 𝕜 (L v) x v f :=
  @_root_.HasFDerivAt.hasLineDerivAt _ _ _ _ _ _ _ _ _ _ _ h _

/-- `HasFDerivAtFilter` implies `Filter.Tendsto`, when `L ≤ nhds x` (Mathlib `HasFDerivAtFilter.tendsto_nhds`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAtFilter.satFilterTendsto {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E} [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F] {L : Filter E} (hL : L ≤ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAtFilter 𝕜 (f') (L ×ˢ pure x) f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto L (nhds (f x)) f :=
  @_root_.HasFDerivAtFilter.tendsto_nhds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL h

/-- `HasFDerivAtFilter` implies `HasDerivAtFilter` (Mathlib `HasFDerivAtFilter.hasDerivAtFilter`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivAtFilter.satHasDerivAtFilter {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : 𝕜 → F} {L : Filter (𝕜 × 𝕜)} [ContinuousSMul 𝕜 F] {f' : 𝕜 →L[𝕜] F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivAtFilter 𝕜 (f') L f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAtFilter (f' 1) L f :=
  @_root_.HasFDerivAtFilter.hasDerivAtFilter _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivWithinAt` implies `ContinuousWithinAt` (Mathlib `HasFDerivWithinAt.continuousWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt.satContinuousWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E} {s : Set E} [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousWithinAt s x f :=
  @_root_.HasFDerivWithinAt.continuousWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivWithinAt` implies `DifferentiableWithinAt` (Mathlib `HasFDerivWithinAt.differentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt.satDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f :=
  @_root_.HasFDerivWithinAt.differentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivWithinAt` implies `Filter.Tendsto`, when `∃ (C : NNReal), AntilipschitzWith C ⇑f'` (Mathlib `HasFDerivWithinAt.tendsto_nhdsWithin_nhdsNE`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt.satFilterTendsto {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {x : E} {s : Set E} (hf' : ∃ (C : NNReal), AntilipschitzWith C ⇑f')
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto (nhdsWithin x (s \ {x})) (nhdsWithin (f x) {f x}ᶜ) f :=
  @_root_.HasFDerivWithinAt.tendsto_nhdsWithin_nhdsNE _ _ _ _ _ _ _ _ _ _ _ _ h hf'

/-- `HasFDerivWithinAt` implies `HasDerivWithinAt` (Mathlib `HasFDerivWithinAt.hasDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt.satHasDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : 𝕜 → F} {x : 𝕜} {s : Set 𝕜} [ContinuousSMul 𝕜 F] {f' : 𝕜 →L[𝕜] F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivWithinAt (f' 1) s x f :=
  @_root_.HasFDerivWithinAt.hasDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivWithinAt` implies `HasFDerivAt` (Mathlib `HasFDerivWithinAt.hasFDerivAt_of_univ`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt.satHasFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 (f') Set.univ x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (f') x f :=
  @_root_.HasFDerivWithinAt.hasFDerivAt_of_univ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivWithinAt` implies `HasGradientWithinAt` (Mathlib `HasFDerivWithinAt.hasGradientWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt.satHasGradientWithinAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {x : F} {frechet : StrongDual 𝕜 F} {s : Set F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 frechet s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasGradientWithinAt ((InnerProductSpace.toDual 𝕜 F).symm frechet) s x f :=
  @_root_.HasFDerivWithinAt.hasGradientWithinAt _ _ _ _ _ _ _ _ _ _ h

/-- `HasFDerivWithinAt` implies `HasLineDerivWithinAt` (Mathlib `HasFDerivWithinAt.hasLineDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt.satHasLineDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → F} {s : Set E} {x : E} {L : E →L[𝕜] F} {v : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 L s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasLineDerivWithinAt 𝕜 (L v) s x v f :=
  @_root_.HasFDerivWithinAt.hasLineDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h _

/-- `HasFPowerSeriesAt` implies `AnalyticAt` (Mathlib `HasFPowerSeriesAt.analyticAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt.satAnalyticAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f :=
  @_root_.HasFPowerSeriesAt.analyticAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesAt` implies `ContinuousAt` (Mathlib `HasFPowerSeriesAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt.satContinuousAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.HasFPowerSeriesAt.continuousAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesAt` implies `DifferentiableAt` (Mathlib `HasFPowerSeriesAt.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt.satDifferentiableAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.HasFPowerSeriesAt.differentiableAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesAt` implies `HasDerivAt` (Mathlib `HasFPowerSeriesAt.hasDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt.satHasDerivAt {𝕜 : Type u_2} [NontriviallyNormedField 𝕜] {F : Type u_1} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 𝕜 F} {f : 𝕜 → F} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAt ((p 1) fun (x : Fin 1) ↦ 1) x f :=
  @_root_.HasFPowerSeriesAt.hasDerivAt _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesAt` implies `HasFDerivAt` (Mathlib `HasFPowerSeriesAt.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt.satHasFDerivAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p 1)) x f :=
  @_root_.HasFPowerSeriesAt.hasFDerivAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesAt` implies `HasFPowerSeriesWithinAt` (Mathlib `HasFPowerSeriesAt.hasFPowerSeriesWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt.satHasFPowerSeriesWithinAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt 𝕜 p s x f :=
  @_root_.HasFPowerSeriesAt.hasFPowerSeriesWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesAt` implies `HasStrictDerivAt` (Mathlib `HasFPowerSeriesAt.hasStrictDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt.satHasStrictDerivAt {𝕜 : Type u_2} [NontriviallyNormedField 𝕜] {F : Type u_1} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 𝕜 F} {f : 𝕜 → F} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictDerivAt ((p 1) fun (x : Fin 1) ↦ 1) x f :=
  @_root_.HasFPowerSeriesAt.hasStrictDerivAt _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesAt` implies `HasStrictFDerivAt` (Mathlib `HasFPowerSeriesAt.hasStrictFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt.satHasStrictFDerivAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p 1)) x f :=
  @_root_.HasFPowerSeriesAt.hasStrictFDerivAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesOnBall` implies `AnalyticAt` (Mathlib `HasFPowerSeriesOnBall.analyticAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall.satAnalyticAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall 𝕜 p x r f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticAt 𝕜 x f :=
  @_root_.HasFPowerSeriesOnBall.analyticAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesOnBall` implies `AnalyticOnNhd` (Mathlib `HasFPowerSeriesOnBall.analyticOnNhd`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall.satAnalyticOnNhd {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall 𝕜 p x r f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOnNhd 𝕜 (Metric.eball x r) f :=
  @_root_.HasFPowerSeriesOnBall.analyticOnNhd _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesOnBall` implies `ContinuousOn` (Mathlib `HasFPowerSeriesOnBall.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall.satContinuousOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall 𝕜 p x r f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn (Metric.eball x r) f :=
  @_root_.HasFPowerSeriesOnBall.continuousOn _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesOnBall` implies `DifferentiableOn` (Mathlib `HasFPowerSeriesOnBall.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall.satDifferentiableOn {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {r : ENNReal} {f : E → F} {x : E} [CompleteSpace F]
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall 𝕜 p x r f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 (Metric.eball x r) f :=
  @_root_.HasFPowerSeriesOnBall.differentiableOn _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesOnBall` implies `HasFDerivAt`, when `↑‖y‖₊ < r` (Mathlib `HasFPowerSeriesOnBall.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall.satHasFDerivAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {r : ENNReal} {f : E → F} {x : E} [CompleteSpace F] {y : E} (hy : ↑‖y‖₊ < r)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall 𝕜 p x r f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p.changeOrigin y 1)) (x + y) f :=
  @_root_.HasFPowerSeriesOnBall.hasFDerivAt _ _ _ _ _ _ _ _ _ _ _ _ _ h _ hy

/-- `HasFPowerSeriesOnBall` implies `HasFPowerSeriesAt` (Mathlib `HasFPowerSeriesOnBall.hasFPowerSeriesAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall.satHasFPowerSeriesAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall 𝕜 p x r f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f :=
  @_root_.HasFPowerSeriesOnBall.hasFPowerSeriesAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesOnBall` implies `HasFPowerSeriesWithinOnBall` (Mathlib `HasFPowerSeriesOnBall.hasFPowerSeriesWithinOnBall`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall.satHasFPowerSeriesWithinOnBall {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall 𝕜 p x r f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall 𝕜 p s x r f :=
  @_root_.HasFPowerSeriesOnBall.hasFPowerSeriesWithinOnBall _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesOnBall` implies `Set.EqOn`, when `HasFPowerSeriesOnBall g p x r` (Mathlib `HasFPowerSeriesOnBall.unique`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall.satSetEqOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {g : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {r : ENNReal} (hg : HasFPowerSeriesOnBall g p x r)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall 𝕜 p x r f) :
    OpenTheory.Assumptions.Generated.Task.SatSetEqOn g (Metric.eball x r) f :=
  @_root_.HasFPowerSeriesOnBall.unique _ _ _ _ _ _ _ _ _ _ _ _ _ h hg

/-- `HasFPowerSeriesWithinAt` implies `AnalyticWithinAt` (Mathlib `HasFPowerSeriesWithinAt.analyticWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt.satAnalyticWithinAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt 𝕜 p s x f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt 𝕜 s x f :=
  @_root_.HasFPowerSeriesWithinAt.analyticWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinAt` implies `ContinuousWithinAt` (Mathlib `HasFPowerSeriesWithinAt.continuousWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt.satContinuousWithinAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt 𝕜 p s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousWithinAt s x f :=
  @_root_.HasFPowerSeriesWithinAt.continuousWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinAt` implies `DifferentiableWithinAt` (Mathlib `HasFPowerSeriesWithinAt.differentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt.satDifferentiableWithinAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {f : E → F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt 𝕜 p s x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 (insert x s) x f :=
  @_root_.HasFPowerSeriesWithinAt.differentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinAt` implies `HasFDerivWithinAt` (Mathlib `HasFPowerSeriesWithinAt.hasFDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt.satHasFDerivWithinAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {f : E → F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt 𝕜 p s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p 1)) (insert x s) x f :=
  @_root_.HasFPowerSeriesWithinAt.hasFDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinOnBall` implies `AnalyticOn` (Mathlib `HasFPowerSeriesWithinOnBall.analyticOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall.satAnalyticOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall 𝕜 p s x r f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 (insert x s ∩ Metric.eball x r) f :=
  @_root_.HasFPowerSeriesWithinOnBall.analyticOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinOnBall` implies `AnalyticWithinAt` (Mathlib `HasFPowerSeriesWithinOnBall.analyticWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall.satAnalyticWithinAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall 𝕜 p s x r f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticWithinAt 𝕜 s x f :=
  @_root_.HasFPowerSeriesWithinOnBall.analyticWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinOnBall` implies `ContinuousOn` (Mathlib `HasFPowerSeriesWithinOnBall.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall.satContinuousOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall 𝕜 p s x r f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn (insert x s ∩ Metric.eball x r) f :=
  @_root_.HasFPowerSeriesWithinOnBall.continuousOn _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinOnBall` implies `ContinuousWithinAt` (Mathlib `HasFPowerSeriesWithinOnBall.continuousWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall.satContinuousWithinAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall 𝕜 p s x r f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousWithinAt s x f :=
  @_root_.HasFPowerSeriesWithinOnBall.continuousWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinOnBall` implies `DifferentiableOn` (Mathlib `HasFPowerSeriesWithinOnBall.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall.satDifferentiableOn {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {r : ENNReal} {f : E → F} {x : E} {s : Set E} [CompleteSpace F]
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall 𝕜 p s x r f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 (insert x s ∩ Metric.eball x r) f :=
  @_root_.HasFPowerSeriesWithinOnBall.differentiableOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinOnBall` implies `HasFDerivWithinAt`, when `↑‖y‖₊ < r`, `x + y ∈ insert x s` (Mathlib `HasFPowerSeriesWithinOnBall.hasFDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall.satHasFDerivWithinAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {r : ENNReal} {f : E → F} {x : E} {s : Set E} [CompleteSpace F] {y : E} (hy : ↑‖y‖₊ < r) (h'y : x + y ∈ insert x s)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall 𝕜 p s x r f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p.changeOrigin y 1)) (insert x s) (x + y) f :=
  @_root_.HasFPowerSeriesWithinOnBall.hasFDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ hy h'y

/-- `HasFPowerSeriesWithinOnBall` implies `HasFPowerSeriesWithinAt` (Mathlib `HasFPowerSeriesWithinOnBall.hasFPowerSeriesWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall.satHasFPowerSeriesWithinAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall 𝕜 p s x r f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinAt 𝕜 p s x f :=
  @_root_.HasFPowerSeriesWithinOnBall.hasFPowerSeriesWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFPowerSeriesWithinOnBall` implies `Set.EqOn`, when `HasFPowerSeriesWithinOnBall g p s x r` (Mathlib `HasFPowerSeriesWithinOnBall.unique`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall.satSetEqOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {g : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E} {r : ENNReal} (hg : HasFPowerSeriesWithinOnBall g p s x r)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesWithinOnBall 𝕜 p s x r f) :
    OpenTheory.Assumptions.Generated.Task.SatSetEqOn g (insert x s ∩ Metric.eball x r) f :=
  @_root_.HasFPowerSeriesWithinOnBall.unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hg

/-- `HasFTaylorSeriesUpTo` implies `ContDiff` (Mathlib `HasFTaylorSeriesUpTo.contDiff`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo.satContDiff {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {n : ℕ∞} {f' : E → FormalMultilinearSeries 𝕜 E F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo 𝕜 ↑n (f') f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 ↑n f :=
  @_root_.HasFTaylorSeriesUpTo.contDiff _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFTaylorSeriesUpTo` implies `Continuous` (Mathlib `HasFTaylorSeriesUpTo.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo.satContinuous {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {n : WithTop ℕ∞} {p : E → FormalMultilinearSeries 𝕜 E F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo 𝕜 n p f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  @_root_.HasFTaylorSeriesUpTo.continuous _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFTaylorSeriesUpTo` implies `Differentiable`, when `n ≠ 0` (Mathlib `HasFTaylorSeriesUpTo.differentiable`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo.satDifferentiable {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {n : WithTop ℕ∞} {p : E → FormalMultilinearSeries 𝕜 E F} (hn : n ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo 𝕜 n p f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiable 𝕜 f :=
  @_root_.HasFTaylorSeriesUpTo.differentiable _ _ _ _ _ _ _ _ _ _ _ h hn

/-- `HasFTaylorSeriesUpTo` implies `HasFDerivAt`, when `n ≠ 0` (Mathlib `HasFTaylorSeriesUpTo.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo.satHasFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {n : WithTop ℕ∞} {p : E → FormalMultilinearSeries 𝕜 E F} (hn : n ≠ 0) {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo 𝕜 n p f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p x 1)) x f :=
  @_root_.HasFTaylorSeriesUpTo.hasFDerivAt _ _ _ _ _ _ _ _ _ _ _ h hn _

/-- `HasFTaylorSeriesUpTo` implies `HasFTaylorSeriesUpToOn` (Mathlib `HasFTaylorSeriesUpTo.hasFTaylorSeriesUpToOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo.satHasFTaylorSeriesUpToOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {n : WithTop ℕ∞} {p : E → FormalMultilinearSeries 𝕜 E F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpTo 𝕜 n p f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 n p s f :=
  @_root_.HasFTaylorSeriesUpTo.hasFTaylorSeriesUpToOn _ _ _ _ _ _ _ _ _ _ _ h _

/-- `HasFTaylorSeriesUpToOn` implies `AnalyticOn`, when `AnalyticOn 𝕜 (fun (x : E) ↦ p x 0) s` (Mathlib `HasFTaylorSeriesUpToOn.analyticOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn.satAnalyticOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {p : E → FormalMultilinearSeries 𝕜 E F} (h_1 : AnalyticOn 𝕜 (fun (x : E) ↦ p x 0) s)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 ⊤ p s f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticOn 𝕜 s f :=
  @_root_.HasFTaylorSeriesUpToOn.analyticOn _ _ _ _ _ _ _ _ _ _ _ h h_1

/-- `HasFTaylorSeriesUpToOn` implies `ContDiffOn` (Mathlib `HasFTaylorSeriesUpToOn.contDiffOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn.satContDiffOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {n : ℕ∞} {f' : E → FormalMultilinearSeries 𝕜 E F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 ↑n (f') s f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffOn 𝕜 ↑n s f :=
  @_root_.HasFTaylorSeriesUpToOn.contDiffOn _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFTaylorSeriesUpToOn` implies `ContinuousOn` (Mathlib `HasFTaylorSeriesUpToOn.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn.satContinuousOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {n : WithTop ℕ∞} {p : E → FormalMultilinearSeries 𝕜 E F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 n p s f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn s f :=
  @_root_.HasFTaylorSeriesUpToOn.continuousOn _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFTaylorSeriesUpToOn` implies `DifferentiableAt`, when `n ≠ 0`, `s ∈ nhds x` (Mathlib `HasFTaylorSeriesUpToOn.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞} {p : E → FormalMultilinearSeries 𝕜 E F} (hn : n ≠ 0) (hx : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 n p s f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.HasFTaylorSeriesUpToOn.differentiableAt _ _ _ _ _ _ _ _ _ _ _ _ _ h hn hx

/-- `HasFTaylorSeriesUpToOn` implies `DifferentiableOn`, when `n ≠ 0` (Mathlib `HasFTaylorSeriesUpToOn.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn.satDifferentiableOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {n : WithTop ℕ∞} {p : E → FormalMultilinearSeries 𝕜 E F} (hn : n ≠ 0)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 n p s f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f :=
  @_root_.HasFTaylorSeriesUpToOn.differentiableOn _ _ _ _ _ _ _ _ _ _ _ _ h hn

/-- `HasFTaylorSeriesUpToOn` implies `HasFDerivAt`, when `n ≠ 0`, `s ∈ nhds x` (Mathlib `HasFTaylorSeriesUpToOn.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn.satHasFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞} {p : E → FormalMultilinearSeries 𝕜 E F} (hn : n ≠ 0) (hx : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 n p s f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p x 1)) x f :=
  @_root_.HasFTaylorSeriesUpToOn.hasFDerivAt _ _ _ _ _ _ _ _ _ _ _ _ _ h hn hx

/-- `HasFTaylorSeriesUpToOn` implies `HasFDerivWithinAt`, when `n ≠ 0`, `x ∈ s` (Mathlib `HasFTaylorSeriesUpToOn.hasFDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn.satHasFDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F} {x : E} {n : WithTop ℕ∞} {p : E → FormalMultilinearSeries 𝕜 E F} (hn : n ≠ 0) (hx : x ∈ s)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕜 n p s f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p x 1)) s x f :=
  @_root_.HasFTaylorSeriesUpToOn.hasFDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ h hn hx

/-- `HasFTaylorSeriesUpToOn` implies `HasStrictFDerivAt`, when `n ≠ 0`, `s ∈ nhds x` (Mathlib `HasFTaylorSeriesUpToOn.hasStrictFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn.satHasStrictFDerivAt {𝕂 : Type u_1} [RCLike 𝕂] {E' : Type u_2} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] {F' : Type u_3} [NormedAddCommGroup F'] [NormedSpace 𝕂 F'] {n : WithTop ℕ∞} {s : Set E'} {f : E' → F'} {x : E'} {p : E' → FormalMultilinearSeries 𝕂 E' F'} (hn : n ≠ 0) (hs : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFTaylorSeriesUpToOn 𝕂 n p s f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕂 ((continuousMultilinearCurryFin1 𝕂 E' F') (p x 1)) x f :=
  @_root_.HasFTaylorSeriesUpToOn.hasStrictFDerivAt _ _ _ _ _ _ _ _ _ _ _ _ _ h hn hs

/-- `HasFiniteFPowerSeriesAt` implies `CPolynomialAt` (Mathlib `HasFiniteFPowerSeriesAt.cpolynomialAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesAt.satCPolynomialAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {n : ℕ}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesAt 𝕜 p x n f) :
    OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt 𝕜 x f :=
  @_root_.HasFiniteFPowerSeriesAt.cpolynomialAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesAt` implies `ContinuousAt` (Mathlib `HasFiniteFPowerSeriesAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesAt.satContinuousAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {n : ℕ}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesAt 𝕜 p x n f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.HasFiniteFPowerSeriesAt.continuousAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesAt` implies `Filter.EventuallyEq` (Mathlib `HasFiniteFPowerSeriesAt.eventually_const_of_bound_one`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesAt.satFilterEventuallyEq {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {pf : FormalMultilinearSeries 𝕜 E F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesAt 𝕜 pf x 1 f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterEventuallyEq (nhds x) (fun (x_1 : E) ↦ f x) f :=
  @_root_.HasFiniteFPowerSeriesAt.eventually_const_of_bound_one _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesAt` implies `HasFPowerSeriesAt` (Mathlib `HasFiniteFPowerSeriesAt.hasFPowerSeriesAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesAt.satHasFPowerSeriesAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {n : ℕ}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesAt 𝕜 p x n f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesAt 𝕜 p x f :=
  @_root_.HasFiniteFPowerSeriesAt.hasFPowerSeriesAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesOnBall` implies `CPolynomialAt` (Mathlib `HasFiniteFPowerSeriesOnBall.cpolynomialAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall.satCPolynomialAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {r : ENNReal} {n : ℕ}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall 𝕜 p x n r f) :
    OpenTheory.Assumptions.Generated.Task.SatCPolynomialAt 𝕜 x f :=
  @_root_.HasFiniteFPowerSeriesOnBall.cpolynomialAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesOnBall` implies `CPolynomialOn` (Mathlib `HasFiniteFPowerSeriesOnBall.cpolynomialOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall.satCPolynomialOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {r : ENNReal} {n : ℕ} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall 𝕜 p x n r f) :
    OpenTheory.Assumptions.Generated.Task.SatCPolynomialOn 𝕜 (Metric.eball x r) f :=
  @_root_.HasFiniteFPowerSeriesOnBall.cpolynomialOn _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesOnBall` implies `ContinuousOn` (Mathlib `HasFiniteFPowerSeriesOnBall.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall.satContinuousOn {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {r : ENNReal} {n : ℕ}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall 𝕜 p x n r f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn (Metric.eball x r) f :=
  @_root_.HasFiniteFPowerSeriesOnBall.continuousOn _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesOnBall` implies `DifferentiableOn` (Mathlib `HasFiniteFPowerSeriesOnBall.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall.satDifferentiableOn {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {r : ENNReal} {n : ℕ} {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall 𝕜 p x n r f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 (Metric.eball x r) f :=
  @_root_.HasFiniteFPowerSeriesOnBall.differentiableOn _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesOnBall` implies `HasFDerivAt`, when `↑‖y‖₊ < r` (Mathlib `HasFiniteFPowerSeriesOnBall.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall.satHasFDerivAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {r : ENNReal} {n : ℕ} {f : E → F} {x : E} {y : E} (hy : ↑‖y‖₊ < r)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall 𝕜 p x n r f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p.changeOrigin y 1)) (x + y) f :=
  @_root_.HasFiniteFPowerSeriesOnBall.hasFDerivAt _ _ _ _ _ _ _ _ _ _ _ _ _ h _ hy

/-- `HasFiniteFPowerSeriesOnBall` implies `HasFPowerSeriesOnBall` (Mathlib `HasFiniteFPowerSeriesOnBall.toHasFPowerSeriesOnBall`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall.satHasFPowerSeriesOnBall {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {n : ℕ} {r : ENNReal}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall 𝕜 p x n r f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFPowerSeriesOnBall 𝕜 p x r f :=
  @_root_.HasFiniteFPowerSeriesOnBall.toHasFPowerSeriesOnBall _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesOnBall` implies `HasFiniteFPowerSeriesAt` (Mathlib `HasFiniteFPowerSeriesOnBall.hasFiniteFPowerSeriesAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall.satHasFiniteFPowerSeriesAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {r : ENNReal} {n : ℕ}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall 𝕜 p x n r f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesAt 𝕜 p x n f :=
  @_root_.HasFiniteFPowerSeriesOnBall.hasFiniteFPowerSeriesAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasFiniteFPowerSeriesOnBall` implies `HasStrictFDerivAt`, when `↑‖y‖₊ < r` (Mathlib `HasFiniteFPowerSeriesOnBall.hasStrictFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall.satHasStrictFDerivAt {𝕜 : Type u_3} [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : FormalMultilinearSeries 𝕜 E F} {r : ENNReal} {n : ℕ} {f : E → F} {x : E} {y : E} (hy : ↑‖y‖₊ < r)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasFiniteFPowerSeriesOnBall 𝕜 p x n r f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕜 ((continuousMultilinearCurryFin1 𝕜 E F) (p.changeOrigin y 1)) (x + y) f :=
  @_root_.HasFiniteFPowerSeriesOnBall.hasStrictFDerivAt _ _ _ _ _ _ _ _ _ _ _ _ _ h _ hy

/-- `HasGradientAt` implies `ContinuousAt` (Mathlib `HasGradientAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasGradientAt.satContinuousAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {f' : F} {x : F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasGradientAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.HasGradientAt.continuousAt _ _ _ _ _ _ _ _ _ h

/-- `HasGradientAt` implies `DifferentiableAt` (Mathlib `HasGradientAt.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasGradientAt.satDifferentiableAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {f' : F} {x : F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasGradientAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.HasGradientAt.differentiableAt _ _ _ _ _ _ _ _ _ h

/-- `HasGradientAt` implies `HasDerivAt` (Mathlib `HasGradientAt.hasDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasGradientAt.satHasDerivAt {𝕜 : Type u_1} [RCLike 𝕜] {g : 𝕜 → 𝕜} {g' : 𝕜} {u : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasGradientAt (g') u g) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAt ((starRingEnd 𝕜) g') u g :=
  @_root_.HasGradientAt.hasDerivAt _ _ _ _ _ h

/-- `HasGradientAt` implies `HasFDerivAt` (Mathlib `HasGradientAt.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasGradientAt.satHasFDerivAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {f' : F} {x : F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasGradientAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 ((InnerProductSpace.toDual 𝕜 F) f') x f :=
  @_root_.HasGradientAt.hasFDerivAt _ _ _ _ _ _ _ _ _ h

/-- `HasGradientAtFilter` implies `Filter.Tendsto`, when `L ≤ nhds x` (Mathlib `HasGradientAtFilter.tendsto_nhds`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasGradientAtFilter.satFilterTendsto {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {f' : F} {x : F} {L : Filter F} (hL : L ≤ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasGradientAtFilter (f') x L f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto L (nhds (f x)) f :=
  @_root_.HasGradientAtFilter.tendsto_nhds _ _ _ _ _ _ _ _ _ _ hL h

/-- `HasGradientAtFilter` implies `HasDerivAtFilter` (Mathlib `HasGradientAtFilter.hasDerivAtFilter`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasGradientAtFilter.satHasDerivAtFilter {𝕜 : Type u_1} [RCLike 𝕜] {g : 𝕜 → 𝕜} {g' : 𝕜} {u : 𝕜} {L' : Filter 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasGradientAtFilter (g') u (L') g) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAtFilter ((starRingEnd 𝕜) g') (L' ×ˢ pure u) g :=
  @_root_.HasGradientAtFilter.hasDerivAtFilter _ _ _ _ _ _ h

/-- `HasGradientWithinAt` implies `ContinuousWithinAt` (Mathlib `HasGradientWithinAt.continuousWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasGradientWithinAt.satContinuousWithinAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {f' : F} {x : F} {s : Set F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasGradientWithinAt (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousWithinAt s x f :=
  @_root_.HasGradientWithinAt.continuousWithinAt _ _ _ _ _ _ _ _ _ _ h

/-- `HasGradientWithinAt` implies `DifferentiableWithinAt` (Mathlib `HasGradientWithinAt.differentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasGradientWithinAt.satDifferentiableWithinAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {f' : F} {x : F} {s : Set F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasGradientWithinAt (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f :=
  @_root_.HasGradientWithinAt.differentiableWithinAt _ _ _ _ _ _ _ _ _ _ h

/-- `HasGradientWithinAt` implies `HasFDerivWithinAt` (Mathlib `HasGradientWithinAt.hasFDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasGradientWithinAt.satHasFDerivWithinAt {𝕜 : Type u_1} {F : Type u_2} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {f : F → 𝕜} {f' : F} {x : F} {s : Set F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasGradientWithinAt (f') s x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivWithinAt 𝕜 ((InnerProductSpace.toDual 𝕜 F) f') s x f :=
  @_root_.HasGradientWithinAt.hasFDerivWithinAt _ _ _ _ _ _ _ _ _ _ h

/-- `HasLineDerivAt` implies `HasLineDerivWithinAt` (Mathlib `HasLineDerivAt.hasLineDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasLineDerivAt.satHasLineDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [AddCommGroup E] [Module 𝕜 E] {f : E → F} {f' : F} {x : E} {v : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasLineDerivAt 𝕜 (f') x v f) :
    OpenTheory.Assumptions.Generated.Task.SatHasLineDerivWithinAt 𝕜 (f') s x v f :=
  @_root_.HasLineDerivAt.hasLineDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h _

/-- `HasLineDerivAt` implies `LineDifferentiableAt` (Mathlib `HasLineDerivAt.lineDifferentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasLineDerivAt.satLineDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [AddCommGroup E] [Module 𝕜 E] {f : E → F} {f' : F} {x : E} {v : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasLineDerivAt 𝕜 (f') x v f) :
    OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableAt 𝕜 x v f :=
  @_root_.HasLineDerivAt.lineDifferentiableAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasLineDerivWithinAt` implies `HasLineDerivAt`, when `∀ᶠ (t : 𝕜) in nhds 0, x + t • v ∈ s` (Mathlib `HasLineDerivWithinAt.hasLineDerivAt'`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasLineDerivWithinAt.satHasLineDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [AddCommGroup E] [Module 𝕜 E] {f : E → F} {f' : F} {s : Set E} {x : E} {v : E} (hs : ∀ᶠ (t : 𝕜) in nhds 0, x + t • v ∈ s)
    (h : OpenTheory.Assumptions.Generated.Task.SatHasLineDerivWithinAt 𝕜 (f') s x v f) :
    OpenTheory.Assumptions.Generated.Task.SatHasLineDerivAt 𝕜 (f') x v f :=
  @_root_.HasLineDerivWithinAt.hasLineDerivAt' _ _ _ _ _ _ _ _ _ _ _ _ _ h hs

/-- `HasLineDerivWithinAt` implies `LineDifferentiableWithinAt` (Mathlib `HasLineDerivWithinAt.lineDifferentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasLineDerivWithinAt.satLineDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [AddCommGroup E] [Module 𝕜 E] {f : E → F} {f' : F} {s : Set E} {x : E} {v : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasLineDerivWithinAt 𝕜 (f') s x v f) :
    OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableWithinAt 𝕜 s x v f :=
  @_root_.HasLineDerivWithinAt.lineDifferentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasStrictDerivAt` implies `HasDerivAt` (Mathlib `HasStrictDerivAt.hasDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasStrictDerivAt.satHasDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasStrictDerivAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (f') x f :=
  @_root_.HasStrictDerivAt.hasDerivAt _ _ _ _ _ _ _ _ h

/-- `HasStrictDerivAt` implies `HasStrictFDerivAt` (Mathlib `HasStrictDerivAt.hasStrictFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasStrictDerivAt.satHasStrictFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : 𝕜 → F} {f' : F} {x : 𝕜} [ContinuousSMul 𝕜 F]
    (h : OpenTheory.Assumptions.Generated.Task.SatHasStrictDerivAt (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕜 (ContinuousLinearMap.toSpanSingleton 𝕜 f') x f :=
  @_root_.HasStrictDerivAt.hasStrictFDerivAt _ _ _ _ _ _ _ _ _ _ h

/-- `HasStrictFDerivAt` implies `ContinuousAt` (Mathlib `HasStrictFDerivAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt.satContinuousAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E} [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    (h : OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt x f :=
  @_root_.HasStrictFDerivAt.continuousAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasStrictFDerivAt` implies `DifferentiableAt` (Mathlib `HasStrictFDerivAt.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.HasStrictFDerivAt.differentiableAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasStrictFDerivAt` implies `HasFDerivAt` (Mathlib `HasStrictFDerivAt.hasFDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt.satHasFDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasFDerivAt 𝕜 (f') x f :=
  @_root_.HasStrictFDerivAt.hasFDerivAt _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `HasStrictFDerivAt` implies `HasStrictDerivAt` (Mathlib `HasStrictFDerivAt.hasStrictDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt.satHasStrictDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : 𝕜 → F} {x : 𝕜} [ContinuousSMul 𝕜 F] {f' : 𝕜 →L[𝕜] F}
    (h : OpenTheory.Assumptions.Generated.Task.SatHasStrictFDerivAt 𝕜 (f') x f) :
    OpenTheory.Assumptions.Generated.Task.SatHasStrictDerivAt (f' 1) x f :=
  @_root_.HasStrictFDerivAt.hasStrictDerivAt _ _ _ _ _ _ _ _ _ _ h

/-- `InnerProductSpace.HarmonicAt` implies `AnalyticAt` (Mathlib `HarmonicAt.analyticAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicAt.satAnalyticAt {f : ℂ → ℝ} {x : ℂ}
    (h : OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicAt x f) :
    OpenTheory.Assumptions.Generated.Task.SatAnalyticAt ℝ x f :=
  @_root_.HarmonicAt.analyticAt _ _ h

/-- `InnerProductSpace.HarmonicContOnCl` implies `ContDiffAt`, when `x ∈ s` (Mathlib `InnerProductSpace.HarmonicContOnCl.contDiffAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicContOnCl.satContDiffAt {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {s : Set E} (hx : x ∈ s)
    (h : OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicContOnCl s f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffAt ℝ 2 x f :=
  @_root_.InnerProductSpace.HarmonicContOnCl.contDiffAt _ _ _ _ _ _ _ _ _ _ h hx

/-- `InnerProductSpace.HarmonicContOnCl` implies `ContinuousOn` (Mathlib `InnerProductSpace.HarmonicContOnCl.continuousOn_ball`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicContOnCl.satContinuousOn {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {r : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicContOnCl (Metric.ball x r) f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn (Metric.closedBall x r) f :=
  @_root_.InnerProductSpace.HarmonicContOnCl.continuousOn_ball _ _ _ _ _ _ _ _ _ _ h

/-- `InnerProductSpace.HarmonicContOnCl` implies `DifferentiableAt`, when `x ∈ s` (Mathlib `InnerProductSpace.HarmonicContOnCl.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicContOnCl.satDifferentiableAt {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {s : Set E} (hx : x ∈ s)
    (h : OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicContOnCl s f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt ℝ x f :=
  @_root_.InnerProductSpace.HarmonicContOnCl.differentiableAt _ _ _ _ _ _ _ _ _ _ h hx

/-- `InnerProductSpace.HarmonicContOnCl` implies `InnerProductSpace.HarmonicOnNhd` (Mathlib `InnerProductSpace.HarmonicContOnCl.harmonicOnNhd`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicContOnCl.satInnerProductSpaceHarmonicOnNhd {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicContOnCl s f) :
    OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicOnNhd s f :=
  @_root_.InnerProductSpace.HarmonicContOnCl.harmonicOnNhd _ _ _ _ _ _ _ _ _ h

/-- `InnerProductSpace.HarmonicOnNhd` implies `ContDiffOn` (Mathlib `InnerProductSpace.HarmonicOnNhd.contDiffOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicOnNhd.satContDiffOn {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicOnNhd s f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiffOn ℝ 2 s f :=
  @_root_.InnerProductSpace.HarmonicOnNhd.contDiffOn _ _ _ _ _ _ _ _ _ h

/-- `InnerProductSpace.HarmonicOnNhd` implies `ContinuousOn` (Mathlib `InnerProductSpace.HarmonicOnNhd.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicOnNhd.satContinuousOn {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicOnNhd s f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn s f :=
  @_root_.InnerProductSpace.HarmonicOnNhd.continuousOn _ _ _ _ _ _ _ _ _ h

/-- `InnerProductSpace.HarmonicOnNhd` implies `InnerProductSpace.HarmonicContOnCl` (Mathlib `InnerProductSpace.HarmonicOnNhd.harmonicContOnCl`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicOnNhd.satInnerProductSpaceHarmonicContOnCl {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicOnNhd (closure s) f) :
    OpenTheory.Assumptions.Generated.Task.SatInnerProductSpaceHarmonicContOnCl s f :=
  @_root_.InnerProductSpace.HarmonicOnNhd.harmonicContOnCl _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedBilinearMap` implies `Asymptotics.IsBigO` (Mathlib `IsBoundedBilinearMap.isBigO'`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap.satAsymptoticsIsBigO {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F] [SeminormedAddCommGroup G] [Module 𝕜 G] {f : E × F → G}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO ℝ ⊤ (fun (p : E × F) ↦ ‖p‖ * ‖p‖) f :=
  @_root_.IsBoundedBilinearMap.isBigO' _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedBilinearMap` implies `ContDiff` (Mathlib `IsBoundedBilinearMap.contDiff`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap.satContDiff {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {b : E × F → G} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap 𝕜 b) :
    OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 n b :=
  @_root_.IsBoundedBilinearMap.contDiff _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedBilinearMap` implies `Continuous` (Mathlib `IsBoundedBilinearMap.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap.satContinuous {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F] [SeminormedAddCommGroup G] [Module 𝕜 G] {f : E × F → G}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  @_root_.IsBoundedBilinearMap.continuous _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedBilinearMap` implies `Differentiable` (Mathlib `IsBoundedBilinearMap.differentiable`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap.satDifferentiable {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type u_4} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {b : E × F → G}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap 𝕜 b) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiable 𝕜 b :=
  @_root_.IsBoundedBilinearMap.differentiable _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedBilinearMap` implies `DifferentiableAt` (Mathlib `IsBoundedBilinearMap.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type u_4} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {b : E × F → G} {p : E × F}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap 𝕜 b) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 p b :=
  @_root_.IsBoundedBilinearMap.differentiableAt _ _ _ _ _ _ _ _ _ _ _ _ h _

/-- `IsBoundedBilinearMap` implies `DifferentiableOn` (Mathlib `IsBoundedBilinearMap.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap.satDifferentiableOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type u_4} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {b : E × F → G} {u : Set (E × F)}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap 𝕜 b) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 u b :=
  @_root_.IsBoundedBilinearMap.differentiableOn _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedBilinearMap` implies `DifferentiableWithinAt` (Mathlib `IsBoundedBilinearMap.differentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap.satDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type u_4} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {b : E × F → G} {u : Set (E × F)} {p : E × F}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedBilinearMap 𝕜 b) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 u p b :=
  @_root_.IsBoundedBilinearMap.differentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ _ _ h _

/-- `IsBoundedLinearMap` implies `Asymptotics.IsBigO` (Mathlib `IsBoundedLinearMap.isBigO_id`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap.satAsymptoticsIsBigO {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F] {f : E → F} {l : Filter E}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatAsymptoticsIsBigO E l (fun (x : E) ↦ x) f :=
  @_root_.IsBoundedLinearMap.isBigO_id _ _ _ _ _ _ _ _ _ h _

/-- `IsBoundedLinearMap` implies `ContDiff` (Mathlib `IsBoundedLinearMap.contDiff`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap.satContDiff {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {n : WithTop ℕ∞}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatContDiff 𝕜 n f :=
  @_root_.IsBoundedLinearMap.contDiff _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedLinearMap` implies `Continuous` (Mathlib `IsBoundedLinearMap.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap.satContinuous {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous f :=
  @_root_.IsBoundedLinearMap.continuous _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedLinearMap` implies `Differentiable` (Mathlib `IsBoundedLinearMap.differentiable`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap.satDifferentiable {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiable 𝕜 f :=
  @_root_.IsBoundedLinearMap.differentiable _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedLinearMap` implies `DifferentiableAt` (Mathlib `IsBoundedLinearMap.differentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap.satDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableAt 𝕜 x f :=
  @_root_.IsBoundedLinearMap.differentiableAt _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedLinearMap` implies `DifferentiableOn` (Mathlib `IsBoundedLinearMap.differentiableOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap.satDifferentiableOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableOn 𝕜 s f :=
  @_root_.IsBoundedLinearMap.differentiableOn _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedLinearMap` implies `DifferentiableWithinAt` (Mathlib `IsBoundedLinearMap.differentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap.satDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {s : Set E}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatDifferentiableWithinAt 𝕜 s x f :=
  @_root_.IsBoundedLinearMap.differentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedLinearMap` implies `Filter.Tendsto` (Mathlib `IsBoundedLinearMap.tendsto`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap.satFilterTendsto {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F] {f : E → F} {x : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterTendsto (nhds x) (nhds (f x)) f :=
  @_root_.IsBoundedLinearMap.tendsto _ _ _ _ _ _ _ _ _ _ h

/-- `IsBoundedLinearMap` implies `IsLinearMap` (Mathlib `IsBoundedLinearMap.toIsLinearMap`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap.satIsLinearMap {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F] {f : E → F}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsBoundedLinearMap 𝕜 f) :
    OpenTheory.Assumptions.Generated.Task.SatIsLinearMap 𝕜 f :=
  @_root_.IsBoundedLinearMap.toIsLinearMap _ _ _ _ _ _ _ _ _ h

/-- `IsIntegralCurve` implies `Continuous` (Mathlib `IsIntegralCurve.continuous`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurve.satContinuous {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {v : ℝ → E → E}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurve v γ) :
    OpenTheory.Assumptions.Generated.Task.SatContinuous γ :=
  @_root_.IsIntegralCurve.continuous _ _ _ _ _ h

/-- `IsIntegralCurve` implies `IsIntegralCurveAt` (Mathlib `IsIntegralCurve.isIntegralCurveAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurve.satIsIntegralCurveAt {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {v : ℝ → E → E} {t : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurve v γ) :
    OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveAt v t γ :=
  @_root_.IsIntegralCurve.isIntegralCurveAt _ _ _ _ _ h _

/-- `IsIntegralCurve` implies `IsIntegralCurveOn` (Mathlib `IsIntegralCurve.isIntegralCurveOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurve.satIsIntegralCurveOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {v : ℝ → E → E} {s : Set ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurve v γ) :
    OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveOn v s γ :=
  @_root_.IsIntegralCurve.isIntegralCurveOn _ _ _ _ _ h _

/-- `IsIntegralCurveAt` implies `ContinuousAt` (Mathlib `IsIntegralCurveAt.continuousAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveAt.satContinuousAt {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {v : ℝ → E → E} {t₀ : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveAt v t₀ γ) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousAt t₀ γ :=
  @_root_.IsIntegralCurveAt.continuousAt _ _ _ _ _ _ h

/-- `IsIntegralCurveAt` implies `HasDerivAt` (Mathlib `IsIntegralCurveAt.hasDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveAt.satHasDerivAt {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {v : ℝ → E → E} {t₀ : ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveAt v t₀ γ) :
    OpenTheory.Assumptions.Generated.Task.SatHasDerivAt (v t₀ (γ t₀)) t₀ γ :=
  @_root_.IsIntegralCurveAt.hasDerivAt _ _ _ _ _ _ h

/-- `IsIntegralCurveOn` implies `ContinuousOn` (Mathlib `IsIntegralCurveOn.continuousOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveOn.satContinuousOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {v : ℝ → E → E} {s : Set ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveOn v s γ) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousOn s γ :=
  @_root_.IsIntegralCurveOn.continuousOn _ _ _ _ _ _ h

/-- `IsIntegralCurveOn` implies `ContinuousWithinAt`, when `t₀ ∈ s` (Mathlib `IsIntegralCurveOn.continuousWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveOn.satContinuousWithinAt {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {v : ℝ → E → E} {s : Set ℝ} {t₀ : ℝ} (ht : t₀ ∈ s)
    (h : OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveOn v s γ) :
    OpenTheory.Assumptions.Generated.Task.SatContinuousWithinAt s t₀ γ :=
  @_root_.IsIntegralCurveOn.continuousWithinAt _ _ _ _ _ _ _ h ht

/-- `IsIntegralCurveOn` implies `IsIntegralCurveAt`, when `s ∈ nhds t₀` (Mathlib `IsIntegralCurveOn.isIntegralCurveAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveOn.satIsIntegralCurveAt {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {v : ℝ → E → E} {s : Set ℝ} {t₀ : ℝ} (hs : s ∈ nhds t₀)
    (h : OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveOn v s γ) :
    OpenTheory.Assumptions.Generated.Task.SatIsIntegralCurveAt v t₀ γ :=
  @_root_.IsIntegralCurveOn.isIntegralCurveAt _ _ _ _ _ _ _ h hs

/-- `LineDifferentiableAt` implies `HasLineDerivAt` (Mathlib `LineDifferentiableAt.hasLineDerivAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableAt.satHasLineDerivAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [AddCommGroup E] [Module 𝕜 E] {f : E → F} {x : E} {v : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableAt 𝕜 x v f) :
    OpenTheory.Assumptions.Generated.Task.SatHasLineDerivAt 𝕜 (lineDeriv 𝕜 f x v) x v f :=
  @_root_.LineDifferentiableAt.hasLineDerivAt _ _ _ _ _ _ _ _ _ _ _ h

/-- `LineDifferentiableAt` implies `LineDifferentiableWithinAt` (Mathlib `LineDifferentiableAt.lineDifferentiableWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableAt.satLineDifferentiableWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [AddCommGroup E] [Module 𝕜 E] {f : E → F} {s : Set E} {x : E} {v : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableAt 𝕜 x v f) :
    OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableWithinAt 𝕜 s x v f :=
  @_root_.LineDifferentiableAt.lineDifferentiableWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `LineDifferentiableWithinAt` implies `HasLineDerivWithinAt` (Mathlib `LineDifferentiableWithinAt.hasLineDerivWithinAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableWithinAt.satHasLineDerivWithinAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [AddCommGroup E] [Module 𝕜 E] {f : E → F} {s : Set E} {x : E} {v : E}
    (h : OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableWithinAt 𝕜 s x v f) :
    OpenTheory.Assumptions.Generated.Task.SatHasLineDerivWithinAt 𝕜 (lineDerivWithin 𝕜 f s x v) s x v f :=
  @_root_.LineDifferentiableWithinAt.hasLineDerivWithinAt _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `LineDifferentiableWithinAt` implies `LineDifferentiableAt`, when `s ∈ nhds x` (Mathlib `LineDifferentiableWithinAt.lineDifferentiableAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableWithinAt.satLineDifferentiableAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type u_3} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → F} {s : Set E} {x : E} {v : E} (hs : s ∈ nhds x)
    (h : OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableWithinAt 𝕜 s x v f) :
    OpenTheory.Assumptions.Generated.Task.SatLineDifferentiableAt 𝕜 x v f :=
  @_root_.LineDifferentiableWithinAt.lineDifferentiableAt _ _ _ _ _ _ _ _ _ _ _ _ h hs

/-- `Meromorphic` implies `Measurable` (Mathlib `Meromorphic.measurable`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatMeromorphic.satMeasurable {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} [MeasurableSpace 𝕜] [SecondCountableTopology 𝕜] [BorelSpace 𝕜] [MeasurableSpace E] [CompleteSpace E] [BorelSpace E]
    (h : OpenTheory.Assumptions.Generated.Task.SatMeromorphic f) :
    OpenTheory.Assumptions.Generated.Task.SatMeasurable f :=
  @_root_.Meromorphic.measurable _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `Meromorphic` implies `MeromorphicAt` (Mathlib `Meromorphic.meromorphicAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatMeromorphic.satMeromorphicAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatMeromorphic f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicAt x f :=
  @_root_.Meromorphic.meromorphicAt _ _ _ _ _ _ _ h

/-- `Meromorphic` implies `MeromorphicOn` (Mathlib `Meromorphic.meromorphicOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatMeromorphic.satMeromorphicOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {s : Set 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatMeromorphic f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicOn s f :=
  @_root_.Meromorphic.meromorphicOn _ _ _ _ _ _ _ h

/-- `MeromorphicAt` implies `Set.EqOn` (Mathlib `MeromorphicAt.eqOn_compl_singleton_toMeromorphicNFAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatMeromorphicAt.satSetEqOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatMeromorphicAt x f) :
    OpenTheory.Assumptions.Generated.Task.SatSetEqOn (toMeromorphicNFAt f x) ({x}ᶜ) f :=
  @_root_.MeromorphicAt.eqOn_compl_singleton_toMeromorphicNFAt _ _ _ _ _ _ _ h

/-- `MeromorphicNFAt` implies `MeromorphicAt` (Mathlib `MeromorphicNFAt.meromorphicAt`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatMeromorphicNFAt.satMeromorphicAt {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatMeromorphicNFAt x f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicAt x f :=
  @_root_.MeromorphicNFAt.meromorphicAt _ _ _ _ _ _ _ h

/-- `MeromorphicNFOn` implies `MeromorphicOn` (Mathlib `MeromorphicNFOn.meromorphicOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatMeromorphicNFOn.satMeromorphicOn {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatMeromorphicNFOn U f) :
    OpenTheory.Assumptions.Generated.Task.SatMeromorphicOn U f :=
  @_root_.MeromorphicNFOn.meromorphicOn _ _ _ _ _ _ _ h

/-- `MeromorphicOn` implies `Filter.EventuallyEq` (Mathlib `toMeromorphicNFOn_eqOn_codiscrete`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatMeromorphicOn.satFilterEventuallyEq {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U : Set 𝕜}
    (h : OpenTheory.Assumptions.Generated.Task.SatMeromorphicOn U f) :
    OpenTheory.Assumptions.Generated.Task.SatFilterEventuallyEq (Filter.codiscreteWithin U) (toMeromorphicNFOn f U) f :=
  @_root_.toMeromorphicNFOn_eqOn_codiscrete _ _ _ _ _ _ _ h

/-- `Orthonormal` implies `LinearIndependent` (Mathlib `Orthonormal.linearIndependent`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatOrthonormal.satLinearIndependent {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {ι : Type u_3} {v : ι → E}
    (h : OpenTheory.Assumptions.Generated.Task.SatOrthonormal 𝕜 v) :
    OpenTheory.Assumptions.Generated.Task.SatLinearIndependent 𝕜 v :=
  @_root_.Orthonormal.linearIndependent _ _ _ _ _ _ _ h

/-- `StrictConcaveOn` implies `ConcaveOn` (Mathlib `StrictConcaveOn.concaveOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatStrictConcaveOn.satConcaveOn {𝕜 : Type u_1} {E : Type u_2} {β : Type u_3} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [AddCommMonoid β] [PartialOrder β] [Module 𝕜 E] [Module 𝕜 β] {s : Set E} {f : E → β}
    (h : OpenTheory.Assumptions.Generated.Task.SatStrictConcaveOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatConcaveOn 𝕜 s f :=
  @_root_.StrictConcaveOn.concaveOn _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `StrictConvexOn` implies `ConvexOn` (Mathlib `StrictConvexOn.convexOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatStrictConvexOn.satConvexOn {𝕜 : Type u_1} {E : Type u_2} {β : Type u_3} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [AddCommMonoid β] [PartialOrder β] [Module 𝕜 E] [Module 𝕜 β] {s : Set E} {f : E → β}
    (h : OpenTheory.Assumptions.Generated.Task.SatStrictConvexOn 𝕜 s f) :
    OpenTheory.Assumptions.Generated.Task.SatConvexOn 𝕜 s f :=
  @_root_.StrictConvexOn.convexOn _ _ _ _ _ _ _ _ _ _ _ _ h

/-- `StrongConcaveOn` implies `StrictConcaveOn`, when `0 < m` (Mathlib `StrongConcaveOn.strictConcaveOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatStrongConcaveOn.satStrictConcaveOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {m : ℝ} (hm : 0 < m)
    (h : OpenTheory.Assumptions.Generated.Task.SatStrongConcaveOn s m f) :
    OpenTheory.Assumptions.Generated.Task.SatStrictConcaveOn ℝ s f :=
  @_root_.StrongConcaveOn.strictConcaveOn _ _ _ _ _ _ h hm

/-- `StrongConvexOn` implies `StrictConvexOn`, when `0 < m` (Mathlib `StrongConvexOn.strictConvexOn`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatStrongConvexOn.satStrictConvexOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {m : ℝ} (hm : 0 < m)
    (h : OpenTheory.Assumptions.Generated.Task.SatStrongConvexOn s m f) :
    OpenTheory.Assumptions.Generated.Task.SatStrictConvexOn ℝ s f :=
  @_root_.StrongConvexOn.strictConvexOn _ _ _ _ _ _ h hm

/-- `UniformConcaveOn` implies `UniformConvexOn` (Mathlib `UniformConcaveOn.neg`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatUniformConcaveOn.satUniformConvexOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → ℝ} {s : Set E} {f : E → ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatUniformConcaveOn E s f φ) :
    OpenTheory.Assumptions.Generated.Task.SatUniformConvexOn E s (-f) φ :=
  @_root_.UniformConcaveOn.neg _ _ _ _ _ _ h

/-- `UniformConvexOn` implies `UniformConcaveOn` (Mathlib `UniformConvexOn.neg`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatUniformConvexOn.satUniformConcaveOn {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → ℝ} {s : Set E} {f : E → ℝ}
    (h : OpenTheory.Assumptions.Generated.Task.SatUniformConvexOn E s f φ) :
    OpenTheory.Assumptions.Generated.Task.SatUniformConcaveOn E s (-f) φ :=
  @_root_.UniformConvexOn.neg _ _ _ _ _ _ h

/-- `UpperHalfPlane.IsZeroAtImInfty` implies `UpperHalfPlane.IsBoundedAtImInfty` (Mathlib `UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty`). -/
theorem OpenTheory.Assumptions.Generated.Task.SatUpperHalfPlaneIsZeroAtImInfty.satUpperHalfPlaneIsBoundedAtImInfty {α : Type u_1} [SeminormedAddGroup α] {f : UpperHalfPlane → α}
    (h : OpenTheory.Assumptions.Generated.Task.SatUpperHalfPlaneIsZeroAtImInfty f) :
    OpenTheory.Assumptions.Generated.Task.SatUpperHalfPlaneIsBoundedAtImInfty f :=
  @_root_.UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty _ _ _ h
