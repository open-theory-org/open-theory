import Assumptions.Basic
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Order.Hom.Lattice
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Computability.DFA
import Mathlib.Computability.Partrec
import Mathlib.Probability.UniformOn

/-! # Task axis: structure of `P_{Y∣X}`

A structure on the task is a structure on the target `f : X → Y` (or, with noise, on the kernel
`κ`). No list of named structures can be complete, so the axis is built from **generators** that
are parametric over every structure Mathlib defines; named structures are their instances.

| Generator | Definition | Instances (proved equivalences or implications below) |
| --- | --- | --- |
| morphism | `IsHom F f`: `f` is a map of Mathlib type `F` | `IsAddHom`, `IsMonoidHom`, `IsRingHom`, `IsLinear`, `IsOrderHom`, `IsLatticeHom`, `IsContinuous`, `IsEquivariantHom`, `IsGraphHom`; `GroupLaw` |
| quotient | `Respects s f`: `f` is constant on the classes of a `Setoid` | `Invariant` (orbits), `Junta` (agreement on `J`), `FactorsThrough` (`Setoid.ker`), `MultiIndex` |
| dictionary | `Sparse R D k f`: a combination of `k` atoms of `D` | `FourierSparse` (characters), `PolynomialDegree` (monomials) |
| composition | `ComposedOf P Q f`: `f = g ∘ h` with `P g`, `Q h` | hierarchies, by iterating; `FactorsThrough` |
| regularity | Mathlib predicates | `Lipschitz`, `Holder`, `Smooth`, `Analytic`, `IsometricTarget` |
| computation | Mathlib computability | `IsComputable`, `RecognizedByDFA` |
| noise | Mathlib kernel constructions | `Deterministic`, `AdditiveNoise`, `NoSignal`, `SymmetricLabelNoise`, `LatentComposition`, `KernelFactorsThrough`, `KernelInvariant` |

Group actions in the named primitives are passed as functions `act : G → X → X`, so additive
actions (translations in `ZMod p`) need no instance juggling; `invariant_iff_respects` and
`equivariant_iff_isEquivariantHom` connect them to Mathlib's `MulAction`. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OpenTheory.Assumptions.Task

variable {X Y : Type*}

/-! ## Generators -/

/-- **Morphism.** The target is a map of the Mathlib type `F` (any `FunLike` type: `X →+ Y`,
`X →ₗ[R] Y`, `X →o Y`, `C(X, Y)`, `X →[M] Y`, `G →g G'`, …). -/
def IsHom (F : Type*) [FunLike F X Y] (f : X → Y) : Prop := ∃ φ : F, ⇑φ = f

/-- **Quotient.** The target is constant on the classes of `s`, so it descends to `X ⧸ s`. -/
def Respects (s : Setoid X) (f : X → Y) : Prop := ∀ x x', s x x' → f x = f x'

/-- **Dictionary.** The target is an `R`-linear combination of at most `k` atoms of `D`. -/
def Sparse (R : Type*) [Semiring R] [AddCommMonoid Y] [Module R Y] (D : Set (X → Y)) (k : ℕ)
    (f : X → Y) : Prop :=
  ∃ S : Finset (X → Y), (S : Set (X → Y)) ⊆ D ∧ S.card ≤ k ∧ f ∈ Submodule.span R (S : Set (X → Y))

/-- **Composition.** `f = g ∘ h` with an outer map satisfying `P` and an inner map satisfying
`Q`. Any two primitives compose; deeper hierarchies are iterated compositions. -/
def ComposedOf {Z : Type*} (P : (Z → Y) → Prop) (Q : (X → Z) → Prop) (f : X → Y) : Prop :=
  ∃ g h, P g ∧ Q h ∧ f = g ∘ h

/-! ## Morphisms of Mathlib categories -/

def IsAddHom [AddZeroClass X] [AddZeroClass Y] (f : X → Y) : Prop := IsHom (X →+ Y) f

def IsMonoidHom [MulOneClass X] [MulOneClass Y] (f : X → Y) : Prop := IsHom (X →* Y) f

def IsRingHom [NonAssocSemiring X] [NonAssocSemiring Y] (f : X → Y) : Prop := IsHom (X →+* Y) f

def IsLinear (R : Type*) [Semiring R] [AddCommMonoid X] [AddCommMonoid Y] [Module R X]
    [Module R Y] (f : X → Y) : Prop :=
  IsHom (X →ₗ[R] Y) f

def IsOrderHom [Preorder X] [Preorder Y] (f : X → Y) : Prop := IsHom (X →o Y) f

def IsLatticeHom [Lattice X] [Lattice Y] (f : X → Y) : Prop := IsHom (LatticeHom X Y) f

def IsContinuous [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  IsHom C(X, Y) f

/-- Equivariant for Mathlib's actions: a map `X →[M] Y`. -/
def IsEquivariantHom (M : Type*) [SMul M X] [SMul M Y] (f : X → Y) : Prop := IsHom (X →[M] Y) f

/-- A map of vertex sets that sends edges of `G` to edges of `G'`. -/
def IsGraphHom (G : SimpleGraph X) (G' : SimpleGraph Y) (f : X → Y) : Prop := IsHom (G →g G') f

/-! ## Named structures -/

/-- The target is invariant under the action `act` of `G` on the inputs. -/
def Invariant {G : Type*} (act : G → X → X) (f : X → Y) : Prop :=
  ∀ g x, f (act g x) = f x

/-- The target is equivariant: acting on the input acts on the label. -/
def Equivariant {G : Type*} (act : G → X → X) (actY : G → Y → Y) (f : X → Y) : Prop :=
  ∀ g x, f (act g x) = actY g (f x)

/-- `f` depends only on the coordinates in `J`. -/
def Junta {ι R : Type*} (J : Finset ι) (f : (ι → R) → Y) : Prop :=
  ∀ x x', (∀ i ∈ J, x i = x' i) → f x = f x'

/-- `f` factors through the feature map `h`. -/
def FactorsThrough {Z : Type*} (f : X → Y) (h : X → Z) : Prop :=
  ∃ g : Z → Y, f = g ∘ h

/-- Multi-index model: `f` depends on its input only through `k` linear features. -/
def MultiIndex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ)
    (f : E → Y) : Prop :=
  ∃ W : E →L[ℝ] EuclideanSpace ℝ (Fin k), FactorsThrough f W

/-- The target is a real polynomial of total degree at most `k`. -/
def PolynomialDegree {d : ℕ} (k : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ k ∧ ∀ x, f x = MvPolynomial.eval x p

/-- On a group, the target is a combination of at most `k` characters. -/
def FourierSparse {G : Type*} [AddGroup G] (k : ℕ) (f : G → ℂ) : Prop :=
  ∃ (S : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ),
    S.card ≤ k ∧ ∀ x, f x = ∑ ψ ∈ S, c ψ * ψ x

/-- The target is the group law of `G`. -/
def GroupLaw {G : Type*} [Add G] (f : G × G → G) : Prop :=
  f = fun p => p.1 + p.2

/-! ## Regularity -/

def Lipschitz [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (L : ℝ≥0) (f : X → Y) : Prop :=
  LipschitzWith L f

/-- Hölder target (Mathlib `HolderWith`): `edist (f x) (f y) ≤ C * edist x y ^ r`. -/
def Holder [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (C r : ℝ≥0) (f : X → Y) : Prop :=
  HolderWith C r f

/-- `k` times continuously differentiable (`k = ⊤` for smooth). -/
def Smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : WithTop ℕ∞) (f : E → F) : Prop :=
  ContDiff ℝ k f

/-- Real-analytic everywhere. -/
def Analytic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) : Prop :=
  AnalyticOnNhd ℝ f Set.univ

/-- The target preserves distances. -/
def IsometricTarget [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (f : X → Y) : Prop :=
  Isometry f

/-! ## Computation -/

/-- The target is computable (Mathlib's `Computable`, on `Primcodable` types). -/
def IsComputable [Primcodable X] [Primcodable Y] (f : X → Y) : Prop := Computable f

/-- A Boolean target on words is the indicator of a regular language. -/
def RecognizedByDFA {α : Type*} (f : List α → Bool) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ), ∀ w, f w = true ↔ w ∈ M.accepts

/-! ## Noise: the label mechanism -/

section Kernels
variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Noiseless task: the label is `f x`. -/
def Deterministic (κ : Kernel X Y) (f : X → Y) : Prop :=
  ∀ x, κ x = Measure.dirac (f x)

/-- Additive noise: the label is `f x + ξ`, `ξ` drawn from `noise` independently of `x`. -/
def AdditiveNoise (κ : Kernel X ℝ) (f : X → ℝ) (noise : Measure ℝ) : Prop :=
  ∀ x, κ x = noise.map (fun e => f x + e)

/-- No signal: the label law does not depend on the input (Mathlib `Kernel.const`). -/
def NoSignal (κ : Kernel X Y) : Prop := ∃ μ : Measure Y, κ = Kernel.const X μ

/-- Symmetric label noise on finite labels: the clean label `f x` with probability `1 - η`,
a uniform label with probability `η`. -/
def SymmetricLabelNoise [Fintype Y] (κ : Kernel X Y) (f : X → Y) (η : ℝ≥0∞) : Prop :=
  ∀ x, κ x = (1 - η) • Measure.dirac (f x) + η • uniformOn Set.univ

/-- Latent composition: the label is produced through a latent `Z` (Mathlib `Kernel.comp`). The
stochastic version of `ComposedOf`. -/
def LatentComposition {Z : Type*} [MeasurableSpace Z] (κ : Kernel X Y) (κ₁ : Kernel X Z)
    (κ₂ : Kernel Z Y) : Prop :=
  κ = κ₂ ∘ₖ κ₁

/-- The label depends on the input only through the statistic `h`. The stochastic version of
`FactorsThrough`. -/
def KernelFactorsThrough {Z : Type*} (κ : Kernel X Y) (h : X → Z) : Prop :=
  ∃ η : Z → Measure Y, ∀ x, κ x = η (h x)

/-- The label law is invariant under the action. -/
def KernelInvariant {G : Type*} (act : G → X → X) (κ : Kernel X Y) : Prop :=
  ∀ g x, κ (act g x) = κ x

end Kernels

/-! ## Relations -/

/-- Invariance is equivariance with the trivial action on labels. -/
theorem invariant_iff_equivariant_id {G : Type*} (act : G → X → X) (f : X → Y) :
    Invariant act f ↔ Equivariant act (fun _ y => y) f := Iff.rfl

/-- Invariance under a group action is respecting its orbit relation. -/
theorem invariant_iff_respects {G : Type*} [Group G] [MulAction G X] (f : X → Y) :
    Invariant (fun (g : G) x => g • x) f ↔ Respects (MulAction.orbitRel G X) f := by
  constructor
  · rintro h x x' hx
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hx
    exact h g x'
  · intro h g x
    exact h _ _ (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit x g))

/-- Equivariance for Mathlib actions is being a map `X →[M] Y`. -/
theorem equivariant_iff_isEquivariantHom {M : Type*} [SMul M X] [SMul M Y] (f : X → Y) :
    Equivariant (fun (m : M) x => m • x) (fun m y => m • y) f ↔ IsEquivariantHom M f := by
  constructor
  · intro h
    exact ⟨{ toFun := f, map_smul' := h }, rfl⟩
  · rintro ⟨φ, rfl⟩ m x
    exact φ.map_smul' m x

/-- A junta on `J` respects agreement on `J`. -/
theorem junta_iff_respects {ι R : Type*} (J : Finset ι) (f : (ι → R) → Y) :
    Junta J f ↔ Respects (Setoid.ker fun x (i : J) => x i) f := by
  constructor
  · intro h x x' hx
    exact h x x' fun i hi => congrFun hx ⟨i, hi⟩
  · intro h x x' hx
    exact h x x' (funext fun i => hx i i.2)

/-- Factoring through `h` is respecting the kernel of `h`. -/
theorem factorsThrough_iff_respects {Z : Type*} [Nonempty Y] (f : X → Y) (h : X → Z) :
    FactorsThrough f h ↔ Respects (Setoid.ker h) f := by
  classical
  constructor
  · rintro ⟨g, rfl⟩ x x' hx
    exact congrArg g hx
  · intro hf
    refine ⟨fun z => if hz : ∃ x, h x = z then f hz.choose else Classical.arbitrary Y,
      funext fun x => ?_⟩
    have hx : ∃ x', h x' = h x := ⟨x, rfl⟩
    simp only [Function.comp_apply, hx, ↓reduceDIte]
    exact (hf _ _ hx.choose_spec).symm

/-- Factoring through `h` is a composition with `h` as the inner map. -/
theorem factorsThrough_iff_composedOf {Z : Type*} (f : X → Y) (h : X → Z) :
    FactorsThrough f h ↔ ComposedOf (fun _ => True) (fun h' => h' = h) f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, h, trivial, rfl, rfl⟩
  · rintro ⟨g, h', -, rfl, rfl⟩
    exact ⟨g, rfl⟩

/-- A junta on `J` factors through the restriction to `J`. -/
theorem Junta.factorsThrough {ι R : Type*} {J : Finset ι} {f : (ι → R) → Y}
    (h : Junta J f) [Nonempty R] :
    FactorsThrough f (fun x (i : J) => x i) := by
  classical
  let extend : (J → R) → ι → R := fun v i =>
    if hi : i ∈ J then v ⟨i, hi⟩ else Classical.arbitrary R
  refine ⟨fun v => f (extend v), funext fun x => ?_⟩
  exact (h _ _ fun i hi => by simp [extend, hi]).symm

/-- The group law of a commutative group is an additive morphism `G × G →+ G`. -/
theorem GroupLaw.isAddHom {G : Type*} [AddCommMonoid G] {f : G × G → G} (h : GroupLaw f) :
    IsAddHom f :=
  ⟨AddMonoidHom.coprod (AddMonoidHom.id G) (AddMonoidHom.id G), by
    subst h
    funext p
    simp⟩

/-- A Fourier-sparse target is sparse in the dictionary of characters. -/
theorem FourierSparse.sparse {G : Type*} [AddGroup G] {k : ℕ} {f : G → ℂ}
    (h : FourierSparse k f) :
    Sparse ℂ (Set.range fun ψ : AddChar G ℂ => (⇑ψ : G → ℂ)) k f := by
  classical
  obtain ⟨S, c, hk, hf⟩ := h
  refine ⟨S.image fun ψ : AddChar G ℂ => (⇑ψ : G → ℂ), ?_, (Finset.card_image_le).trans hk, ?_⟩
  · intro g hg
    obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    exact ⟨ψ, rfl⟩
  · have : f = ∑ ψ ∈ S, c ψ • (⇑ψ : G → ℂ) := by
      funext x
      simp [hf x]
    rw [this]
    exact Submodule.sum_mem _ fun ψ hψ => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hψ)))

/-- A noiseless task with an invariant target has an invariant label law. -/
theorem Deterministic.kernelInvariant [MeasurableSpace X] [MeasurableSpace Y] {G : Type*}
    {act : G → X → X} {κ : Kernel X Y} {f : X → Y} (hκ : Deterministic κ f)
    (hf : Invariant act f) : KernelInvariant act κ := by
  intro g x
  rw [hκ, hκ, hf]

/-- A noiseless task whose target factors through `h` has a label law that factors through
`h`. -/
theorem Deterministic.kernelFactorsThrough [MeasurableSpace X] [MeasurableSpace Y] {Z : Type*}
    {κ : Kernel X Y} {f : X → Y} {h : X → Z} (hκ : Deterministic κ f)
    (hf : FactorsThrough f h) : KernelFactorsThrough κ h := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨fun z => Measure.dirac (g z), hκ⟩

end OpenTheory.Assumptions.Task
