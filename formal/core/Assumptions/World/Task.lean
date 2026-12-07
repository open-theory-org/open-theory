import Objects.Setup
import Objects.Metrics
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Kernel.Composition.MeasureComp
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

/-! # World Task Axis: Generators, Regularity, Guarded Noise Kernels & Noiseless Zero-One Lemmas

Layer 3 (`Assumptions.World.Task`) formalization of task structure on `f : X → Y` and
`κ : Kernel X Y`:
* All 4 parametric Mathlib generators (`IsHom`, `Respects`, `Sparse`, `ComposedOf`) plus noise
  kernel generators (`Deterministic`, `AdditiveNoise`, `NoSignal`, `SymmetricLabelNoise`,
  `GuardedSymmetricLabelNoise`, `LatentComposition`, `KernelFactorsThrough`, `KernelInvariant`,
  `ViaNoise`);
* Category morphisms (`IsAddHom`, `IsMonoidHom`, `IsRingHom`, `IsLinear`, `IsOrderHom`,
  `IsLatticeHom`, `IsContinuous`, `IsEquivariantHom`, `IsGraphHom`);
* Named structures (`Invariant`, `Equivariant`, `Junta`, `FactorsThrough`, `MultiIndex`,
  `PolynomialDegree`, `FourierSparse`, `GroupLaw`), regularity (`Lipschitz`, `Holder`, `Smooth`,
  `Analytic`, `IsometricTarget`), and computability (`IsComputable`, `RecognizedByDFA`);
* Guarded symmetric label noise (`η ≤ 1`, `[Fintype Y] [Nonempty Y]`) with proved Markov-kernel
  soundness and TV/kernel-distance upper bound `kernelTaskDist_symmetricLabelNoise_le`;
* Absorbed noiseless / zero-one task lemmas from legacy `Theory/Regions/ZeroOne.lean` upgraded
  directly onto `Objects.World` and `Objects.Metrics`.

Uses `namespace OpenTheory.Assumptions.World.Task` for zero collision with legacy
`OpenTheory.Assumptions.Task`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory.Objects OpenTheory.Objects.Metrics
open scoped NNReal ENNReal unitInterval

namespace OpenTheory.Assumptions.World.Task

variable {X Y : Type*}

/-! ## Parametric Mathlib Generators -/

/-- **Morphism.** The target is a map of Mathlib `FunLike` type `F`. -/
def IsHom (F : Type*) [FunLike F X Y] (f : X → Y) : Prop :=
  ∃ φ : F, ⇑φ = f

/-- **Quotient.** The target is constant on equivalence classes of `s`, descending to `X ⧸ s`. -/
def Respects (s : Setoid X) (f : X → Y) : Prop :=
  ∀ x x', s x x' → f x = f x'

/-- **Dictionary.** The target is an `R`-linear combination of at most `k` atoms of `D`. -/
def Sparse (R : Type*) [Semiring R] [AddCommMonoid Y] [Module R Y] (D : Set (X → Y)) (k : ℕ)
    (f : X → Y) : Prop :=
  ∃ S : Finset (X → Y), (S : Set (X → Y)) ⊆ D ∧ S.card ≤ k ∧ f ∈ Submodule.span R (S : Set (X → Y))

/-- **Composition.** `f = g ∘ h` with outer `P g` and inner `Q h`. -/
def ComposedOf {Z : Type*} (P : (Z → Y) → Prop) (Q : (X → Z) → Prop) (f : X → Y) : Prop :=
  ∃ g h, P g ∧ Q h ∧ f = g ∘ h

/-! ## Morphisms of Mathlib Categories -/

def IsAddHom [AddZeroClass X] [AddZeroClass Y] (f : X → Y) : Prop :=
  IsHom (X →+ Y) f

def IsMonoidHom [MulOneClass X] [MulOneClass Y] (f : X → Y) : Prop :=
  IsHom (X →* Y) f

def IsRingHom [NonAssocSemiring X] [NonAssocSemiring Y] (f : X → Y) : Prop :=
  IsHom (X →+* Y) f

def IsLinear (R : Type*) [Semiring R] [AddCommMonoid X] [AddCommMonoid Y] [Module R X]
    [Module R Y] (f : X → Y) : Prop :=
  IsHom (X →ₗ[R] Y) f

def IsOrderHom [Preorder X] [Preorder Y] (f : X → Y) : Prop :=
  IsHom (X →o Y) f

def IsLatticeHom [Lattice X] [Lattice Y] (f : X → Y) : Prop :=
  IsHom (LatticeHom X Y) f

def IsContinuous [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  IsHom C(X, Y) f

def IsEquivariantHom (M : Type*) [SMul M X] [SMul M Y] (f : X → Y) : Prop :=
  IsHom (X →[M] Y) f

def IsGraphHom (G : SimpleGraph X) (G' : SimpleGraph Y) (f : X → Y) : Prop :=
  IsHom (G →g G') f

/-! ## Named Target Structures -/

/-- Target invariant under action `act` of `G` on inputs. -/
def Invariant {G : Type*} (act : G → X → X) (f : X → Y) : Prop :=
  ∀ g x, f (act g x) = f x

/-- Target equivariant under actions `act` on inputs and `actY` on labels. -/
def Equivariant {G : Type*} (act : G → X → X) (actY : G → Y → Y) (f : X → Y) : Prop :=
  ∀ g x, f (act g x) = actY g (f x)

/-- Target depending only on coordinates in `J`. -/
def Junta {ι R : Type*} (J : Finset ι) (f : (ι → R) → Y) : Prop :=
  ∀ x x', (∀ i ∈ J, x i = x' i) → f x = f x'

/-- Target factoring through feature map `h`. -/
def FactorsThrough {Z : Type*} (f : X → Y) (h : X → Z) : Prop :=
  ∃ g : Z → Y, f = g ∘ h

/-- Multi-index model: target depends on input only through `k` linear features. -/
def MultiIndex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ)
    (f : E → Y) : Prop :=
  ∃ W : E →L[ℝ] EuclideanSpace ℝ (Fin k), FactorsThrough f W

/-- Multivariate real polynomial of total degree at most `k`. -/
def PolynomialDegree {d : ℕ} (k : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ k ∧ ∀ x, f x = MvPolynomial.eval x p

/-- Combination of at most `k` additive group characters. -/
def FourierSparse {G : Type*} [AddGroup G] (k : ℕ) (f : G → ℂ) : Prop :=
  ∃ (S : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ),
    S.card ≤ k ∧ ∀ x, f x = ∑ ψ ∈ S, c ψ * ψ x

/-- Group addition law on `G × G → G`. -/
def GroupLaw {G : Type*} [Add G] (f : G × G → G) : Prop :=
  f = fun p => p.1 + p.2

/-! ## Regularity and Computability -/

def Lipschitz [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (L : ℝ≥0) (f : X → Y) : Prop :=
  LipschitzWith L f

def Holder [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (C r : ℝ≥0) (f : X → Y) : Prop :=
  HolderWith C r f

def Smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : WithTop ℕ∞) (f : E → F) : Prop :=
  ContDiff ℝ k f

def Analytic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) : Prop :=
  AnalyticOnNhd ℝ f Set.univ

def IsometricTarget [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (f : X → Y) : Prop :=
  Isometry f

def IsComputable [Primcodable X] [Primcodable Y] (f : X → Y) : Prop :=
  Computable f

def RecognizedByDFA {α : Type*} (f : List α → Bool) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : DFA α Q), ∀ w, f w = true ↔ w ∈ M.accepts

/-! ## Noise Mechanisms, Guarded Symmetric Label Noise, and `ViaNoise` -/

section Kernels

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Noiseless (deterministic) task kernel `κ x = Measure.dirac (f x)`. -/
def Deterministic (κ : Kernel X Y) (f : X → Y) : Prop :=
  ∀ x, κ x = Measure.dirac (f x)

/-- Additive noise: label `f x + ξ` with `ξ ~ noise` independent of `x`. -/
def AdditiveNoise (κ : Kernel X ℝ) (f : X → ℝ) (noise : Measure ℝ) : Prop :=
  ∀ x, κ x = noise.map (fun e => f x + e)

/-- No signal: label law is independent of input. -/
def NoSignal (κ : Kernel X Y) : Prop :=
  ∃ μ : Measure Y, κ = Kernel.const X μ

/-- Symmetric label noise on finite labels: clean label `f x` with weight `1 - η`,
uniform label with weight `η`. -/
def SymmetricLabelNoise [Fintype Y] (κ : Kernel X Y) (f : X → Y) (η : ℝ≥0∞) : Prop :=
  ∀ x, κ x = (1 - η) • Measure.dirac (f x) + η • uniformOn Set.univ

/-- Guarded symmetric label noise enforcing `η ≤ 1` on a nonempty finite label space `Y`,
guaranteeing that `κ` is a genuine Markov kernel (`GuardedSymmetricLabelNoise.isMarkovKernel`). -/
structure GuardedSymmetricLabelNoise [Fintype Y] [Nonempty Y]
    (κ : Kernel X Y) (f : X → Y) (η : ℝ≥0∞) : Prop where
  symmetricLabelNoise : SymmetricLabelNoise κ f η
  eta_le_one : η ≤ 1

/-- Latent kernel composition `κ = κ₂ ∘ₖ κ₁`. -/
def LatentComposition {Z : Type*} [MeasurableSpace Z] (κ : Kernel X Y) (κ₁ : Kernel X Z)
    (κ₂ : Kernel Z Y) : Prop :=
  κ = κ₂ ∘ₖ κ₁

/-- Stochastic factorization through statistic `h`. -/
def KernelFactorsThrough {Z : Type*} (κ : Kernel X Y) (h : X → Z) : Prop :=
  ∃ η : Z → Measure Y, ∀ x, κ x = η (h x)

/-- Action-invariant label kernel. -/
def KernelInvariant {G : Type*} (act : G → X → X) (κ : Kernel X Y) : Prop :=
  ∀ g x, κ (act g x) = κ x

/-- Noise-reparameterization predicate: `κ` is realized by pushing Lebesgue measure on `[0, 1]`
through a jointly measurable noise map `g : X → I → Y` satisfying `P`. -/
def ViaNoise (P : (X → unitInterval → Y) → Prop) (κ : Kernel X Y) : Prop :=
  ∃ g : X → unitInterval → Y,
    Measurable (Function.uncurry g) ∧ (∀ x, (volume : Measure unitInterval).map (g x) = κ x) ∧ P g

theorem ViaNoise.mono {P Q : (X → unitInterval → Y) → Prop} {κ : Kernel X Y}
    (h : ViaNoise P κ) (hPQ : ∀ g, P g → Q g) : ViaNoise Q κ := by
  obtain ⟨g, hmeas, hmap, hP⟩ := h
  exact ⟨g, hmeas, hmap, hPQ g hP⟩

theorem ViaNoise.of_deterministic {κ : Kernel X Y} {f : X → Y}
    (hf : Measurable f) (hκ : Deterministic κ f) :
    ViaNoise (fun g => ∀ x u, g x u = f x) κ := by
  refine ⟨fun x _ => f x, hf.comp measurable_fst, fun x => ?_, fun _ _ => rfl⟩
  rw [Measure.map_const, measure_univ, one_smul, hκ]

theorem GuardedSymmetricLabelNoise.isProbabilityMeasure_apply [Fintype Y] [Nonempty Y]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (h : GuardedSymmetricLabelNoise κ f η) (x : X) :
    IsProbabilityMeasure (κ x) := by
  rw [h.symmetricLabelNoise x]
  constructor
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, tsub_add_cancel_of_le h.eta_le_one]

theorem GuardedSymmetricLabelNoise.isMarkovKernel [Fintype Y] [Nonempty Y]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (h : GuardedSymmetricLabelNoise κ f η) :
    IsMarkovKernel κ :=
  ⟨h.isProbabilityMeasure_apply⟩

/-- Pointwise TV perturbation bound for guarded symmetric label noise:
`tvDist (κ x) (Measure.dirac (f x)) ≤ η`. -/
theorem GuardedSymmetricLabelNoise.tvDist_dirac_le [Fintype Y] [Nonempty Y]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (h : GuardedSymmetricLabelNoise κ f η) (x : X) :
    Metrics.tvDist (κ x) (Measure.dirac (f x)) ≤ η := by
  have hηtop : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h.eta_le_one
  refine iSup₂_le fun s _ => ?_
  rw [h.symmetricLabelNoise x]
  set μ : Measure Y := Measure.dirac (f x)
  set ν : Measure Y := uniformOn (Set.univ : Set Y)
  have hsub : ((1 - η) • μ + η • ν) s = (1 - η) * μ s + η * ν s := by
    simp [Measure.add_apply, Measure.smul_apply]
  have hμne : μ s ≠ ⊤ := measure_ne_top μ s
  have hνne : ν s ≠ ⊤ := measure_ne_top ν s
  have h1ηne : (1 - η) ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have htoReal : (((1 - η) • μ + η • ν) s).toReal =
      (1 - η.toReal) * (μ s).toReal + η.toReal * (ν s).toReal := by
    rw [hsub, ENNReal.toReal_add (ENNReal.mul_ne_top h1ηne hμne) (ENNReal.mul_ne_top hηtop hνne),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le h.eta_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hμle1 : (μ s).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))
  have hνle1 : (ν s).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := ν) (s := s))
  have hμ0 : 0 ≤ (μ s).toReal := ENNReal.toReal_nonneg
  have hν0 : 0 ≤ (ν s).toReal := ENNReal.toReal_nonneg
  have hη0 : 0 ≤ η.toReal := ENNReal.toReal_nonneg
  have habs_diff : |(ν s).toReal - (μ s).toReal| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : |(((1 - η) • μ + η • ν) s).toReal - (μ s).toReal| ≤ η.toReal := by
    rw [htoReal]
    have hfactor : (1 - η.toReal) * (μ s).toReal + η.toReal * (ν s).toReal - (μ s).toReal =
        η.toReal * ((ν s).toReal - (μ s).toReal) := by ring
    rw [hfactor, abs_mul, abs_of_nonneg hη0]
    nlinarith
  calc ENNReal.ofReal |(((1 - η) • μ + η • ν) s).toReal - (μ s).toReal|
      ≤ ENNReal.ofReal η.toReal := ENNReal.ofReal_le_ofReal hdiff
    _ = η := ENNReal.ofReal_toReal hηtop

/-- Population-level `kernelTaskDist` bound for guarded symmetric label noise against the clean
deterministic kernel `Kernel.deterministic f hf`. -/
theorem GuardedSymmetricLabelNoise.kernelTaskDist_le [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (h : GuardedSymmetricLabelNoise κ f η) (hf : Measurable f) :
    kernelTaskDist P κ (Kernel.deterministic f hf) ≤ η := by
  calc kernelTaskDist P κ (Kernel.deterministic f hf)
      = ∫⁻ x, Metrics.tvDist (κ x) (Measure.dirac (f x)) ∂P := by
          unfold kernelTaskDist
          refine lintegral_congr fun x => ?_
          rw [Kernel.deterministic_apply hf x]
    _ ≤ ∫⁻ _, η ∂P := lintegral_mono fun x => h.tvDist_dirac_le x
    _ = η := by rw [lintegral_const, measure_univ, mul_one]

end Kernels

/-! ## Generator & Structure Relations -/

theorem invariant_iff_equivariant_id {G : Type*} (act : G → X → X) (f : X → Y) :
    Invariant act f ↔ Equivariant act (fun _ y => y) f :=
  Iff.rfl

theorem invariant_iff_respects {G : Type*} [Group G] [MulAction G X] (f : X → Y) :
    Invariant (fun (g : G) x => g • x) f ↔ Respects (MulAction.orbitRel G X) f := by
  constructor
  · rintro h x x' hx
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hx
    exact h g x'
  · intro h g x
    exact h _ _ (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit x g))

theorem equivariant_iff_isEquivariantHom {M : Type*} [SMul M X] [SMul M Y] (f : X → Y) :
    Equivariant (fun (m : M) x => m • x) (fun m y => m • y) f ↔ IsEquivariantHom M f := by
  constructor
  · intro h
    exact ⟨{ toFun := f, map_smul' := h }, rfl⟩
  · rintro ⟨φ, rfl⟩ m x
    exact φ.map_smul' m x

theorem junta_iff_respects {ι R : Type*} (J : Finset ι) (f : (ι → R) → Y) :
    Junta J f ↔ Respects (Setoid.ker fun x (i : J) => x i) f := by
  constructor
  · intro h x x' hx
    exact h x x' fun i hi => congrFun hx ⟨i, hi⟩
  · intro h x x' hx
    exact h x x' (funext fun i => hx i i.2)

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

theorem factorsThrough_iff_composedOf {Z : Type*} (f : X → Y) (h : X → Z) :
    FactorsThrough f h ↔ ComposedOf (fun _ => True) (fun h' => h' = h) f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, h, trivial, rfl, rfl⟩
  · rintro ⟨g, h', -, rfl, rfl⟩
    exact ⟨g, rfl⟩

theorem Junta.factorsThrough {ι R : Type*} {J : Finset ι} {f : (ι → R) → Y}
    (h : Junta J f) [Nonempty R] :
    FactorsThrough f (fun x (i : J) => x i) := by
  classical
  let extend : (J → R) → ι → R := fun v i =>
    if hi : i ∈ J then v ⟨i, hi⟩ else Classical.arbitrary R
  refine ⟨fun v => f (extend v), funext fun x => ?_⟩
  exact (h _ _ fun i hi => by simp [extend, hi]).symm

theorem GroupLaw.isAddHom {G : Type*} [AddCommMonoid G] {f : G × G → G} (h : GroupLaw f) :
    IsAddHom f :=
  ⟨AddMonoidHom.coprod (AddMonoidHom.id G) (AddMonoidHom.id G), by
    subst h
    funext p
    simp⟩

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

theorem Deterministic.kernelInvariant [MeasurableSpace X] [MeasurableSpace Y] {G : Type*}
    {act : G → X → X} {κ : Kernel X Y} {f : X → Y} (hκ : Deterministic κ f)
    (hf : Invariant act f) : KernelInvariant act κ := by
  intro g x
  rw [hκ, hκ, hf]

theorem Deterministic.kernelFactorsThrough [MeasurableSpace X] [MeasurableSpace Y] {Z : Type*}
    {κ : Kernel X Y} {f : X → Y} {h : X → Z} (hκ : Deterministic κ f)
    (hf : FactorsThrough f h) : KernelFactorsThrough κ h := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨fun z => Measure.dirac (g z), hκ⟩

/-! ## Absorbed Noiseless & Zero-One Task Lemmas (from `Theory/Regions/ZeroOne.lean`) -/

section DeterministicZeroOne

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- A noiseless task kernel has a measurable target: `f ⁻¹' A = {x | κ x A = 1}`. -/
theorem Deterministic.measurable {κ : Kernel X Y} {f : X → Y}
    (h : Deterministic κ f) : Measurable f := by
  intro A hA
  have hpre : f ⁻¹' A = (fun x => κ x A) ⁻¹' {1} := by
    ext x
    simp only [Set.mem_preimage, h x, Measure.dirac_apply' _ hA, Set.mem_singleton_iff]
    by_cases hx : f x ∈ A <;> simp [hx]
  rw [hpre]
  exact Kernel.measurable_coe κ hA (measurableSet_singleton 1)

/-- A noiseless task kernel is a Markov kernel. -/
theorem Deterministic.isMarkovKernel {κ : Kernel X Y} {f : X → Y}
    (h : Deterministic κ f) : IsMarkovKernel κ :=
  ⟨fun x => by rw [h x]; infer_instance⟩

/-- A noiseless task equals the deterministic Mathlib kernel of its target. -/
theorem Deterministic.eq_deterministic {κ : Kernel X Y} {f : X → Y}
    (h : Deterministic κ f) : κ = Kernel.deterministic f h.measurable :=
  Kernel.ext fun x => (h x).trans (Kernel.deterministic_apply h.measurable x).symm

/-- The joint data law of a `World` with noiseless task `f` is the pushforward of its population
along `x ↦ (x, f x)`. -/
theorem Deterministic.dataLaw_eq_map (w : World X Y) [SFinite w.population] {f : X → Y}
    (hκ : Deterministic w.task f) :
    w.dataLaw = w.population.map fun x => (x, f x) := by
  rw [World.dataLaw, hκ.eq_deterministic, Measure.compProd_deterministic]

/-- `ℝ≥0∞`-valued Lebesgue integral over a noiseless `World` reduces to an integral over `P_X`. -/
theorem Deterministic.lintegral_dataLaw_eq (w : World X Y) [SFinite w.population] {f : X → Y}
    (hκ : Deterministic w.task f) {g : X × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂w.dataLaw = ∫⁻ x, g (x, f x) ∂w.population := by
  rw [hκ.dataLaw_eq_map w]
  have hφ : Measurable fun x => (x, f x) := measurable_id.prodMk hκ.measurable
  rw [lintegral_map hg hφ]

/-- `ℝ`-valued Bochner integral over a noiseless `World` reduces to an integral over `P_X`. -/
theorem Deterministic.integral_dataLaw_eq (w : World X Y) [SFinite w.population] {f : X → Y}
    (hκ : Deterministic w.task f) {g : X × Y → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂w.dataLaw = ∫ x, g (x, f x) ∂w.population := by
  rw [hκ.dataLaw_eq_map w]
  have hφ : Measurable fun x => (x, f x) := measurable_id.prodMk hκ.measurable
  rw [integral_map hφ.aemeasurable hg.aestronglyMeasurable]

/-- **0-1 Lebesgue risk on a noiseless world**: equals `taskDist w.population pred f`. -/
theorem Deterministic.zeroOne_ennRisk_eq_taskDist [DecidableEq Y]
    (w : World X Y) [SFinite w.population] {f pred : X → Y}
    (hκ : Deterministic w.task f)
    (hmeas : Measurable (fun z : X × Y => if pred z.1 = z.2 then (0 : ℝ≥0∞) else 1)) :
    (∫⁻ z, (if pred z.1 = z.2 then (0 : ℝ≥0∞) else 1) ∂w.dataLaw) =
      taskDist w.population pred f := by
  rw [hκ.lintegral_dataLaw_eq w hmeas]
  have hcomp : Measurable (fun x : X => if pred x = f x then (0 : ℝ≥0∞) else 1) :=
    hmeas.comp (measurable_id.prodMk hκ.measurable)
  have hset : MeasurableSet {x : X | pred x ≠ f x} := by
    convert hcomp (measurableSet_singleton (1 : ℝ≥0∞)) using 1
    ext x
    by_cases h : pred x = f x <;> simp [h]
  have hind : (fun x : X => if pred x = f x then (0 : ℝ≥0∞) else 1) =
      Set.indicator {x : X | pred x ≠ f x} 1 := by
    funext x
    by_cases h : pred x = f x <;> simp [h]
  rw [hind, lintegral_indicator_one hset]
  rfl

/-- **0-1 real risk on a noiseless world**: equals `(taskDist w.population pred f).toReal`. -/
theorem Deterministic.zeroOne_realRisk_eq_taskDist [DecidableEq Y]
    (w : World X Y) [IsFiniteMeasure w.population] {f pred : X → Y}
    (hκ : Deterministic w.task f)
    (hmeas : Measurable (fun z : X × Y => if pred z.1 = z.2 then (0 : ℝ) else 1)) :
    (∫ z, (if pred z.1 = z.2 then (0 : ℝ) else 1) ∂w.dataLaw) =
      (taskDist w.population pred f).toReal := by
  rw [hκ.integral_dataLaw_eq w hmeas]
  have hcomp : Measurable (fun x : X => if pred x = f x then (0 : ℝ) else 1) :=
    hmeas.comp (measurable_id.prodMk hκ.measurable)
  have hset : MeasurableSet {x : X | pred x ≠ f x} := by
    convert hcomp (measurableSet_singleton (1 : ℝ)) using 1
    ext x
    by_cases h : pred x = f x <;> simp [h]
  have hind : (fun x : X => if pred x = f x then (0 : ℝ) else 1) =
      Set.indicator {x : X | pred x ≠ f x} 1 := by
    funext x
    by_cases h : pred x = f x <;> simp [h]
  rw [hind, integral_indicator_one hset]
  rfl

/-- Under `0-1` loss on a noiseless world, the `ℝ≥0∞`-valued Bayes risk over measurable predictors
is `0` (achieved by the measurable target `f` itself). -/
theorem Deterministic.zeroOne_bayesEnnRisk_eq_zero [DecidableEq Y]
    (w : World X Y) [SFinite w.population] {f : X → Y} (hκ : Deterministic w.task f) :
    (⨅ g : {g : X → Y // Measurable g},
        ∫⁻ z, (if g.val z.1 = z.2 then (0 : ℝ≥0∞) else 1) ∂w.dataLaw) = 0 := by
  refine le_antisymm ?_ bot_le
  refine le_trans (iInf_le _ ⟨f, hκ.measurable⟩) ?_
  rw [hκ.dataLaw_eq_map w]
  have hφ : Measurable fun x => (x, f x) := measurable_id.prodMk hκ.measurable
  calc ∫⁻ z, (if f z.1 = z.2 then (0 : ℝ≥0∞) else 1) ∂(w.population.map fun x => (x, f x))
      ≤ ∫⁻ x, (if f x = f x then (0 : ℝ≥0∞) else 1) ∂w.population :=
        lintegral_map_le _ hφ.aemeasurable
    _ = 0 := by simp

end DeterministicZeroOne

end OpenTheory.Assumptions.World.Task
