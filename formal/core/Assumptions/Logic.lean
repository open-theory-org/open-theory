import Assumptions.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Logic of regions

In the atlas, a learning problem is a point `s : Setting X Y O Θ U n` of the six-axis assumption
space, and a family of problems is a region `R : Region X Y O Θ U n := Set (Setting X Y O Θ U n)`.
Any assumption expressible in Lean — whether on one of the six axes or jointly across several —
defines a region via `Region.satisfies` and its six axis projections `Region.ofPopulation`,
`Region.ofTask`, `Region.ofSampling`, `Region.ofModel`, `Region.ofAlgorithm` and `Region.ofLoss`.

For the task axis, `Task.ViaNoise` packages structural predicates on a noise representation
`g : X → unitInterval → Y` pushing Lebesgue measure on `[0, 1]` forward to the task kernel `κ`.
By the canonical form theorem for Markov kernels into standard Borel spaces
(`Assumptions.Canonical`), every Markov kernel admits such a representation, so any condition on
the noise map `g` is a task-axis assumption.

Guarantees `Holds R G` obey a sound set-theoretic calculus: unions correspond to conjunction of
guarantees across regions (`Holds.union`, `Holds.iUnion`), intersections inherit guarantees from
any factor (`Holds.iInter_of`, `Holds.inter`), complements and differences support case splits
(`Holds.diff`, `Holds.of_diff_inter`, `Holds.compl_union`), pullbacks transport guarantees along
maps of settings (`Region.pullback`, `Holds.pullback`), and guarantees compose pointwise
(`Holds.and`, `Holds.imp`). -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace OpenTheory.Assumptions

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-! ## Universal region primitives -/

namespace Region

/-- Any Lean predicate on settings defines a region. -/
def satisfies (P : Setting X Y O Θ U n → Prop) : Region X Y O Θ U n :=
  {s | P s}

/-- The region of settings whose population satisfies `P`. -/
def ofPopulation (P : Measure X → Prop) : Region X Y O Θ U n :=
  {s | P s.population}

/-- The region of settings whose task kernel satisfies `P`. -/
def ofTask (P : Kernel X Y → Prop) : Region X Y O Θ U n :=
  {s | P s.task}

/-- The region of settings whose sampling law satisfies `P`. -/
def ofSampling (P : Measure (Fin n → X × Y) → Prop) : Region X Y O Θ U n :=
  {s | P s.sampling}

/-- The region of settings whose model parameterization satisfies `P`. -/
def ofModel (P : (Θ → X → O) → Prop) : Region X Y O Θ U n :=
  {s | P s.model}

/-- The region of settings whose training algorithm satisfies `P`. -/
def ofAlgorithm (P : Algorithm (Fin n → X × Y) U Θ → Prop) : Region X Y O Θ U n :=
  {s | P s.algorithm}

/-- The region of settings whose loss satisfies `P`. -/
def ofLoss (P : (O → Y → ℝ) → Prop) : Region X Y O Θ U n :=
  {s | P s.loss}

/-- Pullback of a region along a map between assumption spaces (for example, reparameterization,
feature projection, or swapping the training algorithm). -/
def pullback {X' Y' O' Θ' U' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    [MeasurableSpace U'] {n' : ℕ}
    (φ : Setting X Y O Θ U n → Setting X' Y' O' Θ' U' n')
    (R' : Region X' Y' O' Θ' U' n') : Region X Y O Θ U n :=
  φ ⁻¹' R'

@[simp]
theorem mem_satisfies {P : Setting X Y O Θ U n → Prop} {s : Setting X Y O Θ U n} :
    s ∈ satisfies P ↔ P s :=
  Iff.rfl

@[simp]
theorem mem_ofPopulation {P : Measure X → Prop} {s : Setting X Y O Θ U n} :
    s ∈ ofPopulation P ↔ P s.population :=
  Iff.rfl

@[simp]
theorem mem_ofTask {P : Kernel X Y → Prop} {s : Setting X Y O Θ U n} :
    s ∈ ofTask P ↔ P s.task :=
  Iff.rfl

@[simp]
theorem mem_ofSampling {P : Measure (Fin n → X × Y) → Prop} {s : Setting X Y O Θ U n} :
    s ∈ ofSampling P ↔ P s.sampling :=
  Iff.rfl

@[simp]
theorem mem_ofModel {P : (Θ → X → O) → Prop} {s : Setting X Y O Θ U n} :
    s ∈ ofModel P ↔ P s.model :=
  Iff.rfl

@[simp]
theorem mem_ofAlgorithm {P : Algorithm (Fin n → X × Y) U Θ → Prop} {s : Setting X Y O Θ U n} :
    s ∈ ofAlgorithm P ↔ P s.algorithm :=
  Iff.rfl

@[simp]
theorem mem_ofLoss {P : (O → Y → ℝ) → Prop} {s : Setting X Y O Θ U n} :
    s ∈ ofLoss P ↔ P s.loss :=
  Iff.rfl

@[simp]
theorem mem_pullback {X' Y' O' Θ' U' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    [MeasurableSpace U'] {n' : ℕ}
    {φ : Setting X Y O Θ U n → Setting X' Y' O' Θ' U' n'}
    {R' : Region X' Y' O' Θ' U' n'} {s : Setting X Y O Θ U n} :
    s ∈ pullback φ R' ↔ φ s ∈ R' :=
  Iff.rfl

end Region

/-! ## Noise representation of a task -/

/-- A task kernel `κ` satisfies `Task.ViaNoise P` if it is realized by pushing Lebesgue measure on
`unitInterval` through a jointly measurable noise map `g : X → unitInterval → Y` satisfying `P`.
By the canonical form theorem (`Assumptions.Canonical`), every Markov kernel into a standard Borel
space admits such a map `g`, so any structure on the noise map is a task-axis assumption. -/
def Task.ViaNoise (P : (X → unitInterval → Y) → Prop) (κ : Kernel X Y) : Prop :=
  ∃ g : X → unitInterval → Y,
    Measurable (Function.uncurry g) ∧ (∀ x, (volume : Measure unitInterval).map (g x) = κ x) ∧ P g

/-- Monotonicity of `Task.ViaNoise` in the predicate on the noise map. -/
theorem Task.ViaNoise.mono {P Q : (X → unitInterval → Y) → Prop} {κ : Kernel X Y}
    (h : Task.ViaNoise P κ) (hPQ : ∀ g, P g → Q g) : Task.ViaNoise Q κ := by
  obtain ⟨g, hmeas, hmap, hP⟩ := h
  exact ⟨g, hmeas, hmap, hPQ g hP⟩

/-- Any measurable deterministic task kernel admits the constant-in-noise representation. -/
theorem Task.ViaNoise.of_deterministic {κ : Kernel X Y} {f : X → Y}
    (hf : Measurable f) (hκ : ∀ x, κ x = Measure.dirac (f x)) :
    Task.ViaNoise (fun g => ∀ x u, g x u = f x) κ := by
  refine ⟨fun x _ => f x, hf.comp measurable_fst, fun x => ?_, fun _ _ => rfl⟩
  rw [Measure.map_const, measure_univ, one_smul, hκ]

/-! ## Logic of guarantees on regions -/

namespace Holds

variable {R R' : Region X Y O Θ U n} {G G' : Setting X Y O Θ U n → Prop}

/-- A guarantee holds on `Region.satisfies P` iff `P` implies it for every setting. -/
theorem satisfies_iff {P : Setting X Y O Θ U n → Prop} :
    Holds (Region.satisfies P) G ↔ ∀ s, P s → G s :=
  Iff.rfl

/-- A guarantee holds on the union of two regions iff it holds on each. -/
theorem union : Holds (R ∪ R') G ↔ Holds R G ∧ Holds R' G := by
  constructor
  · intro h
    exact ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩
  · rintro ⟨hR, hR'⟩ s (hs | hs)
    · exact hR s hs
    · exact hR' s hs

/-- Existential quantification over a family of regions: a guarantee holds on `⋃ a, R a` iff it
holds on every member `R a`. -/
theorem iUnion {ι : Sort*} {R : ι → Region X Y O Θ U n} :
    Holds (⋃ a, R a) G ↔ ∀ a, Holds (R a) G := by
  constructor
  · intro h a
    exact h.mono (Set.subset_iUnion R a)
  · intro h s hs
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hs
    exact h a s ha

/-- Universal intersection: if a guarantee holds on one member `R a`, it holds on `⋂ i, R i`. -/
theorem iInter_of {ι : Sort*} {R : ι → Region X Y O Θ U n} (a : ι) (h : Holds (R a) G) :
    Holds (⋂ i, R i) G :=
  h.mono (Set.iInter_subset R a)

/-- A guarantee holds on the whole assumption space iff it holds for every setting. -/
theorem univ_iff : Holds (Set.univ : Region X Y O Θ U n) G ↔ ∀ s, G s := by
  simp [Holds]

/-- Every guarantee holds vacuously on the empty region. -/
theorem empty : Holds (∅ : Region X Y O Θ U n) G :=
  fun _ hs => False.elim hs

/-- Removing a subregion preserves any guarantee. -/
theorem diff (h : Holds R G) : Holds (R \ R') G :=
  h.mono Set.sdiff_subset

/-- A guarantee on `R \ R'` is equivalent to a conditional guarantee on `R` assuming `s ∉ R'`. -/
theorem diff_iff : Holds (R \ R') G ↔ Holds R (fun s => s ∉ R' → G s) := by
  constructor
  · intro h s hs hs'
    exact h s ⟨hs, hs'⟩
  · intro h s hs
    exact h s hs.1 hs.2

/-- Case split on a region `R` according to membership in `R'`. -/
theorem of_diff_inter (hdiff : Holds (R \ R') G) (hinter : Holds (R ∩ R') G) : Holds R G := by
  intro s hs
  by_cases hs' : s ∈ R'
  · exact hinter s ⟨hs, hs'⟩
  · exact hdiff s ⟨hs, hs'⟩

/-- Case split by excision: if `G` holds on `R \ R'` and on `R'`, it holds on `R`. -/
theorem of_diff (hdiff : Holds (R \ R') G) (hR' : Holds R' G) : Holds R G :=
  of_diff_inter hdiff (hR'.mono Set.inter_subset_right)

/-- A guarantee that holds on a region and its complement holds everywhere. -/
theorem compl_union (hR : Holds R G) (hRc : Holds Rᶜ G) :
    Holds (Set.univ : Region X Y O Θ U n) G := by
  rw [← Set.union_compl_self R]
  exact union.mpr ⟨hR, hRc⟩

/-- Transport a guarantee backward along a map of settings. -/
theorem pullback {X' Y' O' Θ' U' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    [MeasurableSpace U'] {n' : ℕ}
    {φ : Setting X Y O Θ U n → Setting X' Y' O' Θ' U' n'}
    {R' : Region X' Y' O' Θ' U' n'} {G' : Setting X' Y' O' Θ' U' n' → Prop}
    (h : Holds R' G') : Holds (Region.pullback φ R') (G' ∘ φ) :=
  fun s hs => h (φ s) hs

/-- Conjunction of two guarantees on the same region. -/
theorem and (h : Holds R G) (h' : Holds R G') : Holds R (fun s => G s ∧ G' s) :=
  fun s hs => ⟨h s hs, h' s hs⟩

/-- Conjunction equivalence on a single region. -/
theorem and_iff : Holds R (fun s => G s ∧ G' s) ↔ Holds R G ∧ Holds R G' :=
  ⟨fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩, fun ⟨h, h'⟩ => h.and h'⟩

/-- Strengthening/weakening a guarantee via a pointwise implication. -/
theorem imp (h : Holds R G) (himp : ∀ s, G s → G' s) : Holds R G' :=
  fun s hs => himp s (h s hs)

/-- Modus ponens for guarantees on the same region. -/
theorem mp (h : Holds R G) (himp : Holds R (fun s => G s → G' s)) : Holds R G' :=
  fun s hs => himp s hs (h s hs)

end Holds

end OpenTheory.Assumptions
