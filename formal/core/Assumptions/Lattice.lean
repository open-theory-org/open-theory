import Objects.Setup
import Objects.Metrics
import Mathlib.Probability.UniformOn

/-! # Assumption Lattice, Hereditary Non-Vacuity, and Metric Neighborhoods (`Near`)

Layer 3 (`Assumptions.Lattice`) formalizes the unified assumption lattice over `Objects.Setup`:
* `Region` & `BatchRegion`, six-axis projections (`Region.ofPopulation`, `Region.ofTask`,
  `Region.ofSampling`, `Region.ofModel`, `Region.ofAlgorithm`, `Region.ofLoss`, `Region.ofWorld`,
  `Region.pullback`);
* Complete polymorphic `Holds R G` calculus (`mono`, `inter`, `union`, `iUnion`, `iInter_of`,
  `univ_iff`, `empty`, `diff`, `diff_iff`, `of_diff_inter`, `of_diff`, `compl_union`, `pullback`,
  `and`, `and_iff`, `imp`, `mp`);
* Hereditary non-vacuity & consistency (`Witnessed`, `WellPosedWitnessed`, `Inconsistent`,
  `HoldsNonvacuous`, `Witnessed.mono`, `Inconsistent.anti`, `not_witnessed_and_inconsistent`);
* Unified `Near` neighborhoods across ALL world metrics (`TaskIn`, `NearDetTask`, `KernelTaskIn`,
  noisy `NearTask`, `NearWorldTV`, `NearWorldKL`, `NearPopulationIPM`, `NearPopulationW1`);
* **Formal non-commutativity counterexample (`near_inter_not_subset_inter_near`)** proving that
  `Near ε A ∩ Near ε B ⊈ Near ε (A ∩ B)` in general (Honesty Invariant #8), together with the
  explicit `MetricRegularity` interface licensing safe neighborhood intersections.

Uses `namespace OpenTheory.Assumptions.Lattice` to coexist cleanly with legacy
`OpenTheory.Assumptions.{Basic,Logic,Near}` during Stage 2 migration.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory.Objects OpenTheory.Objects.Metrics
open OpenTheory.Objects.Optimizer
open scoped ENNReal

namespace OpenTheory.Assumptions.Lattice

/-! ## Regions and Six-Axis Projections -/

/-- A region of the unified assumption space. -/
abbrev Region (X Y O Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :=
  Set (Setup X Y O Θ U T D)

/-- A region of fixed-`n` discrete batch setups. -/
abbrev BatchRegion (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (n : ℕ) :=
  Set (BatchSetup X Y O Θ U n)

namespace Region

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- Any Lean predicate on setups defines a region. -/
def satisfies (P : Setup X Y O Θ U T D → Prop) : Region X Y O Θ U T D :=
  {s | P s}

/-- Region defined by a world predicate. -/
def ofWorld (P : World X Y → Prop) : Region X Y O Θ U T D :=
  {s | P s.world}

/-- Region defined by a population predicate. -/
def ofPopulation (P : Measure X → Prop) : Region X Y O Θ U T D :=
  {s | P s.world.population}

/-- Region defined by a task-kernel predicate. -/
def ofTask (P : Kernel X Y → Prop) : Region X Y O Θ U T D :=
  {s | P s.world.task}

/-- Region defined by a sampling-law predicate. -/
def ofSampling (P : Measure D → Prop) : Region X Y O Θ U T D :=
  {s | P s.sampling}

/-- Region defined by a model parameterization predicate. -/
def ofModel (P : (Θ → X → O) → Prop) : Region X Y O Θ U T D :=
  {s | P s.model}

/-- Region defined by a training-algorithm predicate. -/
def ofAlgorithm (P : Algorithm T D U Θ → Prop) : Region X Y O Θ U T D :=
  {s | P s.algorithm}

/-- Region defined by a loss predicate. -/
def ofLoss (P : (O → Y → EReal) → Prop) : Region X Y O Θ U T D :=
  {s | P s.loss}

/-- Pullback of a region along an arbitrary map between setup spaces. -/
def pullback {S S' : Type*} (φ : S → S') (R' : Set S') : Set S :=
  φ ⁻¹' R'

@[simp] theorem mem_satisfies {P : Setup X Y O Θ U T D → Prop} {s : Setup X Y O Θ U T D} :
    s ∈ satisfies P ↔ P s := Iff.rfl

@[simp] theorem mem_ofWorld {P : World X Y → Prop} {s : Setup X Y O Θ U T D} :
    s ∈ ofWorld P ↔ P s.world := Iff.rfl

@[simp] theorem mem_ofPopulation {P : Measure X → Prop} {s : Setup X Y O Θ U T D} :
    s ∈ ofPopulation P ↔ P s.world.population := Iff.rfl

@[simp] theorem mem_ofTask {P : Kernel X Y → Prop} {s : Setup X Y O Θ U T D} :
    s ∈ ofTask P ↔ P s.world.task := Iff.rfl

@[simp] theorem mem_ofSampling {P : Measure D → Prop} {s : Setup X Y O Θ U T D} :
    s ∈ ofSampling P ↔ P s.sampling := Iff.rfl

@[simp] theorem mem_ofModel {P : (Θ → X → O) → Prop} {s : Setup X Y O Θ U T D} :
    s ∈ ofModel P ↔ P s.model := Iff.rfl

@[simp] theorem mem_ofAlgorithm {P : Algorithm T D U Θ → Prop} {s : Setup X Y O Θ U T D} :
    s ∈ ofAlgorithm P ↔ P s.algorithm := Iff.rfl

@[simp] theorem mem_ofLoss {P : (O → Y → EReal) → Prop} {s : Setup X Y O Θ U T D} :
    s ∈ ofLoss P ↔ P s.loss := Iff.rfl

@[simp] theorem mem_pullback {S S' : Type*} {φ : S → S'} {R' : Set S'} {s : S} :
    s ∈ pullback φ R' ↔ φ s ∈ R' := Iff.rfl

end Region

/-! ## Core Guarantee Relation `Holds` and Region Calculus -/

/-- Core guarantee relation: `G s` holds for every setup `s ∈ R`. -/
def Holds {S : Type*} (R : Set S) (G : S → Prop) : Prop :=
  ∀ s ∈ R, G s

namespace Holds

variable {S : Type*} {R R₁ R₂ : Set S} {G G' : S → Prop}

theorem mono (h : Holds R₂ G) (hsub : R₁ ⊆ R₂) : Holds R₁ G :=
  fun s hs => h s (hsub hs)

theorem inter (h₁ : Holds R₁ G) (h₂ : Holds R₂ G') :
    Holds (R₁ ∩ R₂) (fun s => G s ∧ G' s) :=
  fun s hs => ⟨h₁ s hs.1, h₂ s hs.2⟩

theorem satisfies_iff {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {P G : Setup X Y O Θ U T D → Prop} :
    Holds (Region.satisfies P) G ↔ ∀ s, P s → G s :=
  Iff.rfl

theorem union : Holds (R₁ ∪ R₂) G ↔ Holds R₁ G ∧ Holds R₂ G := by
  constructor
  · intro h
    exact ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩
  · rintro ⟨h₁, h₂⟩ s (hs | hs)
    · exact h₁ s hs
    · exact h₂ s hs

theorem iUnion {ι : Sort*} {Rf : ι → Set S} :
    Holds (⋃ a, Rf a) G ↔ ∀ a, Holds (Rf a) G := by
  constructor
  · intro h a
    exact h.mono (Set.subset_iUnion Rf a)
  · intro h s hs
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hs
    exact h a s ha

theorem iInter_of {ι : Sort*} {Rf : ι → Set S} (a : ι) (h : Holds (Rf a) G) :
    Holds (⋂ i, Rf i) G :=
  h.mono (Set.iInter_subset Rf a)

theorem univ_iff : Holds (Set.univ : Set S) G ↔ ∀ s, G s := by
  simp [Holds]

theorem empty : Holds (∅ : Set S) G :=
  fun _ hs => False.elim hs

theorem diff (h : Holds R₁ G) : Holds (R₁ \ R₂) G :=
  h.mono Set.sdiff_subset

theorem diff_iff : Holds (R₁ \ R₂) G ↔ Holds R₁ (fun s => s ∉ R₂ → G s) := by
  constructor
  · intro h s hs hs₂
    exact h s ⟨hs, hs₂⟩
  · intro h s hs
    exact h s hs.1 hs.2

theorem of_diff_inter (hdiff : Holds (R₁ \ R₂) G) (hinter : Holds (R₁ ∩ R₂) G) :
    Holds R₁ G := by
  intro s hs
  by_cases hs₂ : s ∈ R₂
  · exact hinter s ⟨hs, hs₂⟩
  · exact hdiff s ⟨hs, hs₂⟩

theorem of_diff (hdiff : Holds (R₁ \ R₂) G) (hR₂ : Holds R₂ G) : Holds R₁ G :=
  of_diff_inter hdiff (hR₂.mono Set.inter_subset_right)

theorem compl_union (hR : Holds R G) (hRc : Holds Rᶜ G) :
    Holds (Set.univ : Set S) G := by
  rw [← Set.union_compl_self R]
  exact union.mpr ⟨hR, hRc⟩

theorem pullback {S' : Type*} {φ : S → S'} {R' : Set S'} {G' : S' → Prop}
    (h : Holds R' G') : Holds (Region.pullback φ R') (G' ∘ φ) :=
  fun s hs => h (φ s) hs

theorem and (h : Holds R G) (h' : Holds R G') : Holds R (fun s => G s ∧ G' s) :=
  fun s hs => ⟨h s hs, h' s hs⟩

theorem and_iff : Holds R (fun s => G s ∧ G' s) ↔ Holds R G ∧ Holds R G' :=
  ⟨fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩, fun ⟨h, h'⟩ => h.and h'⟩

theorem imp (h : Holds R G) (himp : ∀ s, G s → G' s) : Holds R G' :=
  fun s hs => himp s (h s hs)

theorem mp (h : Holds R G) (himp : Holds R (fun s => G s → G' s)) : Holds R G' :=
  fun s hs => himp s hs (h s hs)

end Holds

/-! ## Hereditary Non-Vacuity and Consistency -/

/-- Tier-A non-vacuity witness: the region contains at least one setup. -/
def Witnessed {S : Type*} (R : Set S) : Prop :=
  R.Nonempty

/-- Well-posed non-vacuity witness: the region contains a `Setup.WellPosed` point. -/
def WellPosedWitnessed {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace Θ] [MeasurableSpace D]
    (R : Region X Y O Θ U T D) : Prop :=
  ∃ s ∈ R, s.WellPosed

/-- Refuted inconsistency: the region is provably empty. -/
def Inconsistent {S : Type*} (R : Set S) : Prop :=
  R = ∅

/-- Joint non-vacuous guarantee: `R` is witnessed AND `G` holds everywhere on `R`. -/
def HoldsNonvacuous {S : Type*} (R : Set S) (G : S → Prop) : Prop :=
  Witnessed R ∧ Holds R G

theorem Witnessed.mono {S : Type*} {R₁ R₂ : Set S} (h : Witnessed R₁) (hsub : R₁ ⊆ R₂) :
    Witnessed R₂ :=
  Set.Nonempty.mono hsub h

theorem witnessed_mono {S : Type*} {R₁ R₂ : Set S} (h : Witnessed R₁) (hsub : R₁ ⊆ R₂) :
    Witnessed R₂ :=
  Set.Nonempty.mono hsub h

theorem WellPosedWitnessed.witnessed {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace Θ] [MeasurableSpace D]
    {R : Region X Y O Θ U T D} (h : WellPosedWitnessed R) :
    Witnessed R := by
  obtain ⟨s, hs, -⟩ := h
  exact ⟨s, hs⟩

theorem WellPosedWitnessed.mono {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace Θ] [MeasurableSpace D]
    {R₁ R₂ : Region X Y O Θ U T D} (h : WellPosedWitnessed R₁) (hsub : R₁ ⊆ R₂) :
    WellPosedWitnessed R₂ := by
  obtain ⟨s, hs, hwp⟩ := h
  exact ⟨s, hsub hs, hwp⟩

theorem Inconsistent.anti {S : Type*} {R₁ R₂ : Set S} (h : Inconsistent R₂) (hsub : R₁ ⊆ R₂) :
    Inconsistent R₁ :=
  Set.subset_eq_empty hsub h

theorem inconsistent_anti {S : Type*} {R₁ R₂ : Set S} (h : Inconsistent R₂) (hsub : R₁ ⊆ R₂) :
    Inconsistent R₁ :=
  h.anti hsub

theorem not_witnessed_and_inconsistent {S : Type*} (R : Set S) :
    ¬ (Witnessed R ∧ Inconsistent R) := by
  rintro ⟨⟨s, hs⟩, hemp⟩
  rw [hemp] at hs
  exact hs

theorem HoldsNonvacuous.of_witnessed_subset {S : Type*} {R₁ R₂ : Set S} {G : S → Prop}
    (hw : Witnessed R₁) (hsub : R₁ ⊆ R₂) (h : Holds R₂ G) :
    HoldsNonvacuous R₁ G :=
  ⟨hw, h.mono hsub⟩

/-! ## Metric Neighborhoods `Near` on the Assumption Lattice -/

section NearRegions

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- Exact noiseless task region. -/
def TaskIn (Tset : Set (X → Y)) : Region X Y O Θ U T D :=
  {s | ∃ f ∈ Tset, ∀ x, s.world.task x = Measure.dirac (f x)}

/-- Deterministic-task neighborhood `NearDetTask ε Tset` (migrating legacy `Near ε T`). -/
def NearDetTask (ε : ℝ≥0∞) (Tset : Set (X → Y)) : Region X Y O Θ U T D :=
  {s | ∃ f, (∀ x, s.world.task x = Measure.dirac (f x)) ∧
    distToSet s.world.population f Tset ≤ ε}

/-- Exact Markov-kernel task region. -/
def KernelTaskIn (K : Set (Kernel X Y)) : Region X Y O Θ U T D :=
  {s | s.world.task ∈ K}

/-- **Noisy Markov-kernel task neighborhood `NearTask ε K`**: `kernelDistToSet P κ K ≤ ε`. -/
def NearTask (ε : ℝ≥0∞) (K : Set (Kernel X Y)) : Region X Y O Θ U T D :=
  {s | kernelDistToSet s.world.population s.world.task K ≤ ε}

/-- Joint data-law TV neighborhood `NearWorldTV ε 𝒲`. -/
def NearWorldTV (ε : ℝ≥0∞) (𝒲 : Set (Measure (X × Y))) : Region X Y O Θ U T D :=
  {s | ⨅ ρ ∈ 𝒲, Metrics.tvDist s.world.dataLaw ρ ≤ ε}

/-- Joint data-law KL neighborhood `NearWorldKL ε 𝒲`. -/
def NearWorldKL (ε : ℝ≥0∞) (𝒲 : Set (Measure (X × Y))) : Region X Y O Θ U T D :=
  {s | ⨅ ρ ∈ 𝒲, InformationTheory.klDiv s.world.dataLaw ρ ≤ ε}

/-- Population integral-probability-metric neighborhood `NearPopulationIPM 𝒯 ε 𝔓`. -/
def NearPopulationIPM (𝒯 : TestClass X) (ε : ℝ≥0∞) (𝔓 : Set (Measure X)) :
    Region X Y O Θ U T D :=
  {s | ∃ (_ : IsFiniteMeasure s.world.population) (Q : Measure X) (_ : IsFiniteMeasure Q),
    Q ∈ 𝔓 ∧ ipmDist 𝒯 s.world.population Q ≤ ε}

/-- Population `1`-Wasserstein neighborhood `NearPopulationW1 ε 𝔓`. -/
def NearPopulationW1 [PseudoEMetricSpace X] (ε : ℝ≥0∞) (𝔓 : Set (Measure X)) :
    Region X Y O Θ U T D :=
  {s | ⨅ Q ∈ 𝔓, wasserstein1 s.world.population Q ≤ ε}

theorem NearDetTask.mono {Tset : Set (X → Y)} {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    (NearDetTask ε₁ Tset : Region X Y O Θ U T D) ⊆ NearDetTask ε₂ Tset :=
  fun _ ⟨f, hf, hd⟩ => ⟨f, hf, hd.trans hε⟩

theorem NearDetTask.mono_set {T₁ T₂ : Set (X → Y)} {ε : ℝ≥0∞} (h : T₁ ⊆ T₂) :
    (NearDetTask ε T₁ : Region X Y O Θ U T D) ⊆ NearDetTask ε T₂ :=
  fun _ ⟨f, hf, hd⟩ => ⟨f, hf, (distToSet_anti h).trans hd⟩

theorem taskIn_subset_nearDetTask_zero {Tset : Set (X → Y)} :
    (TaskIn Tset : Region X Y O Θ U T D) ⊆ NearDetTask 0 Tset :=
  fun _ ⟨f, hfT, hf⟩ => ⟨f, hf, (distToSet_of_mem hfT).le⟩

theorem taskIn_subset_nearDetTask {Tset : Set (X → Y)} (ε : ℝ≥0∞) :
    (TaskIn Tset : Region X Y O Θ U T D) ⊆ NearDetTask ε Tset :=
  taskIn_subset_nearDetTask_zero.trans (NearDetTask.mono bot_le)

theorem NearDetTask.nonempty {Tset : Set (X → Y)} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    {s : Setup X Y O Θ U T D} (hs : s ∈ NearDetTask ε Tset) :
    Tset.Nonempty := by
  obtain ⟨f, -, hd⟩ := hs
  by_contra hT
  rw [Set.not_nonempty_iff_eq_empty.mp hT, distToSet_empty] at hd
  exact hε (top_le_iff.mp hd)

theorem NearTask.mono {K : Set (Kernel X Y)} {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    (NearTask ε₁ K : Region X Y O Θ U T D) ⊆ NearTask ε₂ K :=
  fun _ hd => hd.trans hε

theorem NearTask.mono_set {K₁ K₂ : Set (Kernel X Y)} {ε : ℝ≥0∞} (h : K₁ ⊆ K₂) :
    (NearTask ε K₁ : Region X Y O Θ U T D) ⊆ NearTask ε K₂ :=
  fun _ hd => (kernelDistToSet_anti h).trans hd

theorem kernelTaskIn_subset_nearTask_zero {K : Set (Kernel X Y)} :
    (KernelTaskIn K : Region X Y O Θ U T D) ⊆ NearTask 0 K :=
  fun _ hs => (kernelDistToSet_of_mem hs).le

theorem kernelTaskIn_subset_nearTask {K : Set (Kernel X Y)} (ε : ℝ≥0∞) :
    (KernelTaskIn K : Region X Y O Θ U T D) ⊆ NearTask ε K :=
  kernelTaskIn_subset_nearTask_zero.trans (NearTask.mono bot_le)

theorem NearTask.nonempty {K : Set (Kernel X Y)} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    {s : Setup X Y O Θ U T D} (hs : s ∈ NearTask ε K) :
    K.Nonempty := by
  by_contra hK
  have h1 : kernelDistToSet s.world.population s.world.task K ≤ ε := hs
  rw [Set.not_nonempty_iff_eq_empty.mp hK, kernelDistToSet_empty] at h1
  exact hε (top_le_iff.mp h1)

/-- Deterministic-to-noisy neighborhood bridge under `[MeasurableEq Y]`: if every `g ∈ Tset` is
measurable, then `NearDetTask ε Tset` embeds into `NearTask ε` of the corresponding deterministic
kernels. -/
theorem nearDetTask_subset_nearTask_of_measurable [MeasurableEq Y]
    {Tset : Set (X → Y)} (hmeas : ∀ g ∈ Tset, Measurable g) (ε : ℝ≥0∞) :
    (NearDetTask ε Tset : Region X Y O Θ U T D) ⊆
      NearTask ε {κ : Kernel X Y | ∃ g ∈ Tset, ∀ x, κ x = Measure.dirac (g x)} := by
  intro s ⟨f, hf, hdist⟩
  refine le_trans ?_ hdist
  refine le_iInf₂ fun g hg => ?_
  let κg : Kernel X Y := Kernel.deterministic g (hmeas g hg)
  have hκg_mem : κg ∈ {κ : Kernel X Y | ∃ g ∈ Tset, ∀ x, κ x = Measure.dirac (g x)} :=
    ⟨g, hg, fun x => Kernel.deterministic_apply (hmeas g hg) x⟩
  have heq : kernelTaskDist s.world.population s.world.task κg = taskDist s.world.population f g :=
    kernelTaskDist_deterministic_of_measurableEq s.world.population hf
      (fun x => Kernel.deterministic_apply (hmeas g hg) x)
  rw [← heq]
  exact kernelDistToSet_le hκg_mem

theorem NearWorldTV.mono {𝒲 : Set (Measure (X × Y))} {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    (NearWorldTV ε₁ 𝒲 : Region X Y O Θ U T D) ⊆ NearWorldTV ε₂ 𝒲 :=
  fun _ hd => hd.trans hε

theorem NearWorldTV.mono_set {𝒲₁ 𝒲₂ : Set (Measure (X × Y))} {ε : ℝ≥0∞} (h : 𝒲₁ ⊆ 𝒲₂) :
    (NearWorldTV ε 𝒲₁ : Region X Y O Θ U T D) ⊆ NearWorldTV ε 𝒲₂ := by
  intro s hd
  change (⨅ ρ ∈ 𝒲₁, Metrics.tvDist s.world.dataLaw ρ) ≤ ε at hd
  change (⨅ ρ ∈ 𝒲₂, Metrics.tvDist s.world.dataLaw ρ) ≤ ε
  refine le_trans ?_ hd
  exact le_iInf₂ fun ρ hρ => iInf₂_le ρ (h hρ)

theorem NearWorldKL.mono {𝒲 : Set (Measure (X × Y))} {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    (NearWorldKL ε₁ 𝒲 : Region X Y O Θ U T D) ⊆ NearWorldKL ε₂ 𝒲 :=
  fun _ hd => hd.trans hε

theorem NearWorldKL.mono_set {𝒲₁ 𝒲₂ : Set (Measure (X × Y))} {ε : ℝ≥0∞} (h : 𝒲₁ ⊆ 𝒲₂) :
    (NearWorldKL ε 𝒲₁ : Region X Y O Θ U T D) ⊆ NearWorldKL ε 𝒲₂ := by
  intro s hd
  change (⨅ ρ ∈ 𝒲₁, InformationTheory.klDiv s.world.dataLaw ρ) ≤ ε at hd
  change (⨅ ρ ∈ 𝒲₂, InformationTheory.klDiv s.world.dataLaw ρ) ≤ ε
  refine le_trans ?_ hd
  exact le_iInf₂ fun ρ hρ => iInf₂_le ρ (h hρ)

theorem NearPopulationIPM.mono {𝒯 : TestClass X} {𝔓 : Set (Measure X)} {ε₁ ε₂ : ℝ≥0∞}
    (hε : ε₁ ≤ ε₂) :
    (NearPopulationIPM 𝒯 ε₁ 𝔓 : Region X Y O Θ U T D) ⊆ NearPopulationIPM 𝒯 ε₂ 𝔓 :=
  fun _ ⟨hP, Q, hQf, hQ, hd⟩ => ⟨hP, Q, hQf, hQ, hd.trans hε⟩

theorem NearPopulationIPM.anti_tests {𝒯 𝒯' : TestClass X} {𝔓 : Set (Measure X)} {ε : ℝ≥0∞}
    (h : 𝒯.tests ⊆ 𝒯'.tests) :
    (NearPopulationIPM 𝒯' ε 𝔓 : Region X Y O Θ U T D) ⊆ NearPopulationIPM 𝒯 ε 𝔓 :=
  fun _ ⟨hP, Q, hQf, hQ, hd⟩ => ⟨hP, Q, hQf, hQ, (ipmDist_mono h _ _).trans hd⟩

theorem NearPopulationW1.mono [PseudoEMetricSpace X] {𝔓 : Set (Measure X)} {ε₁ ε₂ : ℝ≥0∞}
    (hε : ε₁ ≤ ε₂) :
    (NearPopulationW1 ε₁ 𝔓 : Region X Y O Θ U T D) ⊆ NearPopulationW1 ε₂ 𝔓 :=
  fun _ hd => hd.trans hε

theorem NearPopulationW1.mono_set [PseudoEMetricSpace X] {𝔓₁ 𝔓₂ : Set (Measure X)}
    {ε : ℝ≥0∞} (h : 𝔓₁ ⊆ 𝔓₂) :
    (NearPopulationW1 ε 𝔓₁ : Region X Y O Θ U T D) ⊆ NearPopulationW1 ε 𝔓₂ := by
  intro s hd
  change (⨅ Q ∈ 𝔓₁, wasserstein1 s.world.population Q) ≤ ε at hd
  change (⨅ Q ∈ 𝔓₂, wasserstein1 s.world.population Q) ≤ ε
  refine le_trans ?_ hd
  exact le_iInf₂ fun Q hQ => iInf₂_le Q (h hQ)

end NearRegions

/-! ## Non-Commutativity of `Near` with Intersection & `MetricRegularity` -/

/-- **Formal Non-Commutativity of `Near` with Intersection (Honesty Invariant #8)**:
Even at finite `ε = 1 / 2`, `NearDetTask (1 / 2) A ∩ NearDetTask (1 / 2) B` is nonempty while
`NearDetTask (1 / 2) (A ∩ B)` is EMPTY (`A = {const true}`, `B = {const false}` on uniform
`Bool`, witnessed by `f = id`). -/
theorem near_inter_not_subset_inter_near :
    ∃ (A B : Set (Bool → Bool)) (s : BatchSetup Bool Bool Bool Unit Unit 0),
      s ∈ NearDetTask (1 / 2) A ∩ NearDetTask (1 / 2) B ∧
      s ∉ NearDetTask (1 / 2) (A ∩ B) := by
  let A : Set (Bool → Bool) := {fun _ => true}
  let B : Set (Bool → Bool) := {fun _ => false}
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  let s : BatchSetup Bool Bool Bool Unit Unit 0 :=
    { world :=
        { population := P
          task := Kernel.deterministic id measurable_id }
      sampling := Measure.dirac Fin.elim0
      model := fun _ x => x
      algorithm :=
        (DiscreteAlgorithm.mk (Measure.dirac ()) (fun _ _ _ => Measure.dirac ()) id).toAlgorithm
      loss := fun _ _ => 0 }
  refine ⟨A, B, s, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨id, fun x => Kernel.deterministic_apply measurable_id x, ?_⟩
    calc distToSet P id A
        ≤ taskDist P id (fun _ => true) := distToSet_le (Set.mem_singleton _)
      _ = P {b : Bool | b ≠ true} := rfl
      _ = P ({false} : Set Bool) := by
          congr 1; ext b; cases b <;> simp
      _ = 1 / 2 := by
          change uniformOn (Set.univ : Set Bool) ({false} : Set Bool) = 1 / 2
          rw [uniformOn_univ]
          simp
  · refine ⟨id, fun x => Kernel.deterministic_apply measurable_id x, ?_⟩
    calc distToSet P id B
        ≤ taskDist P id (fun _ => false) := distToSet_le (Set.mem_singleton _)
      _ = P {b : Bool | b ≠ false} := rfl
      _ = P ({true} : Set Bool) := by
          congr 1; ext b; cases b <;> simp
      _ = 1 / 2 := by
          change uniformOn (Set.univ : Set Bool) ({true} : Set Bool) = 1 / 2
          rw [uniformOn_univ]
          simp
  · intro hs
    have hhalf : ((1 : ℝ≥0∞) / 2) ≠ ⊤ := by
      rw [one_div]
      exact ENNReal.inv_ne_top.mpr two_ne_zero
    obtain ⟨g, hgA, hgB⟩ := NearDetTask.nonempty hhalf hs
    have ht : g true = true := congrFun hgA true
    have hf : g true = false := congrFun hgB true
    exact Bool.noConfusion (ht.symm.trans hf)

/-- Explicit **Metric Regularity / Hoffman Bound** predicate licensing intersection of `Near`
neighborhoods: ONLY under a proved `MetricRegularity` hypothesis may one deduce
`Near ε₁ A ∩ Near ε₂ B ⊆ Near (c * (ε₁ + ε₂)) (A ∩ B)`. -/
def MetricRegularity {α : Type*} (d : α → α → ℝ≥0∞) (A B : Set α) (c : ℝ≥0∞) : Prop :=
  ∀ x, (⨅ y ∈ A ∩ B, d x y) ≤ c * ((⨅ a ∈ A, d x a) + (⨅ b ∈ B, d x b))

/-- Sound intersection of metric neighborhoods under explicit `MetricRegularity`. -/
theorem near_inter_of_metricRegularity {α : Type*} {d : α → α → ℝ≥0∞} {A B : Set α}
    {c ε₁ ε₂ : ℝ≥0∞} (hreg : MetricRegularity d A B c)
    {x : α} (hA : (⨅ a ∈ A, d x a) ≤ ε₁) (hB : (⨅ b ∈ B, d x b) ≤ ε₂) :
    (⨅ y ∈ A ∩ B, d x y) ≤ c * (ε₁ + ε₂) :=
  (hreg x).trans (by gcongr)

/-- Noisy-task specialization: `NearTask ε₁ K₁ ∩ NearTask ε₂ K₂ ⊆ NearTask (c * (ε₁ + ε₂)) (K₁ ∩ K₂)`
when `kernelTaskDist s.world.population` obeys `MetricRegularity`. -/
theorem nearTask_inter_of_metricRegularity {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {K₁ K₂ : Set (Kernel X Y)} {c ε₁ ε₂ : ℝ≥0∞} {s : Setup X Y O Θ U T D}
    (hreg : MetricRegularity (kernelTaskDist s.world.population) K₁ K₂ c)
    (hs₁ : s ∈ NearTask ε₁ K₁) (hs₂ : s ∈ NearTask ε₂ K₂) :
    s ∈ NearTask (c * (ε₁ + ε₂)) (K₁ ∩ K₂) :=
  near_inter_of_metricRegularity hreg hs₁ hs₂

end OpenTheory.Assumptions.Lattice
