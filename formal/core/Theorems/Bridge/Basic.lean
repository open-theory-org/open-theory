import Objects.Setup
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Task
import Foundations.Probability.BinomialTail
import Problems.BridgeContract
import Mathlib.Probability.UniformOn

/-! # The Bridge: Local Checks, Violation Rates, and Local-to-Global Certificates

Layer 5 (`Theorems.Bridge.Basic`) grounds the local-check Bridge framework directly onto Layer 2–4
types (`Objects.Metrics.{taskDist, distToSet}`, `Objects.Setup`, `Assumptions.Lattice.{TaskIn,
NearDetTask}`, `Assumptions.World.Task`, `Foundations.Probability.BinomialTail`, and
`Problems.LocalToGlobalCert`):

1. A **local check** (`check : (A → B) → 𝒬 → Prop`) inspects the target `f` on one random query
   `q ~ Q`. Its **violation rate** is `rej Q check f = Q {q | ¬ check f q}`.
2. A **local-to-global** inequality (`LocalToGlobal P Q check R c`) bounds `distToSet P f R` by
   `c * rej Q check f`, and lifts directly into `Problems.LocalToGlobalCert` on both function space
   (`toLocalToGlobalCert`) and fixed-population deterministic `Setup` fibers (`toSetupCert`).
3. A **tester** draws `m` IID queries and accepts when at most `τ * m` fail (`Accepts`).
4. The five standard local checks (`linearityCheck`, `invarianceCheck`, `juntaCheck`,
   `symmetryCheck`, `lipschitzCheck`) with completeness proofs against `Assumptions.World.Task`,
   plus the counting form of `LocalToGlobal` under uniform laws on finite spaces.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Objects OpenTheory.Objects.Metrics OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World OpenTheory.Problems
open scoped ENNReal

namespace OpenTheory.Theorems.Bridge

variable {A B 𝒬 : Type*} [MeasurableSpace 𝒬]

/-! ## Local Checks, Rates, Testers, and `Problems.LocalToGlobalCert` -/

/-- Violation rate of the local check `check` at the target `f`, under the query law `Q`. -/
def rej (Q : Measure 𝒬) (check : (A → B) → 𝒬 → Prop) (f : A → B) : ℝ≥0∞ :=
  Q {q | ¬ check f q}

/-- **Local-to-global** with constant `c`: under the population `P`, every target is within
`c` times its violation rate of the target set `R`. -/
def LocalToGlobal [MeasurableSpace A] (P : Measure A) (Q : Measure 𝒬)
    (check : (A → B) → 𝒬 → Prop) (R : Set (A → B)) (c : ℝ≥0∞) : Prop :=
  ∀ f : A → B, distToSet P f R ≤ c * rej Q check f

/-- Number of failed queries among `qs` (the binomial count of `OpenTheory.BinomialTail`). -/
def violations (check : (A → B) → 𝒬 → Prop) (f : A → B) {m : ℕ} (qs : Fin m → 𝒬) : ℕ :=
  OpenTheory.BinomialTail.count {q | ¬ check f q} qs

/-- The tester with threshold `τ` accepts the queries `qs` when at most `τ * m` of them fail. -/
def Accepts (check : (A → B) → 𝒬 → Prop) (f : A → B) (τ : ℝ) {m : ℕ} (qs : Fin m → 𝒬) : Prop :=
  (violations check f qs : ℝ) ≤ τ * m

/-- Passing every query means violation rate zero. -/
theorem rej_eq_zero_of_forall {Q : Measure 𝒬} {check : (A → B) → 𝒬 → Prop} {f : A → B}
    (h : ∀ q, check f q) : rej Q check f = 0 := by
  simp [rej, h]

omit [MeasurableSpace 𝒬] in
/-- A target that passes every query is accepted on every query sequence (for `τ ≥ 0`). -/
theorem accepts_of_forall {check : (A → B) → 𝒬 → Prop} {f : A → B} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ query, check f query) {m : ℕ} (qs : Fin m → 𝒬) : Accepts check f τ qs := by
  have : violations check f qs = 0 := by
    classical
    simp [violations, OpenTheory.BinomialTail.count, OpenTheory.BinomialTail.hits, h]
  rw [Accepts, this, Nat.cast_zero]
  positivity

/-- Local-to-global is monotone in the constant. -/
theorem LocalToGlobal.mono_const [MeasurableSpace A] {P : Measure A} {Q : Measure 𝒬}
    {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c c' : ℝ≥0∞}
    (h : LocalToGlobal P Q check R c) (hc : c ≤ c') : LocalToGlobal P Q check R c' :=
  fun f => (h f).trans (by gcongr)

/-- Local-to-global passes to a larger target set. -/
theorem LocalToGlobal.mono_set [MeasurableSpace A] {P : Measure A} {Q : Measure 𝒬}
    {check : (A → B) → 𝒬 → Prop} {R R' : Set (A → B)} {c : ℝ≥0∞}
    (h : LocalToGlobal P Q check R c) (hR : R ⊆ R') : LocalToGlobal P Q check R' c :=
  fun f => (distToSet_anti hR).trans (h f)

/-- Lift any `LocalToGlobal` inequality with exact-region completeness and finite query measure `Q`
into a typed `Problems.LocalToGlobalCert` on function space `A → B`. -/
def LocalToGlobal.toLocalToGlobalCert [MeasurableSpace A] {P : Measure A} {Q : Measure 𝒬}
    [IsFiniteMeasure Q] {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c)
    (hcomp : ∀ f ∈ R, rej Q check f = 0) :
    LocalToGlobalCert (A → B) R (fun ε => {f | distToSet P f R ≤ ε}) where
  violationRate := fun f => (rej Q check f).toReal
  modulus := fun τ => c * ENNReal.ofReal τ
  exact_zero := fun f hf => by simp [hcomp f hf]
  local_to_global := fun f τ hτ => by
    change distToSet P f R ≤ c * ENNReal.ofReal τ
    refine (hL f).trans ?_
    have hrej : rej Q check f ≤ ENNReal.ofReal τ := by
      unfold rej
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
      exact ENNReal.ofReal_le_ofReal hτ
    exact mul_le_mul_right hrej c

/-- Subtype of `Setup` instances sharing population `P` with a deterministic task kernel, used as
the exact fiber for lifting function-level local checks onto `Objects.Setup`. -/
abbrev DetSetupFiber (A B O Θ U T D : Type*) [Zero T]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace D]
    (P : Measure A) :=
  {s : Setup A B O Θ U T D // s.world.population = P ∧ ∃ f : A → B, Task.Deterministic s.world.task f}

/-- Extract the unique deterministic target of a fiber element (under `[Nonempty A]` /
`[MeasurableSingletonClass B]`, or simply `Classical.choose`). -/
def DetSetupFiber.target {A B O Θ U T D : Type*} [Zero T]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace D]
    {P : Measure A} (s : DetSetupFiber A B O Θ U T D P) : A → B :=
  s.property.2.choose

theorem DetSetupFiber.deterministic_target {A B O Θ U T D : Type*} [Zero T]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace D]
    {P : Measure A} (s : DetSetupFiber A B O Θ U T D P) :
    Task.Deterministic s.val.world.task s.target :=
  s.property.2.choose_spec

/-- On a fixed-population deterministic `Setup` fiber, every `LocalToGlobal` inequality with
exact-region completeness inhabits `Problems.LocalToGlobalCert` mapping `TaskIn R` into
`NearDetTask (c * ENNReal.ofReal τ) R`. -/
def LocalToGlobal.toSetupCert {A B O Θ U T D : Type*} [Zero T]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSpace D]
    {P : Measure A} {Q : Measure 𝒬} [IsFiniteMeasure Q]
    {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c)
    (hcomp : ∀ f ∈ R, rej Q check f = 0) :
    LocalToGlobalCert (DetSetupFiber A B O Θ U T D P)
      {s | s.val ∈ (TaskIn R : Region A B O Θ U T D)}
      (fun ε => {s | s.val ∈ (NearDetTask ε R : Region A B O Θ U T D)}) where
  violationRate := fun s => (rej Q check s.target).toReal
  modulus := fun τ => c * ENNReal.ofReal τ
  exact_zero := fun s hs => by
    obtain ⟨f, hfR, hfdet⟩ := hs
    have heq : s.target = f := by
      funext x
      have hdirac : Measure.dirac (s.target x) = Measure.dirac (f x) :=
        (s.deterministic_target x).symm.trans (hfdet x)
      by_contra hne
      have h1 := congrArg (fun μ : Measure B => μ {s.target x}) hdirac
      simp [Measure.dirac_apply' _ (measurableSet_singleton (s.target x)), Ne.symm hne] at h1
    rw [heq, hcomp f hfR, ENNReal.toReal_zero]
  local_to_global := fun s τ hτ => by
    refine ⟨s.target, s.deterministic_target, ?_⟩
    rw [s.property.1]
    refine (hL s.target).trans ?_
    have hrej : rej Q check s.target ≤ ENNReal.ofReal τ := by
      unfold rej
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
      exact ENNReal.ofReal_le_ofReal hτ
    exact mul_le_mul_right hrej c

/-! ## Standard Local Checks and Completeness Against `Assumptions.World.Task` -/

/-- **Linearity** (BLR triple): `f x + f y = f (x + y)` on the query `(x, y)`. -/
def linearityCheck {V W : Type*} [Add V] [Add W] (f : V → W) (q : V × V) : Prop :=
  f q.1 + f q.2 = f (q.1 + q.2)

theorem linearityCheck_of_isAddHom {V W : Type*} [AddZeroClass V] [AddZeroClass W] {f : V → W}
    (hf : Task.IsAddHom f) (q : V × V) : linearityCheck f q := by
  obtain ⟨φ, rfl⟩ := hf
  exact (map_add φ q.1 q.2).symm

/-- **Invariance**: `f (g • x) = f x` on the query `(x, g)`. -/
def invarianceCheck {X Y G : Type*} (act : G → X → X) (f : X → Y) (q : X × G) : Prop :=
  f (act q.2 q.1) = f q.1

theorem invarianceCheck_of_invariant {X Y G : Type*} {act : G → X → X} {f : X → Y}
    (hf : Task.Invariant act f) (q : X × G) : invarianceCheck act f q :=
  hf q.2 q.1

/-- **Junta**: re-setting a coordinate `i ∉ J` to the value `r` does not change `f`, on the query
`(x, i, r)`. -/
def juntaCheck {ι R Y : Type*} [DecidableEq ι] (J : Finset ι) (f : (ι → R) → Y)
    (q : (ι → R) × ι × R) : Prop :=
  q.2.1 ∈ J ∨ f (Function.update q.1 q.2.1 q.2.2) = f q.1

theorem juntaCheck_of_junta {ι R Y : Type*} [DecidableEq ι] {J : Finset ι} {f : (ι → R) → Y}
    (hf : Task.Junta J f) (q : (ι → R) × ι × R) : juntaCheck J f q := by
  by_cases hi : q.2.1 ∈ J
  · exact Or.inl hi
  · refine Or.inr (hf _ _ fun j hj => ?_)
    rw [Function.update_of_ne (by rintro rfl; exact hi hj)]

/-- **Symmetry**: permuting the coordinates by `σ` does not change `f`, on the query `(x, σ)`.
It is the invariance check for the action of `Equiv.Perm ι` by reindexing. -/
def symmetryCheck {ι R Y : Type*} (f : (ι → R) → Y) (q : (ι → R) × Equiv.Perm ι) : Prop :=
  invarianceCheck (fun (σ : Equiv.Perm ι) (x : ι → R) => x ∘ σ) f q

theorem symmetryCheck_of_invariant {ι R Y : Type*} {f : (ι → R) → Y}
    (hf : Task.Invariant (fun (σ : Equiv.Perm ι) (x : ι → R) => x ∘ σ) f)
    (q : (ι → R) × Equiv.Perm ι) : symmetryCheck f q :=
  invarianceCheck_of_invariant hf q

/-- **Lipschitz at the scale of the query law**: `dist (f x) (f x') ≤ L * dist x x'` on the query
`(x, x')`. -/
def lipschitzCheck {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (L : NNReal)
    (f : X → Y) (q : X × X) : Prop :=
  dist (f q.1) (f q.2) ≤ L * dist q.1 q.2

theorem lipschitzCheck_of_lipschitz {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {L : NNReal} {f : X → Y} (hf : Task.Lipschitz L f) (q : X × X) : lipschitzCheck L f q :=
  hf.dist_le_mul q.1 q.2

/-! ## Counting Form Under Uniform Laws -/

section Counting

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Under the uniform law on a finite space, the measure of `{x | p x}` is its counting rate. -/
theorem uniformOn_univ_setOf (p : Ω → Prop) [DecidablePred p] :
    uniformOn (Set.univ : Set Ω) {x | p x} =
      ENNReal.ofReal ((#(univ.filter p) : ℝ) / Fintype.card Ω) := by
  have hset : {x | p x} = ((univ.filter p : Finset Ω) : Set Ω) := by ext; simp
  rw [uniformOn_univ, hset, Measure.count_apply_finset]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · have : #(univ.filter p) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
    simp [this, h0]
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]

/-- The task distance under the uniform population is the disagreement rate. -/
theorem taskDist_uniformOn {Y : Type*} (f g : Ω → Y) [DecidablePred fun x => f x ≠ g x] :
    taskDist (uniformOn (Set.univ : Set Ω)) f g =
      ENNReal.ofReal ((#(univ.filter fun x => f x ≠ g x) : ℝ) / Fintype.card Ω) :=
  uniformOn_univ_setOf _

/-- The violation rate under the uniform query law is the counting rate of failed queries. -/
theorem rej_uniformOn {A B : Type*} (check : (A → B) → Ω → Prop) (f : A → B)
    [DecidablePred fun q => ¬ check f q] :
    rej (uniformOn (Set.univ : Set Ω)) check f =
      ENNReal.ofReal ((#(univ.filter fun q => ¬ check f q) : ℝ) / Fintype.card Ω) :=
  uniformOn_univ_setOf _

open scoped Classical in
/-- **Counting form of local-to-global.** A combinatorial statement "every `f` has some `g ∈ R`
whose disagreement rate is at most `c` times the rate of failed queries" (uniform laws) is
`LocalToGlobal` with constant `c`. -/
theorem localToGlobal_of_counting {A B : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {check : (A → B) → Ω → Prop} {R : Set (A → B)} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ f : A → B, ∃ g ∈ R,
      (#(univ.filter fun x => f x ≠ g x) : ℝ) / Fintype.card A ≤
        c * ((#(univ.filter fun q => ¬ check f q) : ℝ) / Fintype.card Ω)) :
    LocalToGlobal (uniformOn (Set.univ : Set A)) (uniformOn (Set.univ : Set Ω)) check R
      (ENNReal.ofReal c) := by
  classical
  intro f
  obtain ⟨g, hgR, hfg⟩ := h f
  refine (distToSet_le hgR).trans ?_
  rw [taskDist_uniformOn, rej_uniformOn, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal hfg

end Counting

end OpenTheory.Theorems.Bridge
