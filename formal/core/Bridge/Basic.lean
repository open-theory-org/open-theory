import Assumptions.Near
import Foundations.Probability.BinomialTail
import Mathlib.Probability.UniformOn

/-! # The bridge: local checks, violation rates and local-to-global theorems

The atlas places theorems on regions of the assumption space (`Assumptions.Region`). The bridge
answers the converse question: **is this real task in region `R`?** It cannot be answered
exactly from finitely many queries, but it can be answered up to the task distance of
`Assumptions.Near`, in three steps:

1. A **local check** (`check : (A → B) → 𝒬 → Prop`) looks at the target `f` on one random query
   `q ~ Q` (a pair `(x, y)` for linearity, `(x, g)` for invariance, …). Its **violation rate**
   is `rej Q check f = Q {q | ¬ check f q}`. Every target of the region passes every query
   (*completeness*, the lemmas `*_rej_eq_zero` below).
2. A **local-to-global** theorem (`LocalToGlobal P Q check R c`) says that a small violation
   rate forces a small distance to the region: `distToSet P f R ≤ c * rej Q check f`. This is
   the property-specific mathematics: BLR for linearity (`Bridge.Linearity`, `c = 1`),
   orbit-plurality for invariance (`Bridge.Invariance`, `c = 1`).
3. A **tester** draws `m` IID queries and accepts when at most `τ m` of them fail
   (`Accepts`). Hoeffding makes the empirical violation count concentrate (`Bridge.Tester`),
   and with step 2 this gives the bridge theorem `Bridge.locate`: acceptance certifies
   membership in `Near (c (τ + t)) R` except with probability `exp (-2 m t²)`.

This file holds the definitions shared by all checks, the five standard checks with their
completeness, and the counting form of `LocalToGlobal` under uniform laws on finite spaces
(the form in which combinatorial local-to-global theorems such as BLR are proved). -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace OpenTheory.Bridge

open Assumptions

variable {A B 𝒬 : Type*} [MeasurableSpace 𝒬]

/-! ## Local checks, rates and testers -/

/-- Violation rate of the local check `check` at the target `f`, under the query law `Q`. -/
def rej (Q : Measure 𝒬) (check : (A → B) → 𝒬 → Prop) (f : A → B) : ℝ≥0∞ :=
  Q {q | ¬ check f q}

/-- **Local-to-global** with constant `c`: under the population `P`, every target is within
`c` times its violation rate of the target set `R`. This is the property-specific ingredient
of the bridge. -/
def LocalToGlobal [MeasurableSpace A] (P : Measure A) (Q : Measure 𝒬)
    (check : (A → B) → 𝒬 → Prop) (R : Set (A → B)) (c : ℝ≥0∞) : Prop :=
  ∀ f : A → B, distToSet P f R ≤ c * rej Q check f

/-- Number of failed queries among `qs` (the binomial count of `Foundations.BinomialTail`). -/
def violations (check : (A → B) → 𝒬 → Prop) (f : A → B) {m : ℕ} (qs : Fin m → 𝒬) : ℕ :=
  BinomialTail.count {q | ¬ check f q} qs

/-- The tester with threshold `τ` accepts the queries `qs` when at most `τ m` of them fail. -/
def Accepts (check : (A → B) → 𝒬 → Prop) (f : A → B) (τ : ℝ) {m : ℕ} (qs : Fin m → 𝒬) :
    Prop :=
  (violations check f qs : ℝ) ≤ τ * m

/-- Passing every query means violation rate zero. -/
theorem rej_eq_zero_of_forall {Q : Measure 𝒬} {check : (A → B) → 𝒬 → Prop} {f : A → B}
    (h : ∀ q, check f q) : rej Q check f = 0 := by
  simp [rej, h]

omit [MeasurableSpace 𝒬] in
/-- A target that passes every query is accepted on every query sequence (for `τ ≥ 0`). -/
theorem accepts_of_forall {check : (A → B) → 𝒬 → Prop} {f : A → B} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ q, check f q) {m : ℕ} (qs : Fin m → 𝒬) : Accepts check f τ qs := by
  have : violations check f qs = 0 := by
    classical
    simp [violations, BinomialTail.count, BinomialTail.hits, h]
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

/-! ## Standard checks and their completeness -/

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

/-- **Lipschitz at the scale of the query law**: `dist (f x) (f x') ≤ L dist x x'` on the query
`(x, x')`. The query law fixes the scale (for example, pairs at distance at most `r`). -/
def lipschitzCheck {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (L : NNReal)
    (f : X → Y) (q : X × X) : Prop :=
  dist (f q.1) (f q.2) ≤ L * dist q.1 q.2

theorem lipschitzCheck_of_lipschitz {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {L : NNReal} {f : X → Y} (hf : Task.Lipschitz L f) (q : X × X) : lipschitzCheck L f q :=
  hf.dist_le_mul q.1 q.2

/-! ## Counting form under uniform laws -/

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
`LocalToGlobal` with constant `c`. (Decidability of the filters is classical.) -/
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

end OpenTheory.Bridge
