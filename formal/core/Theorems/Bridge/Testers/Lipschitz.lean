import Theorems.Bridge.Tester
import Assumptions.World.Task
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Local-to-Global for Lipschitz Targets (`Theorems/Bridge/Testers/Lipschitz.lean`)

Layer 5 (`Theorems.Bridge.Testers.Lipschitz`) upgrades legacy `Bridge/Lipschitz.lean` directly
onto `Assumptions.World.Task.Lipschitz`, `Objects.Metrics.distToSet`, `Problems.LocalToGlobalCert`,
and `Problems.BlackBoxTesterCert` at `AccessModel.queries`:

Under the uniform population on a finite pseudometric space `X` with `N = |X|` points and uniform
query pairs, the McShane extension (`LipschitzOnWith.extend_real`) proves local-to-global with
constant `c = N`:

  `distToSet P f (lipschitzSet X L) ≤ N * rej (uniform pairs) (lipschitzCheck L) f`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Objects.Metrics OpenTheory.Assumptions.World OpenTheory.Problems
open OpenTheory.Theorems.Bridge
open scoped ENNReal NNReal Classical

namespace OpenTheory.Theorems.Bridge.Testers.Lipschitz

variable {X : Type*} [PseudoMetricSpace X] [Fintype X]

/-- The `L`-Lipschitz real targets: the region of `Task.Lipschitz L`. -/
def lipschitzSet (X : Type*) [PseudoMetricSpace X] (L : ℝ≥0) : Set (X → ℝ) :=
  {g | Task.Lipschitz L g}

/-- The inputs that belong to a violated pair. -/
def violators (L : ℝ≥0) (f : X → ℝ) : Finset X :=
  univ.filter fun x => ∃ x', ¬ lipschitzCheck L f (x, x')

/-- **Counting form.** Some `L`-Lipschitz target disagrees with `f` on at most as many inputs as
there are violated pairs. -/
theorem exists_lipschitz_card_le (L : ℝ≥0) (f : X → ℝ) :
    ∃ g ∈ lipschitzSet X L,
      (univ.filter fun x => f x ≠ g x).card ≤
        (univ.filter fun q : X × X => ¬ lipschitzCheck L f q).card := by
  set V := violators L f
  have hon : LipschitzOnWith L f (↑V : Set X)ᶜ := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx x' _ => ?_
    by_contra h
    exact hx (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', h⟩))
  obtain ⟨g, hg, hfg⟩ := hon.extend_real
  refine ⟨g, hg, ?_⟩
  calc #(univ.filter fun x => f x ≠ g x) ≤ #V := by
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_filter] at hx
        by_contra hxV
        exact hx.2 (hfg (Finset.mem_coe.not.mpr hxV))
    _ ≤ #(univ.filter fun q : X × X => ¬ lipschitzCheck L f q) := by
        let pick : X → X × X := fun x =>
          if h : ∃ x', ¬ lipschitzCheck L f (x, x') then (x, h.choose) else (x, x)
        refine Finset.card_le_card_of_injOn pick (fun x hx => ?_) fun x _ y _ hxy => ?_
        · have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, pick]
          split_ifs
          exact h.choose_spec
        · have := congrArg Prod.fst hxy
          simp only [pick] at this
          split_ifs at this <;> exact this

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Local-to-global for Lipschitz targets, constant `N`.** -/
theorem lipschitz_localToGlobal (L : ℝ≥0) :
    LocalToGlobal (uniformOn (Set.univ : Set X)) (uniformOn (Set.univ : Set (X × X)))
      (lipschitzCheck L) (lipschitzSet X L) (ENNReal.ofReal (Fintype.card X)) := by
  refine localToGlobal_of_counting (by positivity) fun f => ?_
  obtain ⟨g, hg, hcard⟩ := exists_lipschitz_card_le L f
  refine ⟨g, hg, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hN
  · simp [h0]
  have hN' : (0 : ℝ) < Fintype.card X := by exact_mod_cast hN
  rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ hN']
  convert (by exact_mod_cast hcard :
    (#(univ.filter fun x => f x ≠ g x) : ℝ) ≤ #(univ.filter fun q : X × X => ¬ lipschitzCheck L f q))
    using 1
  field_simp

/-- **The bridge theorem for Lipschitz targets.** -/
theorem locate_lipschitz [Nonempty X] (L : ℝ≥0) (f : X → ℝ) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    StatLean.StatisticalLearning.sampleLaw (uniformOn (Set.univ : Set (X × X))) m
        {qs | Accepts (lipschitzCheck L) f τ qs ∧
          ENNReal.ofReal (Fintype.card X) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set X)) f (lipschitzSet X L)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate (Q := uniformOn (Set.univ : Set (X × X))) (lipschitz_localToGlobal L) (f := f)
    (Set.toFinite _).measurableSet ht m

/-- `Problems.LocalToGlobalCert` for `L`-Lipschitz targets on finite pseudometric spaces. -/
def lipschitzLocalToGlobalCert [Nonempty X] (L : ℝ≥0) :
    LocalToGlobalCert (X → ℝ) (lipschitzSet X L)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set X)) f (lipschitzSet X L) ≤ ε}) :=
  (lipschitz_localToGlobal (X := X) L).toLocalToGlobalCert
    (fun _ hf => rej_eq_zero_of_forall (lipschitzCheck_of_lipschitz hf))

/-- `Problems.BlackBoxTesterCert` at `AccessModel.queries` for `L`-Lipschitz targets on finite
pseudometric spaces. -/
def lipschitzTesterCert [Nonempty X] (L : ℝ≥0) (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (X → ℝ) (Fin m₀ → (X × X) × Bool)
      (lipschitzSet X L)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set X)) f (lipschitzSet X L) ≤ ε}) :=
  localCheckTesterCert (lipschitz_localToGlobal (X := X) L)
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall (lipschitzCheck_of_lipschitz hf))
    m₀ τ₀ hτ₀

/-- `L`-Lipschitz real targets on a nonempty finite pseudometric space are
`Problems.IsBlackBoxTestable` at `AccessModel.queries` (contrasting sharply with the atomless `ℝ`
`AccessModel.samples` no-go in `Theorems.Bridge.Impossibility`). -/
theorem lipschitz_isBlackBoxTestable {X : Type} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (L : ℝ≥0) (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries (lipschitzSet X L)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set X)) f (lipschitzSet X L) ≤ ε}) :=
  ⟨Fin m₀ → (X × X) × Bool, inferInstance, lipschitzTesterCert (X := X) L m₀ τ₀ hτ₀, le_rfl⟩

end OpenTheory.Theorems.Bridge.Testers.Lipschitz
