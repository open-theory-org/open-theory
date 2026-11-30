import Bridge.Tester
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Local-to-global for Lipschitz targets

The task primitive `Task.Lipschitz L` is tested locally by `Bridge.lipschitzCheck`: draw a pair
`(x, x')` and check `|f x - f x'| ≤ L · dist x x'`. This file proves the local-to-global theorem
for real-valued targets on a finite input space with `N` points, under the uniform population and
uniform pairs, with the constant `c = N`:

  `distToSet P f {L-Lipschitz targets} ≤ N · rej (uniform pairs) lipschitzCheck f`.

**Proof (McShane extension).** Let `V` be the inputs that belong to some violated pair. On the
complement of `V` every pair passes the check, so `f` is `L`-Lipschitz there, and Mathlib's
McShane extension (`LipschitzOnWith.extend_real`) gives an `L`-Lipschitz `g` on the whole space
that agrees with `f` off `V`. Hence `P {f ≠ g} ≤ |V| / N`. Each point of `V` is the first
coordinate of a distinct violated pair, so `|V| ≤ #violated pairs = N² · rej`.

The constant grows with the size of the input space. Sharper constants exist for particular
domains and query laws in the property-testing literature (for example, the hypercube and the
line). They need structure that this generic argument does not use, and are not formalized here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical

namespace OpenTheory.Bridge.Lipschitz

open Assumptions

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
      #(univ.filter fun x => f x ≠ g x) ≤ #(univ.filter fun q : X × X => ¬ lipschitzCheck L f q) := by
  set V := violators L f
  -- off `V` the check never fails, so `f` is `L`-Lipschitz there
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
        -- each violator `x` gives the violated pair `(x, x')` for a chosen `x'`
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

/-- **Local-to-global for Lipschitz targets, constant `N`.** Under the uniform population on a
finite pseudometric space with `N` points and uniform query pairs, the distance from a real
target to the `L`-Lipschitz targets is at most `N` times the violation rate of
`lipschitzCheck L`. -/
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

/-- **The bridge theorem for Lipschitz targets.** The tester of `lipschitzCheck L` with threshold
`τ` accepts while `f` is farther than `N (τ + t)` from every `L`-Lipschitz target with probability
at most `exp (-2 m t²)`. -/
theorem locate_lipschitz [Nonempty X] (L : ℝ≥0) (f : X → ℝ) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    StatLean.StatisticalLearning.sampleLaw (uniformOn (Set.univ : Set (X × X))) m
        {qs | Accepts (lipschitzCheck L) f τ qs ∧
          ENNReal.ofReal (Fintype.card X) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set X)) f (lipschitzSet X L)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate (Q := uniformOn (Set.univ : Set (X × X))) (lipschitz_localToGlobal L) (f := f)
    (Set.toFinite _).measurableSet ht m

end OpenTheory.Bridge.Lipschitz
