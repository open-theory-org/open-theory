import Bridge.Tester
import Bridge.Invariance
import Bridge.Junta
import Bridge.LinearityZMod
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Bridge instances: juntas, finite-group additivity, modular addition and coordinate symmetry

This file plugs the remaining local-to-global theorems of `Bridge.*` into the generic tester and
bridge interface of `Bridge.Basic` and `Bridge.Tester` (mirroring `linearity_localToGlobal` and
`locate_linearity` in `Bridge.Tester`):

1. **Juntas** (`flipCheck`, `junta_localToGlobal`, `locate_junta`): on the Boolean hypercube
   `ι → ZMod 2`, `Bridge.Basic.juntaCheck` resamples a coordinate `i ∈ ι` to a fresh value `r`,
   whereas `Bridge.Junta.flipRej` flips a coordinate `i ∈ Jᶜ`. We define `flipCheck` on the query
   space `(ι → ZMod 2) × {i : ι // i ∉ J}` with the uniform query law so that its violation rate
   equals `Junta.flipRej`, yielding `LocalToGlobal` with constant `|Jᶜ| / 2` and `locate_junta`.
2. **Additivity over finite abelian groups and modular addition** (`locate_of_lt`,
   `localToGlobal_zmod_of_lt`, `locate_zmod`, `modularAddition_localToGlobal_of_lt`,
   `locate_modularAddition`): `Bridge.LinearityZMod.blr` requires `rej f < 1 / 6` and yields the
   constant `(3 - √5) / 2`. We prove a generic thresholded bridge theorem `locate_of_lt`: whenever
   `τ + t ≤ θ`, targets with `rej f ≥ θ` already have `rej f ≥ τ + t`, so the tester accepts them
   with probability at most `exp (-2 m (θ - τ)²) ≤ exp (-2 m t²)`, combining both regimes into the
   single Hoeffding tail `exp (-2 m t²)`. Instantiating at `θ = 1 / 6` gives `locate_zmod` (for
   any finite abelian group `G` and abelian target `A`, in particular `ZMod p`) and
   `locate_modularAddition` for the grokking task `Assumptions.Instances.ModularAddition`.
3. **Coordinate symmetry** (`symmetry_distToSet_le_rej`, `symmetry_localToGlobal`,
   `locate_symmetry`, plus `SMulInvariantMeasure` for IID product laws `Measure.pi` and uniform
   laws `uniformOn`): `Equiv.Perm ι` acts on the right on `ι → R` by `x ∘ σ`, which is Mathlib's
   left action of the domain-action group `(Equiv.Perm ι)ᵈᵐᵃ` (`DomMulAct (Equiv.Perm ι)`).
   Applying `Bridge.Invariance` to this group yields local-to-global with constant `1` for
   `Bridge.Basic.symmetryCheck` and `locate_symmetry` under any permutation-invariant population
   (in particular `Measure.pi (fun _ => μ)` and `uniformOn Set.univ`). -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open scoped ENNReal

namespace OpenTheory.Bridge

open Assumptions

/-- Two filters by equivalent predicates agree, whatever their decidability instances. -/
private theorem filter_congr_inst {α : Type*} (s : Finset α) {p q : α → Prop}
    {_ : DecidablePred p} {_ : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    s.filter p = s.filter q := by
  ext x
  simp [h x]

/-! ## 1. Juntas on the Boolean hypercube -/

section Junta

open scoped Classical

/-- **Junta flip check**: flipping a coordinate `i ∉ J` does not change `f`, on the query
`(x, i)` with `i ∉ J`. Unlike `Bridge.juntaCheck` (which resamples an arbitrary coordinate in `ι`
to a fresh value `r`), `flipCheck` has the exact query law of `Bridge.Junta.flipRej`. -/
def flipCheck {ι B : Type*} (J : Finset ι) (f : (ι → ZMod 2) → B)
    (q : (ι → ZMod 2) × {i : ι // i ∉ J}) : Prop :=
  f (Junta.flipAt q.2.1 q.1) = f q.1

/-- Completeness of `flipCheck`: every junta on `J` passes every flip query. -/
theorem flipCheck_of_junta {ι B : Type*} {J : Finset ι} {f : (ι → ZMod 2) → B}
    (hf : Task.Junta J f) (q : (ι → ZMod 2) × {i : ι // i ∉ J}) : flipCheck J f q :=
  hf _ _ fun j hj => by
    have hne : j ≠ q.2.1 := fun h => q.2.2 (h ▸ hj)
    simp [Junta.flipAt, Function.update_of_ne hne]

variable {ι B : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Under the uniform query law on `(ι → ZMod 2) × {i // i ∉ J}`, the violation rate of
`flipCheck J` equals `Bridge.Junta.flipRej J`. -/
theorem rej_flipCheck (J : Finset ι) (f : (ι → ZMod 2) → B) :
    rej (uniformOn (Set.univ : Set ((ι → ZMod 2) × {i : ι // i ∉ J}))) (flipCheck J) f =
      ENNReal.ofReal (Junta.flipRej J f) := by
  rw [rej_uniformOn, Junta.flipRej]
  congr 1
  have hcard_sub : Fintype.card {i : ι // i ∉ J} = Jᶜ.card := by
    rw [Fintype.card_subtype_compl, Finset.card_compl, Fintype.card_coe]
  have hcard_num :
      #(univ.filter fun q : (ι → ZMod 2) × {i : ι // i ∉ J} => ¬ flipCheck J f q) =
        ((univ ×ˢ Jᶜ).filter fun p : (ι → ZMod 2) × ι =>
          f (Junta.flipAt p.2 p.1) ≠ f p.1).card := by
    refine Finset.card_bij (fun q _ => (q.1, q.2.1)) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr q.2.2⟩, hq.2⟩
    · intro q₁ _ q₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h1 (Subtype.ext h2)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      refine ⟨(p.1, ⟨p.2, hp.1.2⟩), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp.2⟩
  rw [hcard_num, Fintype.card_prod, hcard_sub, Nat.cast_mul]

/-- **Junta local-to-global**: under the uniform population on `ι → ZMod 2` and the uniform flip
query law on `(ι → ZMod 2) × {i // i ∉ J}`, `flipCheck J` satisfies `LocalToGlobal` for
`Task.Junta J` with constant `|Jᶜ| / 2`. -/
theorem junta_localToGlobal (J : Finset ι) :
    LocalToGlobal (uniformOn (Set.univ : Set (ι → ZMod 2)))
      (uniformOn (Set.univ : Set ((ι → ZMod 2) × {i : ι // i ∉ J})))
      (flipCheck J) {g : (ι → ZMod 2) → B | Task.Junta J g}
      (ENNReal.ofReal ((Jᶜ.card : ℝ) / 2)) := by
  intro f
  obtain ⟨g, hg, hdist⟩ := Junta.exists_junta_dist_le J f
  refine (distToSet_le hg).trans ?_
  rw [taskDist_uniformOn, rej_flipCheck, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [Junta.dist, filter_congr_inst univ fun _ => Iff.rfl] using hdist

/-- **The bridge theorem for juntas**: when `Jᶜ` is nonempty, the flip-check tester with threshold
`τ` accepts while `f` is farther than `(|Jᶜ| / 2) (τ + t)` from every junta on `J` with
probability at most `exp (-2 m t²)`. -/
theorem locate_junta {J : Finset ι} (hJ : Jᶜ.Nonempty) (f : (ι → ZMod 2) → B) {τ t : ℝ}
    (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set ((ι → ZMod 2) × {i : ι // i ∉ J}))) m
        {qs | Accepts (flipCheck J) f τ qs ∧
          ENNReal.ofReal ((Jᶜ.card : ℝ) / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ι → ZMod 2))) f {g | Task.Junta J g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have : Nonempty {i : ι // i ∉ J} := by
    obtain ⟨i, hi⟩ := hJ
    exact ⟨⟨i, by simpa using hi⟩⟩
  exact locate (Q := uniformOn (Set.univ : Set ((ι → ZMod 2) × {i : ι // i ∉ J}))) (τ := τ)
    (junta_localToGlobal J) (f := f) (Set.toFinite _).measurableSet ht m

end Junta

/-! ## 2. Thresholded bridge theorem, finite-group additivity and modular addition -/

section Threshold

variable {A B 𝒬 : Type*} [MeasurableSpace A] [MeasurableSpace 𝒬]
  {P : Measure A} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
  {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c : ℝ≥0∞} {θ : ℝ}

/-- **Thresholded bridge theorem.** Suppose a target `f` satisfies local-to-global whenever its
violation rate is strictly below `θ`. Then for any `t ≥ 0` with `τ + t ≤ θ`, the tester with
threshold `τ` accepts while `f` is farther than `c (τ + t)` from `R` with probability at most
`exp (-2 m t²)`. (If `rej f ≥ θ`, then `rej f ≥ τ + t` already holds directly, so soundness gives
`≤ exp (-2 m (θ - τ)²) ≤ exp (-2 m t²)`.) -/
theorem locate_of_lt {f : A → B}
    (hL : rej Q check f < ENNReal.ofReal θ → distToSet P f R ≤ c * rej Q check f)
    (hE : MeasurableSet {q | ¬ check f q}) {τ t : ℝ} (ht : 0 ≤ t) (hθ : τ + t ≤ θ) (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) < distToSet P f R} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  by_cases hfar : c * ENNReal.ofReal (τ + t) < distToSet P f R
  · simp only [hfar, and_true]
    refine accept_le hE ht ?_ m
    by_cases hrej : rej Q check f < ENNReal.ofReal θ
    · have hlt : ENNReal.ofReal (τ + t) < rej Q check f := by
        by_contra hle
        exact (lt_of_lt_of_le hfar (hL hrej)).not_ge (by gcongr; exact not_lt.mp hle)
      by_cases hτt : τ + t ≤ 0
      · exact hτt.trans ENNReal.toReal_nonneg
      · exact ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).mp hlt).le
    · have hge : ENNReal.ofReal θ ≤ rej Q check f := not_lt.mp hrej
      by_cases hτt : τ + t ≤ 0
      · exact hτt.trans ENNReal.toReal_nonneg
      · have hθ_le : θ ≤ (rej Q check f).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hge
        exact hθ.trans hθ_le
  · simp [hfar]

end Threshold

section ZModAdditivity

private theorem zmodConst_nonneg : 0 ≤ (3 - Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ≤ 3 := by
    calc Real.sqrt 5 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

variable {G A : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [AddCommGroup A]

/-- Under the uniform query law on `G × G`, the violation rate of `linearityCheck` equals
`Bridge.LinearityZMod.rej`. -/
theorem rej_linearityCheck_eq_zmod (f : G → A) :
    rej (uniformOn (Set.univ : Set (G × G))) linearityCheck f =
      ENNReal.ofReal (LinearityZMod.rej f) := by
  classical
  rw [rej_uniformOn, LinearityZMod.rej]
  congr 1
  rw [Fintype.card_prod, Nat.cast_mul, ← sq]
  exact congrArg (fun S : Finset (G × G) => (#S : ℝ) / (Fintype.card G : ℝ) ^ 2)
    (filter_congr_inst univ fun _ => Iff.rfl)

/-- **Thresholded local-to-global for finite abelian group additivity** (in particular `ZMod p`):
if the violation rate of `linearityCheck` is strictly below `1 / 6`, then the distance to the
additive maps `Task.IsAddHom` is at most `((3 - √5) / 2) * rej`. -/
theorem localToGlobal_zmod_of_lt (f : G → A)
    (h : rej (uniformOn (Set.univ : Set (G × G))) linearityCheck f < ENNReal.ofReal (1 / 6)) :
    distToSet (uniformOn (Set.univ : Set G)) f {g : G → A | Task.IsAddHom g} ≤
      ENNReal.ofReal ((3 - Real.sqrt 5) / 2) *
        rej (uniformOn (Set.univ : Set (G × G))) linearityCheck f := by
  classical
  rw [rej_linearityCheck_eq_zmod] at h ⊢
  have hlt : LinearityZMod.rej f < 1 / 6 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 6)).mp h
  obtain ⟨g, hg, -, hdist⟩ := LinearityZMod.blr f hlt
  refine (distToSet_le (g := ⇑g) hg).trans ?_
  rw [taskDist_uniformOn, ← ENNReal.ofReal_mul zmodConst_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [LinearityZMod.dist] at hdist
  exact (le_of_eq (congrArg (fun S : Finset G => (#S : ℝ) / Fintype.card G)
    (filter_congr_inst univ fun _ => Iff.rfl))).trans hdist

/-- **The bridge theorem for finite-group additivity** (in particular `ZMod p`): for any `t ≥ 0`
with `τ + t ≤ 1 / 6`, the BLR tester with threshold `τ` accepts while `f` is farther than
`((3 - √5) / 2) (τ + t)` from every additive map with probability at most `exp (-2 m t²)`. -/
theorem locate_zmod (f : G → A) {τ t : ℝ} (ht : 0 ≤ t) (hθ : τ + t ≤ 1 / 6) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (G × G))) m
        {qs | Accepts linearityCheck f τ qs ∧
          ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set G)) f {g : G → A | Task.IsAddHom g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_of_lt (Q := uniformOn (Set.univ : Set (G × G))) (τ := τ)
    (localToGlobal_zmod_of_lt f) (Set.toFinite _).measurableSet ht hθ m

/-- **Thresholded local-to-global for modular addition** (the grokking task on `(ZMod p)²`):
when the additivity violation rate is below `1 / 6` and both generators `(1, 0)` and `(0, 1)` have
strict majority shift-vote `1`, the distance to `Task.GroupLaw` (whose sole member is
`Assumptions.Instances.ModularAddition.target p`) is at most `((3 - √5) / 2) * rej`.
See `Demo.locate_groupLaw` in `Bridge/Demo/GroupLaw.lean`, which tests the generator-vote
hypotheses from samples. -/
theorem modularAddition_localToGlobal_of_lt {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ZMod p)
    (h₁ : 1 / 2 < LinearityZMod.voteRate f (1, 0) 1)
    (h₂ : 1 / 2 < LinearityZMod.voteRate f (0, 1) 1)
    (h : rej (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p))))
      linearityCheck f < ENNReal.ofReal (1 / 6)) :
    distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g} ≤
      ENNReal.ofReal ((3 - Real.sqrt 5) / 2) *
        rej (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p))))
          linearityCheck f := by
  classical
  rw [rej_linearityCheck_eq_zmod] at h ⊢
  have hlt : LinearityZMod.rej f < 1 / 6 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 6)).mp h
  obtain ⟨g, hg, hdist⟩ := LinearityZMod.modularAddition_sound f hlt h₁ h₂
  refine (distToSet_le (T := {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g}) (g := ⇑g) hg).trans ?_
  rw [taskDist_uniformOn, ← ENNReal.ofReal_mul zmodConst_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [LinearityZMod.dist] at hdist
  exact (le_of_eq (congrArg (fun S : Finset (ZMod p × ZMod p) =>
    (#S : ℝ) / Fintype.card (ZMod p × ZMod p))
    (filter_congr_inst univ fun _ => Iff.rfl))).trans hdist

/-- **The bridge theorem for modular addition**: when both generators `(1, 0)` and `(0, 1)` have
strict majority shift-vote `1` and `τ + t ≤ 1 / 6` (`t ≥ 0`), the additivity tester with threshold
`τ` accepts while `f` is farther than `((3 - √5) / 2) (τ + t)` from `Task.GroupLaw` with
probability at most `exp (-2 m t²)`.
See `Demo.locate_groupLaw` in `Bridge/Demo/GroupLaw.lean`, which tests the generator-vote
hypotheses from samples. -/
theorem locate_modularAddition {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ZMod p)
    (h₁ : 1 / 2 < LinearityZMod.voteRate f (1, 0) 1)
    (h₂ : 1 / 2 < LinearityZMod.voteRate f (0, 1) 1)
    {τ t : ℝ} (ht : 0 ≤ t) (hθ : τ + t ≤ 1 / 6) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p)))) m
        {qs | Accepts linearityCheck f τ qs ∧
          ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
              {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_of_lt
    (Q := uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p)))) (τ := τ)
    (modularAddition_localToGlobal_of_lt f h₁ h₂) (Set.toFinite _).measurableSet ht hθ m

end ZModAdditivity

/-! ## 3. Coordinate symmetry under permutations -/

section Symmetry

variable {ι R Y : Type*} [Fintype ι] [MeasurableSpace R]

/-- The target set of permutation-symmetric functions `(ι → R) → Y`. -/
def symmetricSet (ι R Y : Type*) : Set ((ι → R) → Y) :=
  {h | Task.Invariant (fun (σ : Equiv.Perm ι) (x : ι → R) => x ∘ σ) h}

/-- The domain permutation action of `(Equiv.Perm ι)ᵈᵐᵃ` on `ι → R` is measurable. -/
instance instMeasurableConstSMulDomMulActPerm :
    MeasurableConstSMul (Equiv.Perm ι)ᵈᵐᵃ (ι → R) where
  measurable_const_smul g :=
    Measurable.of_eval fun i => measurable_pi_apply (DomMulAct.mk.symm g i)

/-- Every IID product measure `Measure.pi (fun _ => μ)` on `ι → R` is invariant under coordinate
permutations (`DomMulAct (Equiv.Perm ι)`). -/
theorem smulInvariantMeasure_domMulAct_perm_pi (μ : Measure R) [SigmaFinite μ] :
    SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) (Measure.pi fun _ : ι => μ) := by
  refine ⟨fun g s hs => ?_⟩
  let e : Equiv.Perm ι := (DomMulAct.mk.symm g).symm
  have hmp := measurePreserving_piCongrLeft (α := fun _ : ι => R) (fun _ : ι => μ) e
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : ι => R) e : (ι → R) → (ι → R)) =
      fun x => g • x := by
    funext x i
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => R) x (e.symm i)
    rw [e.apply_symm_apply] at h1
    exact h1
  rw [← hfun]
  exact hmp.measure_preimage hs.nullMeasurableSet

/-- The uniform law on a finite product `ι → R` is invariant under coordinate permutations
(`DomMulAct (Equiv.Perm ι)`). -/
theorem smulInvariantMeasure_domMulAct_perm_uniformOn [Fintype R] [MeasurableSingletonClass R] :
    SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) (uniformOn (Set.univ : Set (ι → R))) := by
  classical
  refine ⟨fun g s _ => ?_⟩
  let e : (ι → R) ≃ (ι → R) := MulAction.toPerm g
  have hpre : ((g • ·) ⁻¹' s : Set (ι → R)) = e ⁻¹' s := rfl
  rw [hpre, uniformOn_univ, uniformOn_univ]
  congr 1
  set s₁ : Finset (ι → R) := (e ⁻¹' s).toFinite.toFinset
  set s₂ : Finset (ι → R) := s.toFinite.toFinset
  have h1 : s₁.card = s₂.card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simpa [s₁, s₂] using hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [s₁, s₂] using hy
  rw [show e ⁻¹' s = (s₁ : Set (ι → R)) from (Set.Finite.coe_toFinset _).symm,
    show s = (s₂ : Set (ι → R)) from (Set.Finite.coe_toFinset _).symm,
    Measure.count_apply_finset, Measure.count_apply_finset, h1]

omit [Fintype ι] [MeasurableSpace R] in
/-- The permutation-invariant functions agree with `Bridge.Invariance.invariantSet` for
`(Equiv.Perm ι)ᵈᵐᵃ`. -/
private theorem symmetricSet_eq_invariantSet :
    symmetricSet ι R Y = Invariance.invariantSet (X := ι → R) (Y := Y) (Equiv.Perm ι)ᵈᵐᵃ := by
  ext h
  simp only [symmetricSet, Invariance.invariantSet, Set.mem_ofPred_eq, Task.Invariant]
  constructor
  · intro hh g x
    exact hh (DomMulAct.mk.symm g) x
  · intro hh σ x
    exact hh (DomMulAct.mk σ) x

/-- The violation rate of `symmetryCheck` equals the violation rate of `invarianceCheck` for
`(Equiv.Perm ι)ᵈᵐᵃ`. -/
private theorem rej_symmetryCheck_eq [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    [MeasurableSpace (Equiv.Perm ι)ᵈᵐᵃ] [MeasurableSingletonClass (Equiv.Perm ι)ᵈᵐᵃ]
    (P : Measure (ι → R)) {f : (ι → R) → Y} (hf : Measurable f) :
    rej (P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) symmetryCheck f =
      rej (Invariance.queryLaw (G := (Equiv.Perm ι)ᵈᵐᵃ) P)
        (invarianceCheck fun (g : (Equiv.Perm ι)ᵈᵐᵃ) (x : ι → R) => g • x) f := by
  classical
  let _ : Fintype (Equiv.Perm ι)ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm ι) DomMulAct.mk
  have hS : MeasurableSet {q : (ι → R) × Equiv.Perm ι | ¬ symmetryCheck f q} := by
    refine MeasurableSet.compl ?_
    exact measurableSet_eq_fun
      (measurable_from_prod_countable_left fun σ =>
        hf.comp (Measurable.of_eval fun i => measurable_pi_apply (σ i)))
      (hf.comp measurable_fst)
  rw [Invariance.rej_eq_lintegral P hf, rej, Measure.prod_apply hS]
  refine lintegral_congr fun x => ?_
  have hset : Prod.mk x ⁻¹' {q : (ι → R) × Equiv.Perm ι | ¬ symmetryCheck f q} =
      {σ : Equiv.Perm ι | f (x ∘ σ) ≠ f x} := rfl
  rw [hset, Invariance.uniformOn_univ_eq]
  have hcard_f :
      #(univ.filter fun σ : Equiv.Perm ι => f (x ∘ σ) ≠ f x) =
        #(univ.filter fun g : (Equiv.Perm ι)ᵈᵐᵃ => f (g • x) ≠ f x) := by
    refine Finset.card_bij (fun σ _ => DomMulAct.mk σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, hσ.2⟩
    · intro σ₁ _ σ₂ _ h
      exact DomMulAct.mk.injective h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨DomMulAct.mk.symm g, ?_, DomMulAct.mk.apply_symm_apply g⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hg.2⟩
  have hcard_g : Fintype.card (Equiv.Perm ι) = Fintype.card (Equiv.Perm ι)ᵈᵐᵃ :=
    Fintype.card_congr DomMulAct.mk
  rw [hcard_f, hcard_g]

/-- **Local-to-global for coordinate symmetry, constant `1`.** For any permutation-invariant
population `P` and measurable target `f`, the distance to the permutation-symmetric targets is at
most the violation rate of `symmetryCheck`. -/
theorem symmetry_distToSet_le_rej [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (P : Measure (ι → R)) [SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) P]
    {f : (ι → R) → Y} (hf : Measurable f) :
    distToSet P f (symmetricSet ι R Y) ≤
      rej (P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) symmetryCheck f := by
  classical
  let _ : MeasurableSpace (Equiv.Perm ι)ᵈᵐᵃ := ⊤
  have : MeasurableSingletonClass (Equiv.Perm ι)ᵈᵐᵃ := ⟨fun _ => trivial⟩
  let _ : Fintype (Equiv.Perm ι)ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm ι) DomMulAct.mk
  rw [symmetricSet_eq_invariantSet, rej_symmetryCheck_eq P hf]
  exact Invariance.distToSet_le_rej (G := (Equiv.Perm ι)ᵈᵐᵃ) P hf

/-- **`LocalToGlobal` for coordinate symmetry, constant `1`**, when every target is measurable
(for example, finite or countable `R` with the discrete measurable space). -/
theorem symmetry_localToGlobal [DiscreteMeasurableSpace (ι → R)]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (P : Measure (ι → R)) [SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) P] :
    LocalToGlobal P (P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι))))
      symmetryCheck (symmetricSet ι R Y) 1 :=
  fun f => by
    rw [one_mul]
    exact symmetry_distToSet_le_rej P Measurable.of_discrete

/-- **The bridge theorem for coordinate symmetry**: for any permutation-invariant probability
population `P` (such as an IID product law `Measure.pi (fun _ => μ)` or the uniform law
`uniformOn Set.univ`) and any measurable target `f`, the symmetry tester with threshold `τ` accepts
while `f` is farther than `τ + t` from every symmetric target with probability at most
`exp (-2 m t²)`. -/
theorem locate_symmetry [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (P : Measure (ι → R)) [IsProbabilityMeasure P]
    [SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) P]
    {f : (ι → R) → Y} (hf : Measurable f) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) m
        {qs | Accepts symmetryCheck f τ qs ∧
          ENNReal.ofReal (τ + t) < distToSet P f (symmetricSet ι R Y)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have hS : MeasurableSet {q : (ι → R) × Equiv.Perm ι | ¬ symmetryCheck f q} := by
    refine MeasurableSet.compl ?_
    exact measurableSet_eq_fun
      (measurable_from_prod_countable_left fun σ =>
        hf.comp (Measurable.of_eval fun i => measurable_pi_apply (σ i)))
      (hf.comp measurable_fst)
  have h := locate_of_le (Q := P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) (τ := τ)
    (c := 1) (by rw [one_mul]; exact symmetry_distToSet_le_rej P hf) hS ht m
  simp only [one_mul] at h
  exact h

/-- Specialization of `locate_symmetry` to IID product populations `Measure.pi (fun _ => μ)`. -/
theorem locate_symmetry_pi [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (μ : Measure R) [IsProbabilityMeasure μ]
    {f : (ι → R) → Y} (hf : Measurable f) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw ((Measure.pi fun _ : ι => μ).prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) m
        {qs | Accepts symmetryCheck f τ qs ∧
          ENNReal.ofReal (τ + t) <
            distToSet (Measure.pi fun _ : ι => μ) f (symmetricSet ι R Y)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have := smulInvariantMeasure_domMulAct_perm_pi (ι := ι) μ
  exact locate_symmetry (Measure.pi fun _ : ι => μ) hf ht m

/-- **`LocalToGlobal` for coordinate symmetry under the uniform population** on a finite product
`ι → R`, with constant `1` (no separate `DiscreteMeasurableSpace` hypothesis needed). -/
theorem symmetry_localToGlobal_uniformOn [Fintype R] [MeasurableSingletonClass R]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)] :
    LocalToGlobal (uniformOn (Set.univ : Set (ι → R)))
      ((uniformOn (Set.univ : Set (ι → R))).prod (uniformOn (Set.univ : Set (Equiv.Perm ι))))
      symmetryCheck (symmetricSet ι R Y) 1 := by
  have := smulInvariantMeasure_domMulAct_perm_uniformOn (ι := ι) (R := R)
  intro f
  rw [one_mul]
  exact symmetry_distToSet_le_rej (uniformOn (Set.univ : Set (ι → R))) (measurable_of_countable f)

/-- Specialization of `locate_symmetry` to the uniform population on finite `ι → R`. -/
theorem locate_symmetry_uniformOn [Fintype R] [Nonempty R] [MeasurableSingletonClass R]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (f : (ι → R) → Y) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw ((uniformOn (Set.univ : Set (ι → R))).prod
        (uniformOn (Set.univ : Set (Equiv.Perm ι)))) m
        {qs | Accepts symmetryCheck f τ qs ∧
          ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ι → R))) f (symmetricSet ι R Y)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have := smulInvariantMeasure_domMulAct_perm_uniformOn (ι := ι) (R := R)
  exact locate_symmetry (uniformOn (Set.univ : Set (ι → R))) (measurable_of_countable f) ht m

end Symmetry

end OpenTheory.Bridge
