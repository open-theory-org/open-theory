import Theorems.Bridge.Tester
import Assumptions.World.Population
import Assumptions.World.Task
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.Prod

/-! # Local-to-Global for Group Invariance (`Theorems/Bridge/Testers/Invariance.lean`)

Layer 5 (`Theorems.Bridge.Testers.Invariance`) upgrades legacy `Bridge/Invariance.lean` directly
onto `Assumptions.World.Task.Invariant`, `Assumptions.World.Population.Invariant`,
`Objects.Metrics.{taskDist, distToSet}`, `Problems.LocalToGlobalCert`, and
`Problems.BlackBoxTesterCert` at `AccessModel.queries`:

Under a finite group `G` acting measurably on `X` with a `G`-invariant population `P`
(`SMulInvariantMeasure G X P`), the orbit-plurality argument proves local-to-global with constant
`c = 1`:

  `distToSet P f (invariantSet G) ≤ rej (queryLaw P) (invarianceCheck (· • ·)) f`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Objects.Metrics OpenTheory.Assumptions.World OpenTheory.Problems
open OpenTheory.Theorems.Bridge
open scoped ENNReal

namespace OpenTheory.Theorems.Bridge.Testers.Invariance

open scoped Classical

variable {X Y G : Type*} [Group G] [Fintype G] [MulAction G X]

/-- The query law of the invariance check: `x` from the population, `g` uniform on `G`. -/
def queryLaw [MeasurableSpace X] [MeasurableSpace G] (P : Measure X) : Measure (X × G) :=
  P.prod (uniformOn (Set.univ : Set G))

/-- The invariant targets: the region of `Task.Invariant` for the action of `G`. -/
def invariantSet (G : Type*) [SMul G X] : Set (X → Y) :=
  {h | Task.Invariant (fun (g : G) (x : X) => g • x) h}

/-- `a_x(y)`: the number of group elements sending `x` to an input labelled `y`. -/
def orbitCount (G : Type*) [Fintype G] [SMul G X] (f : X → Y) (x : X) (y : Y) : ℕ :=
  #(univ.filter fun g : G => f (g • x) = y)

/-- A maximizer of `c`, if one exists, and `d` otherwise. -/
def pick (c : Y → ℕ) (d : Y) : Y :=
  if H : ∃ y, ∀ y', c y' ≤ c y then H.choose else d

/-- The orbit plurality of `f`: a most frequent label of `f` on the orbit of `x`. -/
def plurality (G : Type*) [Fintype G] [SMul G X] (f : X → Y) (x : X) : Y :=
  pick (orbitCount G f x) (f x)

variable {f : X → Y}

theorem orbitCount_smul (f : X → Y) (g' : G) (x : X) :
    orbitCount G f (g' • x) = orbitCount G f x := by
  classical
  funext y
  refine Finset.card_nbij' (· * g') (· * g'⁻¹) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rwa [mul_smul]
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rwa [← mul_smul, inv_mul_cancel_right]
  · intro g _
    simp
  · intro g _
    simp

theorem exists_max_orbitCount (f : X → Y) (x : X) :
    ∃ y, ∀ y', orbitCount G f x y' ≤ orbitCount G f x y := by
  classical
  obtain ⟨g₀, -, hg₀⟩ := Finset.exists_max_image (univ : Finset G)
    (fun g => orbitCount G f x (f (g • x))) univ_nonempty
  refine ⟨f (g₀ • x), fun y' => ?_⟩
  by_cases h : ∃ g : G, f (g • x) = y'
  · obtain ⟨g, rfl⟩ := h
    exact hg₀ g (mem_univ _)
  · have : orbitCount G f x y' = 0 := by
      simp only [orbitCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun g _ hg => h ⟨g, hg⟩
    rw [this]
    exact Nat.zero_le _

theorem pick_eq {c : Y → ℕ} (H : ∃ y, ∀ y', c y' ≤ c y) (d d' : Y) : pick c d = pick c d' := by
  simp [pick, H]

theorem orbitCount_le_plurality (f : X → Y) (x : X) (y' : Y) :
    orbitCount G f x y' ≤ orbitCount G f x (plurality G f x) := by
  have H := exists_max_orbitCount (G := G) f x
  simp only [plurality, pick, H, dite_true]
  exact H.choose_spec y'

theorem plurality_smul (f : X → Y) (g : G) (x : X) :
    plurality G f (g • x) = plurality G f x := by
  rw [plurality, plurality, orbitCount_smul]
  exact pick_eq (exists_max_orbitCount f x) _ _

/-- The orbit plurality is invariant. -/
theorem plurality_mem_invariantSet (f : X → Y) : plurality G f ∈ invariantSet (Y := Y) G :=
  fun g x => plurality_smul f g x

/-! ### Measurability -/

variable [MeasurableSpace X]

section Measurability

variable [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y] [MeasurableConstSMul G X]

theorem measurable_plurality (hf : Measurable f) : Measurable (plurality G f) := by
  classical
  let V : X → G → Y := fun x g => f (g • x)
  let Φ : (G → Y) → Y := fun v => pick (fun y => #(univ.filter fun g => v g = y)) (v 1)
  have hV : Measurable V := Measurable.of_eval fun g => hf.comp (measurable_const_smul g)
  have hΦ : Measurable Φ := measurable_of_countable Φ
  have : plurality G f = Φ ∘ V := by
    funext x
    simp only [plurality, Function.comp_apply, Φ, V, one_smul]
    rfl
  rw [this]
  exact hΦ.comp hV

omit [Group G] [MulAction G X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
  [MeasurableConstSMul G X] in
/-- `x ↦ #{g | x ∈ s g}` is measurable when every `s g` is. -/
theorem measurable_card_filter {s : G → Set X} (hs : ∀ g, MeasurableSet (s g)) :
    Measurable fun x => ((#(univ.filter fun g => x ∈ s g) : ℕ) : ℝ≥0∞) := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_sum _ fun g _ => Measurable.ite (hs g) measurable_const measurable_const

end Measurability

/-! ### Averaging Over the Group -/

section Average

variable [MeasurableConstSMul G X] {P : Measure X} [SMulInvariantMeasure G X P]

/-- With a `G`-invariant population, a measurable function has the same integral as its average
over the group. -/
theorem lintegral_eq_average {Φ : X → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x ∂P = ∫⁻ x, (∑ g : G, Φ (g • x)) * (Fintype.card G : ℝ≥0∞)⁻¹ ∂P := by
  have hN : (Fintype.card G : ℝ≥0∞) ≠ 0 := by simp
  have hN' : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := by simp
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hN),
    lintegral_finsetSum (f := fun (g : G) (x : X) => Φ (g • x)) _ fun g _ =>
      hΦ.comp (measurable_const_smul g)]
  simp_rw [(measurePreserving_smul (μ := P) _).lintegral_comp hΦ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, ← mul_assoc,
    ENNReal.inv_mul_cancel hN hN', one_mul]

end Average

/-! ### The Local-to-Global Theorem and Bridge Certificates -/

variable [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y] [MeasurableConstSMul G X]
  [MeasurableSpace G] [MeasurableSingletonClass G]

omit [Group G] in
/-- Under the uniform law on `G`, the mass of `{g | p g}` is its counting rate. -/
theorem uniformOn_univ_eq (p : G → Prop) [DecidablePred p] :
    uniformOn (Set.univ : Set G) {g | p g} =
      (#(univ.filter p) : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
  have hset : {g | p g} = ((univ.filter p : Finset G) : Set G) := by ext; simp
  rw [uniformOn_univ, hset, Measure.count_apply_finset, div_eq_mul_inv]

/-- The violation rate of the invariance check, as an average over the population. -/
theorem rej_eq_lintegral (P : Measure X) (hf : Measurable f) :
    rej (queryLaw (G := G) P) (invarianceCheck fun (g : G) (x : X) => g • x) f =
      ∫⁻ x, (#(univ.filter fun g : G => f (g • x) ≠ f x) : ℝ≥0∞) *
        (Fintype.card G : ℝ≥0∞)⁻¹ ∂P := by
  classical
  have hS : MeasurableSet {q : X × G | ¬ invarianceCheck (fun (g : G) (x : X) => g • x) f q} := by
    refine MeasurableSet.compl ?_
    exact measurableSet_eq_fun
      (measurable_from_prod_countable_left fun g => hf.comp (measurable_const_smul g))
      (hf.comp measurable_fst)
  rw [rej, queryLaw, Measure.prod_apply hS]
  refine lintegral_congr fun x => ?_
  rw [← uniformOn_univ_eq]
  rfl

/-- **Local-to-global for invariance, constant `1`.** -/
theorem distToSet_le_rej (P : Measure X) [SMulInvariantMeasure G X P] (hf : Measurable f) :
    distToSet P f (invariantSet G) ≤
      rej (queryLaw (G := G) P) (invarianceCheck fun (g : G) (x : X) => g • x) f := by
  classical
  set N : ℕ := Fintype.card G
  set k : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹
  set h := plurality G f
  set D : Set X := {x | f x ≠ h x}
  have hh : Measurable h := measurable_plurality hf
  have hD : MeasurableSet D := (measurableSet_eq_fun hf hh).compl
  have hNk : (N : ℝ≥0∞) * k = 1 :=
    ENNReal.mul_inv_cancel (by simp [N]) (by simp)
  set bad : X → ℕ := fun x => #(univ.filter fun g : G => f (g • x) ≠ f x)
  have hbad_meas : Measurable fun x => (bad x : ℝ≥0∞) := by
    have := measurable_card_filter (s := fun (g : G) => {x | f (g • x) ≠ f x}) fun g =>
      (measurableSet_eq_fun (hf.comp (measurable_const_smul g)) hf).compl
    convert this using 4 with x
    ext g
    simp
  have hcompl : ∀ x y, #(univ.filter fun g : G => f (g • x) ≠ y) = N - orbitCount G f x y := by
    intro x y
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset G))
      (fun g => f (g • x) = y)
    simp only [Finset.card_univ] at this
    simp only [orbitCount, N, ← this, ne_eq]
    omega
  have hbad_smul : ∀ (g' : G) x, bad (g' • x) = N - orbitCount G f x (f (g' • x)) := by
    intro g' x
    simp only [bad, hcompl, orbitCount_smul]
  have hpoint : ∀ x, N * #(univ.filter fun g' : G => f (g' • x) ≠ h x) ≤
      ∑ g' : G, bad (g' • x) := by
    intro x
    rw [hcompl]
    calc N * (N - orbitCount G f x (h x))
        = ∑ _g' : G, (N - orbitCount G f x (h x)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ g' : G, bad (g' • x) := by
          refine Finset.sum_le_sum fun g' _ => ?_
          rw [hbad_smul]
          exact Nat.sub_le_sub_left (orbitCount_le_plurality f x _) N
  have hDcount : ∀ x, (#(univ.filter fun g' : G => f (g' • x) ≠ h x) : ℝ≥0∞) =
      ∑ g' : G, D.indicator 1 (g' • x) := by
    intro x
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    have : h (g' • x) = h x := plurality_smul f g' x
    by_cases hg : f (g' • x) = h x
    · have : g' • x ∉ D := by simp [D, this, hg]
      simp [hg, this]
    · have : g' • x ∈ D := by simp [D, this, hg]
      simp [hg, this]
  calc distToSet P f (invariantSet G)
      ≤ taskDist P f h := distToSet_le (plurality_mem_invariantSet f)
    _ = ∫⁻ x, D.indicator 1 x ∂P := (lintegral_indicator_one hD).symm
    _ = ∫⁻ x, (∑ g' : G, D.indicator 1 (g' • x)) * k ∂P :=
        lintegral_eq_average (measurable_one.indicator hD)
    _ = ∫⁻ x, (N : ℝ≥0∞) * (#(univ.filter fun g' : G => f (g' • x) ≠ h x) : ℝ≥0∞) * k * k
          ∂P := by
        refine lintegral_congr fun x => ?_
        rw [← hDcount, mul_assoc (N : ℝ≥0∞), mul_comm _ k, ← mul_assoc, hNk, one_mul,
          mul_comm]
    _ ≤ ∫⁻ x, (∑ g' : G, (bad (g' • x) : ℝ≥0∞) * k) * k ∂P := by
        refine lintegral_mono fun x => ?_
        rw [← Finset.sum_mul]
        gcongr
        exact_mod_cast hpoint x
    _ = ∫⁻ x, (bad x : ℝ≥0∞) * k ∂P :=
        (lintegral_eq_average (hbad_meas.mul_const k)).symm
    _ = rej (queryLaw (G := G) P) (invarianceCheck fun (g : G) (x : X) => g • x) f :=
        (rej_eq_lintegral P hf).symm

/-- `LocalToGlobal` form when every target is measurable (`DiscreteMeasurableSpace X`). -/
theorem invariance_localToGlobal [DiscreteMeasurableSpace X] (P : Measure X)
    [SMulInvariantMeasure G X P] :
    LocalToGlobal P (queryLaw (G := G) P) (invarianceCheck fun (g : G) (x : X) => g • x)
      (invariantSet (Y := Y) G) 1 :=
  fun _ => by
    rw [one_mul]
    exact distToSet_le_rej P (Measurable.of_discrete)

/-- **The bridge theorem for invariance.** -/
theorem locate_invariance (P : Measure X) [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
    (hf : Measurable f) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    StatLean.StatisticalLearning.sampleLaw (queryLaw (G := G) P) m
        {qs | Accepts (invarianceCheck fun (g : G) (x : X) => g • x) f τ qs ∧
          ENNReal.ofReal (τ + t) < distToSet P f (invariantSet G)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have hS : MeasurableSet {q : X × G | ¬ invarianceCheck (fun (g : G) (x : X) => g • x) f q} :=
    (measurableSet_eq_fun
      (measurable_from_prod_countable_left fun g => hf.comp (measurable_const_smul g))
      (hf.comp measurable_fst)).compl
  have : IsProbabilityMeasure (queryLaw (G := G) P) := by
    unfold queryLaw; infer_instance
  have h := locate_of_le (Q := queryLaw (G := G) P) (τ := τ) (c := 1)
    (by rw [one_mul]; exact distToSet_le_rej P hf) hS ht m
  simp only [one_mul] at h
  exact h

/-- `Problems.LocalToGlobalCert` for group invariance on discrete spaces. -/
def invarianceLocalToGlobalCert [DiscreteMeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] [SMulInvariantMeasure G X P] :
    LocalToGlobalCert (X → Y) (invariantSet (Y := Y) G)
      (fun ε => {f | distToSet P f (invariantSet G) ≤ ε}) :=
  have : IsProbabilityMeasure (queryLaw (G := G) P) := by unfold queryLaw; infer_instance
  (invariance_localToGlobal (Y := Y) (G := G) P).toLocalToGlobalCert
    (fun _ hf => rej_eq_zero_of_forall (invarianceCheck_of_invariant hf))

/-- `Problems.BlackBoxTesterCert` at `AccessModel.queries` for group invariance on discrete
spaces. -/
def invarianceTesterCert [DiscreteMeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (X → Y) (Fin m₀ → (X × G) × Bool)
      (invariantSet (Y := Y) G)
      (fun ε => {f | distToSet P f (invariantSet G) ≤ ε}) :=
  have : IsProbabilityMeasure (queryLaw (G := G) P) := by unfold queryLaw; infer_instance
  localCheckTesterCert (invariance_localToGlobal (Y := Y) (G := G) P)
    (fun f => (measurableSet_eq_fun
      (measurable_from_prod_countable_left fun g => (Measurable.of_discrete (f := f)).comp
        (measurable_const_smul g))
      ((Measurable.of_discrete (f := f)).comp measurable_fst)).compl)
    (fun _ hf => rej_eq_zero_of_forall (invarianceCheck_of_invariant hf))
    m₀ τ₀ hτ₀

/-- Group invariance on discrete spaces is `Problems.IsBlackBoxTestable` at `AccessModel.queries`. -/
theorem invariance_isBlackBoxTestable {X Y G : Type} [Group G] [Fintype G] [MulAction G X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableConstSMul G X] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Measure X) [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries (invariantSet (Y := Y) G)
      (fun ε => {f | distToSet P f (invariantSet G) ≤ ε}) :=
  ⟨Fin m₀ → (X × G) × Bool, inferInstance,
    invarianceTesterCert (Y := Y) (G := G) P m₀ τ₀ hτ₀, le_rfl⟩

end OpenTheory.Theorems.Bridge.Testers.Invariance
