import Bridge.Basic
import Bridge.Linearity
import Mathlib.Probability.Moments.SubGaussian

/-! # The generic local-check tester and the bridge theorem `locate`

One tester covers every local check of `Bridge.Basic` at once. It draws `m` IID queries from the
query law `Q` and accepts the target `f` when at most `τ m` of them fail (`Accepts`). The
number of failures is a binomial count (`Foundations.BinomialTail.count`); Hoeffding's
inequality (Mathlib's `measure_sum_ge_le_of_iIndepFun`, with Hoeffding's lemma for `[0, 1]`
variables) bounds both of its tails (`count_upper_tail`, `count_lower_tail`):

* **soundness** (`accept_le`): if `rej f ≥ τ + t`, then `P(accept) ≤ exp (-2 m t²)`;
* **completeness** (`reject_le`): if `rej f ≤ τ - t`, then `P(reject) ≤ exp (-2 m t²)`;
  and a target that passes every query is always accepted (`accepts_of_forall`).

With a local-to-global theorem (`LocalToGlobal P Q check R c`), soundness becomes the bridge
theorem **`locate`**: the probability that the tester accepts *and* `f` is farther than
`c (τ + t)` from the region `R` is at most `exp (-2 m t²)`. So, outside an event of that
probability, acceptance places the setting with target `f` in `Assumptions.Near (c (τ + t)) R`,
where the transfer theorems of `Bridge.Transfer` apply.

The first instance is linearity over `𝔽₂`-vector spaces (`linearity_localToGlobal`,
`locate_linearity`), from the BLR theorem of `Bridge.Linearity` with `c = 1`. The target `f`
is fixed before the queries are drawn; nothing here is uniform over a class of targets. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open scoped ENNReal NNReal

namespace OpenTheory.Bridge

open Assumptions BinomialTail

/-! ## Hoeffding tails of a binomial count -/

section Tails

variable {Z : Type*} [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]

omit [MeasurableSpace Z] [IsProbabilityMeasure D] in
theorem count_eq_sum_indicator (E : Set Z) {m : ℕ} (s : Sample Z m) :
    (count E s : ℝ) = ∑ i, E.indicator (1 : Z → ℝ) (s i) := by
  classical
  simp only [count, hits, Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole]

/-- **Upper Hoeffding tail of the count.** Under `m` IID draws, the number of points in `E`
exceeds `m (D E + t)` with probability at most `exp (-2 m t²)`. -/
theorem count_upper_tail {E : Set Z} (hE : MeasurableSet E) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw D m {s | (m : ℝ) * (D.real E + t) ≤ count E s} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  set μ : Measure (Sample Z m) := sampleLaw D m
  set r : ℝ := D.real E
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hind : Measurable (E.indicator (1 : Z → ℝ)) := measurable_one.indicator hE
  -- each coordinate indicator has mean `r`
  have hmean : ∀ i : Fin m, ∫ s, E.indicator (1 : Z → ℝ) (s i) ∂μ = r := by
    intro i
    have hmap := (measurePreserving_eval_sampleLaw (D := D) (n := m) i).map_eq
    rw [show r = ∫ z, E.indicator (1 : Z → ℝ) z ∂D from (integral_indicator_one hE).symm,
      ← hmap, integral_map (measurable_pi_apply i).aemeasurable (by rw [hmap]; exact hind.aestronglyMeasurable)]
  -- centred indicators are sub-Gaussian with proxy `1/4`
  have hsub : ∀ i : Fin m,
      HasSubgaussianMGF (fun s : Sample Z m => E.indicator (1 : Z → ℝ) (s i) - r) (4⁻¹) μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1)
      (X := fun s : Sample Z m => E.indicator (1 : Z → ℝ) (s i))
      (hind.comp (measurable_pi_apply i)).aemeasurable
      (Filter.Eventually.of_forall fun s => by
        by_cases h : s i ∈ E <;> simp [h])
    have hprox : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) = (4⁻¹ : ℝ≥0) := by norm_num
    rw [hprox] at h
    simpa only [hmean i] using h
  have hindep : iIndepFun (fun (i : Fin m) (s : Sample Z m) =>
      E.indicator (1 : Z → ℝ) (s i) - r) μ := by
    have := (iIndepFun_eval_sampleLaw (D := D) (n := m)).comp
      (fun _ : Fin m => fun z : Z => E.indicator (1 : Z → ℝ) z - r) (fun _ => hind.sub_const r)
    simpa [μ, Function.comp_def] using this
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
    (c := fun _ : Fin m => (4⁻¹ : ℝ≥0)) (s := Finset.univ) (fun i _ => hsub i)
    (ε := (m : ℝ) * t) (by positivity)
  have hc : ((∑ _i : Fin m, (4⁻¹ : ℝ≥0) : ℝ≥0) : ℝ) = (m : ℝ) / 4 := by
    push_cast [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    ring
  rw [hc] at hH
  have hexp : -((m : ℝ) * t) ^ 2 / (2 * ((m : ℝ) / 4)) = -2 * m * t ^ 2 := by
    field_simp
    ring
  rw [hexp] at hH
  have hsubset : {s : Sample Z m | (m : ℝ) * (r + t) ≤ count E s} ⊆
      {s | (m : ℝ) * t ≤ ∑ i, (E.indicator (1 : Z → ℝ) (s i) - r)} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    rw [Finset.sum_sub_distrib, ← count_eq_sum_indicator, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith
  calc μ {s | (m : ℝ) * (r + t) ≤ count E s}
      ≤ μ {s | (m : ℝ) * t ≤ ∑ i, (E.indicator (1 : Z → ℝ) (s i) - r)} := measure_mono hsubset
    _ = ENNReal.ofReal (μ.real {s | (m : ℝ) * t ≤ ∑ i, (E.indicator (1 : Z → ℝ) (s i) - r)}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := ENNReal.ofReal_le_ofReal hH

omit [MeasurableSpace Z] [IsProbabilityMeasure D] in
theorem count_add_count_compl (E : Set Z) {m : ℕ} (s : Sample Z m) :
    count E s + count Eᶜ s = m := by
  classical
  simp only [count, hits, Set.mem_compl_iff]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- **Lower Hoeffding tail of the count.** Under `m` IID draws, the number of points in `E` is
below `m (D E - t)` with probability at most `exp (-2 m t²)`. -/
theorem count_lower_tail {E : Set Z} (hE : MeasurableSet E) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw D m {s | (count E s : ℝ) ≤ m * (D.real E - t)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  refine le_trans (measure_mono fun s hs => ?_) (count_upper_tail (D := D) hE.compl ht m)
  simp only [Set.mem_ofPred_eq] at hs ⊢
  have h1 := count_add_count_compl E s
  have h2 : (count E s : ℝ) + count Eᶜ s = m := by exact_mod_cast h1
  rw [measureReal_compl hE, probReal_univ]
  linarith

end Tails

/-! ## Soundness and completeness of the tester -/

variable {A B 𝒬 : Type*} [MeasurableSpace 𝒬] {Q : Measure 𝒬} [IsProbabilityMeasure Q]
  {check : (A → B) → 𝒬 → Prop} {f : A → B} {τ t : ℝ}

/-- **Soundness.** If the violation rate is at least `τ + t`, the tester with threshold `τ`
accepts with probability at most `exp (-2 m t²)`. -/
theorem accept_le (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t)
    (hrej : τ + t ≤ (rej Q check f).toReal) (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs} ≤ ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  refine le_trans (measure_mono fun qs hqs => ?_) (count_lower_tail (D := Q) hE ht m)
  simp only [Set.mem_ofPred_eq, Accepts, violations] at hqs ⊢
  have : (rej Q check f).toReal = Q.real {q | ¬ check f q} := rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- **Completeness.** If the violation rate is at most `τ - t`, the tester with threshold `τ`
rejects with probability at most `exp (-2 m t²)`. -/
theorem reject_le (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t)
    (hrej : (rej Q check f).toReal ≤ τ - t) (m : ℕ) :
    sampleLaw Q m {qs | ¬ Accepts check f τ qs} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  refine le_trans (measure_mono fun qs hqs => ?_) (count_upper_tail (D := Q) hE ht m)
  simp only [Set.mem_ofPred_eq, Accepts, violations, not_le] at hqs ⊢
  have : (rej Q check f).toReal = Q.real {q | ¬ check f q} := rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- **Perfect completeness.** A target with violation rate zero is rejected with probability
zero, for any threshold `τ ≥ 0`. -/
theorem reject_eq_zero (hrej : rej Q check f = 0) (hτ : 0 ≤ τ) (m : ℕ) :
    sampleLaw Q m {qs | ¬ Accepts check f τ qs} = 0 := by
  classical
  refine measure_mono_null (t := ⋃ i : Fin m, (fun qs : Sample 𝒬 m => qs i) ⁻¹'
    {q | ¬ check f q}) (fun qs hqs => ?_) (measure_iUnion_null fun i => ?_)
  · by_contra hc
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have : violations check f qs = 0 := by
      simp [violations, BinomialTail.count, BinomialTail.hits, hc]
    exact hqs (by rw [Accepts, this, Nat.cast_zero]; positivity)
  · exact (measurePreserving_eval_sampleLaw (D := Q) (n := m) i).quasiMeasurePreserving.preimage_null
      hrej

/-! ## The bridge theorem -/

/-- The bridge theorem for one target: if `f` satisfies the local-to-global inequality
`distToSet P f R ≤ c * rej Q check f`, the tester accepts while `f` is farther than `c (τ + t)`
from `R` with probability at most `exp (-2 m t²)`. -/
theorem locate_of_le [MeasurableSpace A] {P : Measure A} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : distToSet P f R ≤ c * rej Q check f) (hE : MeasurableSet {q | ¬ check f q})
    (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) < distToSet P f R} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  by_cases hfar : c * ENNReal.ofReal (τ + t) < distToSet P f R
  · simp only [hfar, and_true]
    refine accept_le hE ht ?_ m
    have hlt : ENNReal.ofReal (τ + t) < rej Q check f := by
      by_contra hle
      exact (lt_of_lt_of_le hfar hL).not_ge (by gcongr; exact not_lt.mp hle)
    by_cases hτt : τ + t ≤ 0
    · exact hτt.trans ENNReal.toReal_nonneg
    · exact ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).mp hlt).le
  · simp [hfar]

/-- **`locate`, the bridge theorem.** Let the check satisfy local-to-global for the region `R`
with constant `c` under the population `P`. For a fixed target `f`, the probability over `m`
IID queries that the tester with threshold `τ` accepts while `f` is farther than `c (τ + t)`
from `R` is at most `exp (-2 m t²)`. -/
theorem locate [MeasurableSpace A] {P : Measure A} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c) (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t)
    (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) < distToSet P f R} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_of_le (hL f) hE ht m

/-- `locate` read as membership in a task neighbourhood: outside an event of probability at
most `exp (-2 m t²)`, acceptance puts every setting with population `P` and noiseless task `f`
in `Near (c (τ + t)) R`. -/
theorem locate_near [MeasurableSpace A] [MeasurableSpace B] {O Θ U : Type*} [MeasurableSpace U]
    {n : ℕ} {P : Measure A} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c) (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t)
    (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ ∃ s : Setting A B O Θ U n,
        s.population = P ∧ Task.Deterministic s.task f ∧ s ∉ Near (c * ENNReal.ofReal (τ + t)) R}
      ≤ ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  refine le_trans (measure_mono ?_) (locate (τ := τ) hL hE ht m)
  rintro qs ⟨hacc, s, hP, hf, hs⟩
  refine ⟨hacc, ?_⟩
  by_contra hle
  exact hs ⟨f, hf, hP ▸ not_lt.mp hle⟩

/-! ## Linearity over `𝔽₂` (BLR) -/

section Linearity

variable {V : Type*} [AddCommGroup V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Two filters by equivalent predicates agree, whatever their decidability instances. -/
private theorem filter_congr_inst {α : Type*} (s : Finset α) {p q : α → Prop}
    {_ : DecidablePred p} {_ : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    s.filter p = s.filter q := by
  ext x
  simp [h x]

/-- **BLR as local-to-global**: over a finite group of exponent `2` (an `𝔽₂`-vector space), with
uniform population and uniform query pairs, linearity has local-to-global constant `1`. -/
theorem linearity_localToGlobal (hV : ∀ x : V, x + x = 0) :
    LocalToGlobal (uniformOn (Set.univ : Set V)) (uniformOn (Set.univ : Set (V × V)))
      linearityCheck {g : V → ZMod 2 | Task.IsAddHom g} 1 := by
  classical
  have h := localToGlobal_of_counting (A := V) (B := ZMod 2) (Ω := V × V)
    (check := linearityCheck) (R := {g | Task.IsAddHom g}) (c := 1) zero_le_one fun f => by
      obtain ⟨g, hg, hdist⟩ := Linearity.blr hV f
      refine ⟨g, hg, (le_of_eq ?_).trans (hdist.trans (le_of_eq ?_))⟩
      · rw [Linearity.dist, filter_congr_inst univ fun _ => Iff.rfl]
      · rw [Linearity.rej, one_mul, Fintype.card_prod, Nat.cast_mul, sq]
        exact congrArg (fun A : Finset (V × V) =>
          (#A : ℝ) / ((Fintype.card V : ℝ) * Fintype.card V))
          (filter_congr_inst univ fun _ => Iff.rfl)
  simpa using h

/-- The bridge theorem for linearity: the BLR tester that accepts while `f` is farther than
`τ + t` (in disagreement rate) from every additive map errs with probability at most
`exp (-2 m t²)`. -/
theorem locate_linearity (hV : ∀ x : V, x + x = 0) (f : V → ZMod 2) {τ t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (V × V))) m
        {qs | Accepts linearityCheck f τ qs ∧
          ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set V)) f {g | Task.IsAddHom g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  simpa using locate (Q := uniformOn (Set.univ : Set (V × V))) (τ := τ)
    (linearity_localToGlobal hV) (f := f) (Set.toFinite _).measurableSet ht m

end Linearity

end OpenTheory.Bridge
