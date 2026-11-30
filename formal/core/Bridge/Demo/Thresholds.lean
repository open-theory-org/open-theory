import Bridge.Demo.SparseParity

/-! # Data-chosen bridge thresholds

A finite grid permits selection on the same bridge queries. One T4 learning bound at the
smallest population-valid radius controls every population-valid selection. -/

noncomputable section
open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open scoped ENNReal

namespace OpenTheory.Bridge.Demo
open Assumptions

/-- The selected index accepts and every smaller index rejects. On a strictly increasing
grid this specifies the smallest accepting threshold, if one exists. -/
def FirstAccepts {A B Q : Type*} {K m : ℕ} (check : (A → B) → Q → Prop)
    (f : A → B) (τ : Fin K → ℝ) (qs : Fin m → Q) (k : Fin K) : Prop :=
  Accepts check f (τ k) qs ∧ ∀ j < k, ¬ Accepts check f (τ j) qs

/-- Simultaneous location on a finite grid, including the first accepting threshold. -/
theorem locate_thresholds {A B Q : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    {P : Measure A} {D : Measure Q} [IsProbabilityMeasure D]
    {check : (A → B) → Q → Prop} {f : A → B} {R : Set (A → B)} {c ρ : ℝ≥0∞}
    (hL : rej D check f < ρ → distToSet P f R ≤ c * rej D check f)
    (hE : MeasurableSet {q | ¬ check f q}) {K : ℕ} (τ : Fin K → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hρ : ∀ k, ENNReal.ofReal (τ k + t) ≤ ρ) (m : ℕ) :
    sampleLaw D m {qs | ∃ k, Accepts check f (τ k) qs ∧
        c * ENNReal.ofReal (τ k + t) < distToSet P f R} ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  let bad (k : Fin K) := {qs : Fin m → Q | Accepts check f (τ k) qs ∧
    c * ENNReal.ofReal (τ k + t) < distToSet P f R}
  calc
    sampleLaw D m _ = sampleLaw D m (⋃ k, bad k) := by congr 1; ext; simp [bad]
    _ ≤ ∑ k, sampleLaw D m (bad k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin K, ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
      Finset.sum_le_sum fun k _ => Chain.locate_below hL (hρ k) hE ht m
    _ = _ := by simp [nsmul_eq_mul]

variable {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- The T4 chain at the first accepting index, with one learning confidence cost. -/
theorem chain_adaptive [DecidableEq Y] [Fintype Θ] (s : Setting X Y Y Θ U n)
    [IsProbabilityMeasure s.population] {f : X → Y} (hf : Task.Deterministic s.task f)
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {𝒬 : Type*} [MeasurableSpace 𝒬] {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (X → Y) → 𝒬 → Prop} (hE : MeasurableSet {q | ¬ check f q})
    {c ρ : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : rej Q check f < ρ → distToSet s.population f R ≤ c * rej Q check f)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ s.pointLoss S (erm S))
    (hn : 1 ≤ n) {K : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k) {t δ : ℝ} (ht : 0 ≤ t)
    (hρ : ∀ k, ENNReal.ofReal (τ k + t) ≤ ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ((sampleLaw Q m).prod s.sampling)
        {p | ∃ k, FirstAccepts check f τ p.1 k ∧
          ¬ (s ∈ Near (c * ENNReal.ofReal (τ k + t)) R ∧
            s.risk (erm p.2) ≤
              c.toReal * (τ k + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))} ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) + ENNReal.ofReal δ := by
  classical
  have := Chain.isProbabilityMeasure_law s hf
  have : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
  let bad := {qs : Fin m → 𝒬 | ∃ k, Accepts check f (τ k) qs ∧
    c * ENNReal.ofReal (τ k + t) < distToSet s.population f R}
  let valid := {k | s ∈ Near (c * ENNReal.ofReal (τ k + t)) R}
  have hbad := locate_thresholds hL hE τ ht hρ m
  have hfar (k) (hk : k ∉ valid) :
      c * ENNReal.ofReal (τ k + t) < distToSet s.population f R :=
    lt_of_not_ge fun h => hk ⟨f, hf, h⟩
  by_cases hv : valid.Nonempty
  · obtain ⟨j, hj, hmin⟩ := Set.exists_min_image valid τ (Set.toFinite _) hv
    let learnBad := {S | c.toReal * (τ j + t) +
      2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < s.risk (erm S)}
    have hnear : s ∈ Near (ENNReal.ofReal (c.toReal * (τ j + t))) R := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
      exact hj
    have hlearn : s.sampling learnBad ≤ ENNReal.ofReal δ :=
      Chain.erm_risk_le_of_near_delta s hS hloss hmeas hR hreal (mul_nonneg ENNReal.toReal_nonneg (add_nonneg (hτ j) ht))
        hnear erm herm hn hδ hδ1
    calc
      ((sampleLaw Q m).prod s.sampling) _ ≤
          ((sampleLaw Q m).prod s.sampling) (bad ×ˢ Set.univ ∪ Set.univ ×ˢ learnBad) := by
        refine measure_mono ?_
        rintro ⟨qs, S⟩ ⟨k, hk, hfail⟩
        by_cases hvalid : k ∈ valid
        · refine Or.inr ⟨trivial, ?_⟩
          have hrisk : c.toReal * (τ k + t) +
              2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < s.risk (erm S) :=
            lt_of_not_ge fun h => hfail ⟨hvalid, h⟩
          refine lt_of_le_of_lt ?_ hrisk
          gcongr
          exact hmin k hvalid
        · exact Or.inl ⟨⟨k, hk.1, hfar k hvalid⟩, trivial⟩
      _ ≤ _ := by
        refine (measure_union_le _ _).trans ?_
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
        exact add_le_add hbad hlearn
  · calc
      ((sampleLaw Q m).prod s.sampling) _ ≤
          ((sampleLaw Q m).prod s.sampling) (bad ×ˢ Set.univ) := by
        refine measure_mono ?_
        rintro ⟨qs, S⟩ ⟨k, hk, -⟩
        exact ⟨⟨k, hk.1, hfar k fun h => hv ⟨k, h⟩⟩, trivial⟩
      _ ≤ _ := by
        rw [Measure.prod_prod, measure_univ, mul_one]
        exact hbad.trans (le_self_add)

variable {d : ℕ}

/-- The adaptive T4 chain for the parity architecture on the uniform Boolean cube. -/
theorem sparseParity_chain_adaptive {U : Type*} [MeasurableSpace U] {n : ℕ}
    (s : Setting (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n)
    (hP : Population.Uniform s.population) {f : (Fin d → ZMod 2) → ZMod 2}
    (hf : Task.Deterministic s.task f) (hS : Sampling.IID s.law s.sampling)
    (hmodel : s.model = parity) (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (herm : ∀ S, IsERM Set.univ s.pointLoss S (erm S)) (hn : 1 ≤ n)
    {K : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ((sampleLaw (uniformOn (Set.univ : Set ((Fin d → ZMod 2) × (Fin d → ZMod 2)))) m).prod
        s.sampling)
        {p | ∃ k, FirstAccepts linearityCheck f τ p.1 k ∧
          ¬ (s ∈ Near (ENNReal.ofReal (τ k + t)) {g | Task.IsAddHom g} ∧
            s.risk (erm p.2) ≤
              τ k + t + 2 * √((d * Real.log 2 + Real.log (2 / δ)) / (2 * n)))} ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) + ENNReal.ofReal δ := by
  have : IsProbabilityMeasure s.population := hP.probability
  have hlog : Real.log (2 * ((Fintype.card (Fin d → ZMod 2) : ℕ) : ℝ) / δ) =
      d * Real.log 2 + Real.log (2 / δ) := by
    rw [card_params, Nat.cast_pow, Nat.cast_ofNat, mul_comm, mul_div_assoc,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hL : rej (uniformOn Set.univ) linearityCheck f < ⊤ →
      distToSet s.population f {g | Task.IsAddHom g} ≤
        1 * rej (uniformOn Set.univ) linearityCheck f := fun _ => by
    rw [hP]
    exact linearity_localToGlobal add_self_eq_zero f
  have h := chain_adaptive s hf hS hloss (fun θ => measurable_of_countable _)
    (R := {g | Task.IsAddHom g}) (Set.toFinite _) (fun g hg => hmodel ▸ realizes_parity hg)
    (Set.toFinite _).measurableSet ENNReal.one_ne_top hL erm herm hn τ hτ ht (fun _ => le_top) hδ hδ1 m
  rw [← hlog]
  simpa only [one_mul, ENNReal.toReal_one] using h

end OpenTheory.Bridge.Demo
