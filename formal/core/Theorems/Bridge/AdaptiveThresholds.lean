import Theorems.Bridge.EndToEndChain
import Problems.BridgeContract
import Problems.Dominance

/-! # Data-Chosen Adaptive Bridge Thresholds (`Theorems/Bridge/AdaptiveThresholds.lean`)

Layer 5 (`Theorems.Bridge.AdaptiveThresholds`) upgrades legacy `Bridge/Demo/Thresholds.lean`
directly onto Layer 2–4 (`Objects.BatchSetup`, `Assumptions.Lattice.NearDetTask`,
`Problems.BlackBoxTesterCert` at `AccessModel.adaptive`, `Problems.CoupledEmpiricalBridgeContract`,
`Problems.TheoremFamily`, and `Problems.Dominates`), with task-specific `SparseParity` cleanly
stripped out (moving to `Theorems/Instances/SparseParity/Bridge.lean` to sever the legacy
`Bridge ↔ SparseParity` import cycle!):

1. **`FirstAccepts`** and **`locate_thresholds`**: simultaneous union-bound localization across a
   finite threshold grid `τ : Fin K → ℝ` (calling unified `Theorems.Bridge.locate_below`).
2. **`chain_adaptive`**: end-to-end ERM risk guarantee at the data-chosen first accepting threshold
   `k : Fin K`, spending only ONE learning confidence cost `δ` alongside `K * exp (-2 m t²)`.
3. **`adaptiveGridTesterCert`** & **`adaptiveGrid_isBlackBoxTestable`**: inhabits
   `Problems.BlackBoxTesterCert` at `AccessModel.adaptive`.
4. **`adaptiveChainCoupledContract`**: inhabits `Problems.CoupledEmpiricalBridgeContract` with
   explicit `residual_labels`.
5. **`chainAdaptive_theoremFamily`** & **`fixedThreshold_dominates_singletonAdaptive`**:
   kernel-checked `Problems.Dominates` showing that on a 1-point grid `K = 1`, the fixed-threshold
   `max (exp (-2 m t²)) δ` chain dominates the additive `exp (-2 m t²) + δ` adaptive bound!
-/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Problems OpenTheory.Theorems.Bridge OpenTheory.Theorems.Bridge.EndToEndChain
open scoped ENNReal

namespace OpenTheory.Theorems.Bridge.AdaptiveThresholds

/-! ## Finite-Grid First Acceptance & Simultaneous Localization -/

/-- The selected index accepts and every smaller index rejects. On a strictly increasing grid this
specifies the smallest accepting threshold, if one exists. -/
def FirstAccepts {A B 𝒬 : Type*} {K m : ℕ} (check : (A → B) → 𝒬 → Prop)
    (f : A → B) (τ : Fin K → ℝ) (qs : Fin m → 𝒬) (k : Fin K) : Prop :=
  Accepts check f (τ k) qs ∧ ∀ j < k, ¬ Accepts check f (τ j) qs

/-- Simultaneous localization on a finite threshold grid `τ : Fin K → ℝ` (calling unified
`Bridge.locate_below`). -/
theorem locate_thresholds {A B 𝒬 : Type*} [MeasurableSpace A] [MeasurableSpace 𝒬]
    {P : Measure A} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (A → B) → 𝒬 → Prop} {f : A → B} {R : Set (A → B)} {c ρ : ℝ≥0∞}
    (hL : rej Q check f < ρ → distToSet P f R ≤ c * rej Q check f)
    (hE : MeasurableSet {q | ¬ check f q}) {K : ℕ} (τ : Fin K → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hρ : ∀ k, ENNReal.ofReal (τ k + t) ≤ ρ) (m : ℕ) :
    sampleLaw Q m {qs | ∃ k, Accepts check f (τ k) qs ∧
        c * ENNReal.ofReal (τ k + t) < distToSet P f R} ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  let bad (k : Fin K) := {qs : Fin m → 𝒬 | Accepts check f (τ k) qs ∧
    c * ENNReal.ofReal (τ k + t) < distToSet P f R}
  calc
    sampleLaw Q m _ = sampleLaw Q m (⋃ k, bad k) := by congr 1; ext; simp [bad]
    _ ≤ ∑ k, sampleLaw Q m (bad k) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin K, ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
      Finset.sum_le_sum fun k _ => locate_below hL (hρ k) hE ht m
    _ = _ := by simp [nsmul_eq_mul]

/-! ## Adaptive-Threshold End-to-End ERM Chain -/

section AdaptiveChain

variable {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- **The adaptive-threshold end-to-end chain**: selects the first accepting grid index `k` from
the query sample while paying only ONE learning confidence cost `δ` alongside the grid union bound
`K * exp (-2 m t²)`. -/
theorem chain_adaptive [DecidableEq Y] [Fintype Θ] (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure s.world.population] {f : X → Y}
    (hf : Task.Deterministic s.world.task f)
    (hS : Sampling.IID s.world.dataLaw s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {𝒬 : Type*} [MeasurableSpace 𝒬] {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (X → Y) → 𝒬 → Prop} (hE : MeasurableSet {q | ¬ check f q})
    {c ρ : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : rej Q check f < ρ → distToSet s.world.population f R ≤ c * rej Q check f)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) {K : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k) {t δ : ℝ} (ht : 0 ≤ t)
    (hρ : ∀ k, ENNReal.ofReal (τ k + t) ≤ ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ((sampleLaw Q m).prod s.sampling)
        {p | ∃ k, FirstAccepts check f τ p.1 k ∧
          ¬ (s ∈ NearDetTask (c * ENNReal.ofReal (τ k + t)) R ∧
            realRisk s (erm p.2) ≤
              c.toReal * (τ k + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))} ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) + ENNReal.ofReal δ := by
  classical
  have := isProbabilityMeasure_dataLaw s hf
  have : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
  let bad := {qs : Fin m → 𝒬 | ∃ k, Accepts check f (τ k) qs ∧
    c * ENNReal.ofReal (τ k + t) < distToSet s.world.population f R}
  let valid := {k | s ∈ NearDetTask (c * ENNReal.ofReal (τ k + t)) R}
  have hbad := locate_thresholds hL hE τ ht hρ m
  have hfar (k) (hk : k ∉ valid) :
      c * ENNReal.ofReal (τ k + t) < distToSet s.world.population f R :=
    lt_of_not_ge fun h => hk ⟨f, hf, h⟩
  by_cases hv : valid.Nonempty
  · obtain ⟨j, hj, hmin⟩ := Set.exists_min_image valid τ (Set.toFinite _) hv
    let learnBad := {S | c.toReal * (τ j + t) +
      2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < realRisk s (erm S)}
    have hnear : s ∈ NearDetTask (ENNReal.ofReal (c.toReal * (τ j + t))) R := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
      exact hj
    have hlearn : s.sampling learnBad ≤ ENNReal.ofReal δ :=
      erm_realRisk_le_of_nearDetTask_delta s hS hloss hmeas hR hreal
        (mul_nonneg ENNReal.toReal_nonneg (add_nonneg (hτ j) ht)) hnear erm herm hn hδ hδ1
    calc
      ((sampleLaw Q m).prod s.sampling) _ ≤
          ((sampleLaw Q m).prod s.sampling) (bad ×ˢ Set.univ ∪ Set.univ ×ˢ learnBad) := by
        refine measure_mono ?_
        rintro ⟨qs, S⟩ ⟨k, hk, hfail⟩
        by_cases hvalid : k ∈ valid
        · refine Or.inr ⟨trivial, ?_⟩
          have hrisk : c.toReal * (τ k + t) +
              2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < realRisk s (erm S) :=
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
        exact hbad.trans le_self_add

/-! ## `BlackBoxTesterCert` at `AccessModel.adaptive` & `CoupledEmpiricalBridgeContract` -/

open scoped Classical in
/-- Black-box finite-grid acceptance predicate on an observed query transcript: accepts when some
grid threshold `τ k` accepts. -/
def acceptsGridTranscript {𝒬 : Type*} {K m₀ : ℕ} (τ : Fin K → ℝ)
    (ω : Fin m₀ → 𝒬 × Bool) : Prop :=
  ∃ k : Fin K, acceptsTranscript (τ k) ω

private theorem measurableSet_acceptsGridTranscript {𝒬 : Type*} [MeasurableSpace 𝒬]
    {K m₀ : ℕ} (τ : Fin K → ℝ) :
    MeasurableSet {ω : Fin m₀ → 𝒬 × Bool | acceptsGridTranscript τ ω} := by
  let proj : (Fin m₀ → 𝒬 × Bool) → (Fin m₀ → Bool) := fun ω i => (ω i).2
  have hproj : Measurable proj :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have hpre : {ω : Fin m₀ → 𝒬 × Bool | acceptsGridTranscript τ ω} =
      proj ⁻¹' {b : Fin m₀ → Bool |
        ∃ k : Fin K, ((Finset.univ.filter fun i => b i = false).card : ℝ) ≤ τ k * m₀} :=
    rfl
  rw [hpre]
  exact hproj (Set.toFinite _).measurableSet

private theorem measurable_queryOutcomeMap_grid {A B 𝒬 : Type*} [MeasurableSpace 𝒬]
    {check : (A → B) → 𝒬 → Prop} {f : A → B} (hE : MeasurableSet {q | ¬ check f q}) (m₀ : ℕ) :
    Measurable (queryOutcomeMap check f (m₀ := m₀)) := by
  classical
  refine Measurable.of_eval fun i => ?_
  refine (measurable_pi_apply i).prodMk ?_
  have hbit : Measurable (fun q : 𝒬 => decide (check f q)) := by
    intro s _
    have hsub : (fun q : 𝒬 => decide (check f q)) ⁻¹' s =
        (if true ∈ s then {q | check f q} else ∅) ∪
        (if false ∈ s then {q | ¬ check f q} else ∅) := by
      ext q
      by_cases hq : check f q <;> simp [hq]
    rw [hsub]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · have hc : {q | check f q} = {q | ¬ check f q}ᶜ := by ext q; simp
        rw [hc]
        exact hE.compl
      · exact MeasurableSet.empty
    · split_ifs
      · exact hE
      · exact MeasurableSet.empty
  exact hbit.comp (measurable_pi_apply i)

/-- **`Problems.BlackBoxTesterCert` at `AccessModel.adaptive`** for a nonempty finite threshold
grid `τ : Fin K → ℝ` (`0 ≤ τ k`, `τmax = Finset.univ.sup' ... τ`). -/
def adaptiveGridTesterCert
    {A B 𝒬 : Type*} [MeasurableSpace A] [MeasurableSpace 𝒬]
    {P : Measure A} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c)
    (hmeas : ∀ f : A → B, MeasurableSet {q | ¬ check f q})
    (hcomp : ∀ f ∈ R, rej Q check f = 0)
    {K : ℕ} (hK : 0 < K) (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k) (m₀ : ℕ) :
    BlackBoxTesterCert (A → B) (Fin m₀ → 𝒬 × Bool) R (fun ε => {f | distToSet P f R ≤ ε}) :=
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let τmax : ℝ := Finset.univ.sup' hne τ
  { access := .adaptive
    obsLaw := fun f _ => (sampleLaw Q m₀).map (queryOutcomeMap check f (m₀ := m₀))
    accepts := fun _ ω => acceptsGridTranscript τ ω
    radius := fun _ t => c * ENNReal.ofReal (τmax + t)
    failProb := fun _ t => (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m₀ * t ^ 2))
    sound := fun f _ _ t ht hnot => by
      classical
      have hfar : c * ENNReal.ofReal (τmax + t) < distToSet P f R := lt_of_not_ge hnot
      rw [Measure.map_apply (measurable_queryOutcomeMap_grid (hmeas f) m₀)
        (measurableSet_acceptsGridTranscript (𝒬 := 𝒬) (m₀ := m₀) τ)]
      have hsub : queryOutcomeMap check f (m₀ := m₀) ⁻¹' {ω | acceptsGridTranscript τ ω} ⊆
          {qs : Fin m₀ → 𝒬 | ∃ k, Accepts check f (τ k) qs ∧
            c * ENNReal.ofReal (τ k + t) < distToSet P f R} := by
        rintro qs ⟨k, hk⟩
        have hkacc : Accepts check f (τ k) qs := by
          simpa [acceptsTranscript, Accepts, violations, OpenTheory.BinomialTail.count,
            OpenTheory.BinomialTail.hits, queryOutcomeMap, decide_eq_false_iff_not] using hk
        have hle_max : τ k ≤ τmax := Finset.le_sup' τ (Finset.mem_univ k)
        have hrad : c * ENNReal.ofReal (τ k + t) ≤ c * ENNReal.ofReal (τmax + t) := by
          gcongr
        exact ⟨k, hkacc, lt_of_le_of_lt hrad hfar⟩
      exact (measure_mono hsub).trans
        (locate_thresholds (fun _ => hL f) (hmeas f) τ ht (fun _ => le_top) m₀)
    complete := fun f _ _ _ _ hfR => by
      classical
      have hmeas_not : MeasurableSet {ω : Fin m₀ → 𝒬 × Bool | ¬ acceptsGridTranscript τ ω} :=
        (measurableSet_acceptsGridTranscript (𝒬 := 𝒬) (m₀ := m₀) τ).compl
      rw [Measure.map_apply (measurable_queryOutcomeMap_grid (hmeas f) m₀) hmeas_not]
      have hsub : queryOutcomeMap check f (m₀ := m₀) ⁻¹' {ω | ¬ acceptsGridTranscript τ ω} ⊆
          {qs : Fin m₀ → 𝒬 | ¬ Accepts check f (τ ⟨0, hK⟩) qs} := by
        intro qs hqs hacc
        apply hqs
        refine ⟨⟨0, hK⟩, ?_⟩
        simpa [acceptsTranscript, Accepts, violations, OpenTheory.BinomialTail.count,
          OpenTheory.BinomialTail.hits, queryOutcomeMap, decide_eq_false_iff_not] using hacc
      have h0 := reject_eq_zero (hcomp f hfR) (hτ ⟨0, hK⟩) m₀
      exact ((measure_mono hsub).trans (le_of_eq h0)).trans zero_le }

/-- **`Problems.CoupledEmpiricalBridgeContract`** for the adaptive-threshold ERM chain. -/
def adaptiveChainCoupledContract [DecidableEq Y] [Fintype Θ]
    (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure s.world.population] {f : X → Y}
    (hf : Task.Deterministic s.world.task f)
    (hS : Sampling.IID s.world.dataLaw s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {𝒬 : Type*} [MeasurableSpace 𝒬] {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (X → Y) → 𝒬 → Prop} (hE : MeasurableSet {q | ¬ check f q})
    {c ρ : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : rej Q check f < ρ → distToSet s.world.population f R ≤ c * rej Q check f)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) {K : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k) {t δ : ℝ} (ht : 0 ≤ t)
    (hρ : ∀ k, ENNReal.ofReal (τ k + t) ≤ ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    CoupledEmpiricalBridgeContract (Fin m → 𝒬) (Fin n → X × Y) := by
  classical
  let valid := {k : Fin K | s ∈ NearDetTask (c * ENNReal.ofReal (τ k + t)) R}
  let learnBad : Set (Fin n → X × Y) :=
    if hv : valid.Nonempty then
      let j := (Set.exists_min_image valid τ (Set.toFinite _) hv).choose
      {S | c.toReal * (τ j + t) +
        2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < realRisk s (erm S)}
    else ∅
  exact
    { μ₁ := sampleLaw Q m
      μ₂ := s.sampling
      prob₁ := inferInstance
      prob₂ := by
        have := isProbabilityMeasure_dataLaw s hf
        rw [hS]
        infer_instance
      accept₁ := {qs | ∃ k, FirstAccepts check f τ qs k}
      accept₂ := Set.univ
      bad₁ := {qs | ∃ k, Accepts check f (τ k) qs ∧
        c * ENNReal.ofReal (τ k + t) < distToSet s.world.population f R}
      bad₂ := learnBad
      jointBad := {p | ∃ k, FirstAccepts check f τ p.1 k ∧
        ¬ (s ∈ NearDetTask (c * ENNReal.ofReal (τ k + t)) R ∧
          realRisk s (erm p.2) ≤
            c.toReal * (τ k + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))}
      δ₁ := (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))
      δ₂ := ENNReal.ofReal δ
      residual := True
      residual_labels :=
        [ "independent-query-and-train-samples",
          "iid-training-sample",
          "zero-one-loss",
          "finite-architecture-realizing-R",
          "finite-adaptive-threshold-grid" ]
      bound₁ := fun _ => locate_thresholds hL hE τ ht hρ m
      bound₂ := fun _ => by
        dsimp only [learnBad]
        split_ifs with hv
        · set ex := Set.exists_min_image valid τ (Set.toFinite _) hv
          have hj : ex.choose ∈ valid := ex.choose_spec.1
          have hnear : s ∈ NearDetTask (ENNReal.ofReal (c.toReal * (τ ex.choose + t))) R := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
            exact hj
          exact erm_realRisk_le_of_nearDetTask_delta s hS hloss hmeas hR hreal
            (mul_nonneg ENNReal.toReal_nonneg (add_nonneg (hτ ex.choose) ht))
            hnear erm herm hn hδ hδ1
        · rw [measure_empty]
          exact zero_le
      joint_subset := fun _ => by
        rintro ⟨qs, S⟩ ⟨-, k, hk, hfail⟩
        by_cases hvalid : k ∈ valid
        · have hv : valid.Nonempty := ⟨k, hvalid⟩
          refine Or.inr ⟨trivial, ?_⟩
          dsimp only [learnBad]
          rw [dite_eq_left hv]
          set ex := Set.exists_min_image valid τ (Set.toFinite _) hv
          have hmin : τ ex.choose ≤ τ k := ex.choose_spec.2 k hvalid
          have hrisk : c.toReal * (τ k + t) +
              2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < realRisk s (erm S) :=
            lt_of_not_ge fun h => hfail ⟨hvalid, h⟩
          refine lt_of_le_of_lt ?_ hrisk
          gcongr
        · refine Or.inl ⟨⟨k, hk.1, lt_of_not_ge fun h => hvalid ⟨f, hf, h⟩⟩, trivial⟩ }

/-! ## `TheoremFamily` & Kernel-Checked Dominance of Fixed-Threshold Over Singleton-Grid Adaptive -/

/-- `TheoremFamily` packaging `chain_adaptive` on `BatchSetup`. -/
def chainAdaptive_theoremFamily [DecidableEq Y] [Fintype Θ]
    {𝒬 : Type*} [MeasurableSpace 𝒬] (Q : Measure 𝒬) [IsProbabilityMeasure Q]
    (check : (X → Y) → 𝒬 → Prop) (R : Set (X → Y)) (hR : R.Finite)
    (c ρ : ℝ≥0∞) (hc : c ≠ ⊤)
    (erm : (Fin n → X × Y) → Θ) (hn : 1 ≤ n)
    {K : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (t δ : ℝ) (ht : 0 ≤ t) (hρ : ∀ k, ENNReal.ofReal (τ k + t) ≤ ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := {s |
    IsProbabilityMeasure s.world.population ∧
    Sampling.IID s.world.dataLaw s.sampling ∧
    Objective.ZeroOne s.loss ∧
    (∀ θ, Measurable (pointLossReal s θ)) ∧
    (∀ g ∈ R, Architecture.Realizes s.model g) ∧
    (∀ S, IsERM Set.univ (pointLossReal s) S (erm S)) ∧
    ∃ f : X → Y, Task.Deterministic s.world.task f ∧
      MeasurableSet {q | ¬ check f q} ∧
      (rej Q check f < ρ → distToSet s.world.population f R ≤ c * rej Q check f)}
  conclusion := fun s =>
    ∃ f : X → Y, Task.Deterministic s.world.task f ∧
      ((sampleLaw Q m).prod s.sampling)
        {p | ∃ k, FirstAccepts check f τ p.1 k ∧
          ¬ (s ∈ NearDetTask (c * ENNReal.ofReal (τ k + t)) R ∧
            realRisk s (erm p.2) ≤
              c.toReal * (τ k + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))} ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) + ENNReal.ofReal δ
  family := .bridge
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s hs => by
    rcases hs with ⟨hprob, hS, hloss, hmeas, hreal, herm, f, hf, hE, hL⟩
    exact ⟨f, hf, chain_adaptive s hf hS hloss hmeas hR hreal hE hc hL erm herm hn τ hτ ht hρ hδ hδ1 m⟩

/-- **Kernel-checked Intra-Bridge Dominance (`Fixed-Threshold max ⪰ Singleton-Grid Additive`)**:
On a single-threshold grid `τ : Fin 1 → ℝ`, the fixed-threshold `chain_theoremFamily` (paying
`max (exp (-2 m t²)) δ` with zero union bound) formally dominates `chainAdaptive_theoremFamily`
(paying `exp (-2 m t²) + δ`) under `Problems.Dominates`. -/
theorem fixedThreshold_dominates_singletonAdaptive [DecidableEq Y] [Fintype Θ]
    {𝒬 : Type*} [MeasurableSpace 𝒬] (Q : Measure 𝒬) [IsProbabilityMeasure Q]
    (check : (X → Y) → 𝒬 → Prop) (R : Set (X → Y)) (hR : R.Finite)
    (c ρ : ℝ≥0∞) (hc : c ≠ ⊤)
    (erm : (Fin n → X × Y) → Θ) (hn : 1 ≤ n)
    (τ₀ t δ : ℝ) (hτ₀ : 0 ≤ τ₀) (ht : 0 ≤ t) (hρ : ENNReal.ofReal (τ₀ + t) ≤ ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    Dominates
      (chain_theoremFamily (U := U) Q check R hR c ρ hc erm hn τ₀ t δ hτ₀ ht hρ hδ hδ1 m).toClaimSpec
      (chainAdaptive_theoremFamily (U := U) Q check R hR c ρ hc erm hn
        (fun _ : Fin 1 => τ₀) (fun _ => hτ₀) t δ ht (fun _ => hρ) hδ hδ1 m).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hfixed => ?_⟩
  obtain ⟨f, hf, hbound⟩ := hfixed
  refine ⟨f, hf, ?_⟩
  have hsub :
      {p : (Fin m → 𝒬) × (Fin n → X × Y) |
        ∃ k : Fin 1, FirstAccepts check f (fun _ => τ₀) p.1 k ∧
          ¬ (s ∈ NearDetTask (c * ENNReal.ofReal (τ₀ + t)) R ∧
            realRisk s (erm p.2) ≤
              c.toReal * (τ₀ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))} ⊆
      {p : (Fin m → 𝒬) × (Fin n → X × Y) |
        Accepts check f τ₀ p.1 ∧
          ¬ (s ∈ NearDetTask (c * ENNReal.ofReal (τ₀ + t)) R ∧
            realRisk s (erm p.2) ≤
              c.toReal * (τ₀ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))} := by
    rintro p ⟨_, hk, hfail⟩
    exact ⟨hk.1, hfail⟩
  have hmax_le :
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) ≤
        ((1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) + ENNReal.ofReal δ := by
    simp only [Nat.cast_one, one_mul]
    exact max_le le_self_add le_add_self
  exact ((measure_mono hsub).trans hbound).trans hmax_le

end AdaptiveChain

end OpenTheory.Theorems.Bridge.AdaptiveThresholds
