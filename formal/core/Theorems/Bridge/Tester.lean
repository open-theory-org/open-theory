import Theorems.Bridge.Basic
import Foundations.Probability.BinomialTail
import Objects.Setup
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Task
import Problems.BridgeContract
import Problems.Dominance

/-! # Generic Local-Check Tester, Thresholded `locate_below`, and `BlackBoxTesterCert`

Layer 5 (`Theorems.Bridge.Tester`) upgrades legacy `Bridge/Tester.lean` directly onto Layer 1–4:

* Reuses `OpenTheory.Foundations.Probability.{count_upper_tail, count_lower_tail}` from
  `Foundations/Probability/BinomialTail.lean` (zero duplicate Hoeffding proofs).
* Deduplicates legacy `Bridge.Instances.locate_of_lt` and `Bridge.Chain.locate_below` into ONE
  unified thresholded bridge theorem **`locate_below`** valid for any `ρ : ℝ≥0∞` (with
  `locate_of_le` and `locate` as 1-line specializations at `ρ = ⊤`).
* Grounds `locate_near` and `locate_below_near` directly onto `Objects.Setup` and
  `Assumptions.Lattice.NearDetTask`.
* Inhabits `Problems.BlackBoxTesterCert` at `AccessModel.queries` via honest labeled query-outcome
  observations `Fin m₀ → 𝒬 × Bool` (so `accepts` inspects ONLY observed query outcomes, never the
  hidden target) for BOTH unconditional (`localCheckTesterCert`, `localCheckSetupTesterCert`) and
  thresholded (`localCheckThresholdTesterCert`) local checks, plus `Problems.IsBlackBoxTestable`
  and `Problems.TheoremFamily` exports.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open OpenTheory.Objects OpenTheory.Objects.Metrics OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World OpenTheory.Problems
open OpenTheory.BinomialTail OpenTheory.Foundations.Probability
open scoped ENNReal NNReal

namespace OpenTheory.Theorems.Bridge

/-! ## Soundness and Completeness of the Generic Local-Check Tester -/

section TesterBounds

variable {A B 𝒬 : Type*} [MeasurableSpace 𝒬] {Q : Measure 𝒬} [IsProbabilityMeasure Q]
  {check : (A → B) → 𝒬 → Prop} {f : A → B} {τ t : ℝ}

/-- **Soundness.** If the violation rate is at least `τ + t`, the tester with threshold `τ`
accepts with probability at most `exp (-2 * m * t ^ 2)`. -/
theorem accept_le (hE : MeasurableSet {query | ¬ check f query}) (ht : 0 ≤ t)
    (hrej : τ + t ≤ (rej Q check f).toReal) (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs} ≤ ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  refine le_trans (measure_mono fun qs hqs => ?_) (count_lower_tail (D := Q) hE ht m)
  simp only [Set.mem_ofPred_eq, Accepts, violations] at hqs ⊢
  have : (rej Q check f).toReal = Q.real {query | ¬ check f query} := rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- **Completeness.** If the violation rate is at most `τ - t`, the tester with threshold `τ`
rejects with probability at most `exp (-2 * m * t ^ 2)`. -/
theorem reject_le (hE : MeasurableSet {query | ¬ check f query}) (ht : 0 ≤ t)
    (hrej : (rej Q check f).toReal ≤ τ - t) (m : ℕ) :
    sampleLaw Q m {qs | ¬ Accepts check f τ qs} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  refine le_trans (measure_mono fun qs hqs => ?_) (count_upper_tail (D := Q) hE ht m)
  simp only [Set.mem_ofPred_eq, Accepts, violations, not_le] at hqs ⊢
  have : (rej Q check f).toReal = Q.real {query | ¬ check f query} := rfl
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
      simp [violations, OpenTheory.BinomialTail.count, OpenTheory.BinomialTail.hits, hc]
    exact hqs (by rw [Accepts, this, Nat.cast_zero]; positivity)
  · exact (measurePreserving_eval_sampleLaw (D := Q) (n := m) i).quasiMeasurePreserving.preimage_null
      hrej

/-! ## Unified Thresholded Bridge Theorem (`locate_below`) -/

/-- **Unified thresholded bridge theorem (`locate_below`)** (deduplicating legacy `locate_of_lt`
and `Chain.locate_below`). If `distToSet P f R ≤ c * rej Q check f` holds whenever `rej Q check f < ρ`,
and `ENNReal.ofReal (τ + t) ≤ ρ`, then the tester with threshold `τ` accepts while `f` is farther
than `c * ENNReal.ofReal (τ + t)` from `R` with probability at most `exp (-2 * m * t ^ 2)`.
With `ρ = ⊤` this reduces to `locate_of_le`; with `ρ = ENNReal.ofReal θ` it covers thresholded
local-to-global theorems such as BLR over `ZMod p` (`θ = 1 / 6`). -/
theorem locate_below [MeasurableSpace A] {P : Measure A} {R : Set (A → B)} {c ρ : ℝ≥0∞}
    (hL : rej Q check f < ρ → distToSet P f R ≤ c * rej Q check f)
    (hρ : ENNReal.ofReal (τ + t) ≤ ρ) (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t)
    (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) < distToSet P f R} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  by_cases hfar : c * ENNReal.ofReal (τ + t) < distToSet P f R
  · simp only [hfar, and_true]
    refine accept_le hE ht ?_ m
    by_contra hlt
    rw [not_le] at hlt
    have hfin : rej Q check f ≠ ⊤ := measure_ne_top Q {q | ¬ check f q}
    have hrej : rej Q check f < ENNReal.ofReal (τ + t) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt ENNReal.toReal_nonneg hlt)).mpr hlt
    have hle : distToSet P f R ≤ c * ENNReal.ofReal (τ + t) :=
      (hL (hrej.trans_le hρ)).trans (by gcongr)
    exact (hfar.trans_le hle).false
  · simp [hfar]

/-- Unconditional single-target bridge theorem (`locate_below` specialized to `ρ = ⊤`). -/
theorem locate_of_le [MeasurableSpace A] {P : Measure A} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : distToSet P f R ≤ c * rej Q check f) (hE : MeasurableSet {q | ¬ check f q})
    (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) < distToSet P f R} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_below (fun _ => hL) le_top hE ht m

/-- **`locate`, the generic bridge theorem** for any `LocalToGlobal P Q check R c`. -/
theorem locate [MeasurableSpace A] {P : Measure A} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c) (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t)
    (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) < distToSet P f R} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_of_le (hL f) hE ht m

/-- Thresholded `locate_below` read as membership in `Assumptions.Lattice.NearDetTask` on
`Objects.Setup`. -/
theorem locate_below_near [MeasurableSpace A] [MeasurableSpace B]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    {P : Measure A} {R : Set (A → B)} {c ρ : ℝ≥0∞}
    (hL : rej Q check f < ρ → distToSet P f R ≤ c * rej Q check f)
    (hρ : ENNReal.ofReal (τ + t) ≤ ρ) (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t)
    (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ ∃ s : Setup A B O Θ U T D,
        s.world.population = P ∧ Task.Deterministic s.world.task f ∧
        s ∉ (NearDetTask (c * ENNReal.ofReal (τ + t)) R : Region A B O Θ U T D)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  refine le_trans (measure_mono ?_) (locate_below (τ := τ) hL hρ hE ht m)
  rintro qs ⟨hacc, s, hP, hf, hs⟩
  refine ⟨hacc, ?_⟩
  by_contra hle
  exact hs ⟨f, hf, hP ▸ not_lt.mp hle⟩

/-- `locate` read as membership in `Assumptions.Lattice.NearDetTask` on `Objects.Setup`. -/
theorem locate_near [MeasurableSpace A] [MeasurableSpace B]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    {P : Measure A} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c) (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t)
    (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ ∃ s : Setup A B O Θ U T D,
        s.world.population = P ∧ Task.Deterministic s.world.task f ∧
        s ∉ (NearDetTask (c * ENNReal.ofReal (τ + t)) R : Region A B O Θ U T D)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_below_near (fun _ => hL f) le_top hE ht m

end TesterBounds

/-! ## Inhabiting `Problems.BlackBoxTesterCert` at `AccessModel.queries` -/

section TesterCertificates

open scoped Classical

/-- Observed query-outcome map sending `m₀` raw queries `qs : Fin m₀ → 𝒬` to the black-box
query-outcome transcript `i ↦ (qs i, decide (check f (qs i)))`. -/
def queryOutcomeMap {A B 𝒬 : Type*} (check : (A → B) → 𝒬 → Prop) (f : A → B) {m₀ : ℕ}
    (qs : Fin m₀ → 𝒬) : Fin m₀ → 𝒬 × Bool :=
  fun i => (qs i, decide (check f (qs i)))

/-- Black-box acceptance predicate inspecting ONLY the observed transcript `ω : Fin m₀ → 𝒬 × Bool`
(counting failed queries where `(ω i).2 = false`). -/
def acceptsTranscript {𝒬 : Type*} {m₀ : ℕ} (τ₀ : ℝ) (ω : Fin m₀ → 𝒬 × Bool) : Prop :=
  ((Finset.univ.filter fun i : Fin m₀ => (ω i).2 = false).card : ℝ) ≤ τ₀ * m₀

private theorem measurable_queryOutcomeMap {A B 𝒬 : Type*} [MeasurableSpace 𝒬]
    {check : (A → B) → 𝒬 → Prop} {f : A → B} (hE : MeasurableSet {q | ¬ check f q}) (m₀ : ℕ) :
    Measurable (queryOutcomeMap check f (m₀ := m₀)) := by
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

private theorem measurableSet_acceptsTranscript {𝒬 : Type*} [MeasurableSpace 𝒬]
    {m₀ : ℕ} (τ₀ : ℝ) :
    MeasurableSet {ω : Fin m₀ → 𝒬 × Bool | acceptsTranscript τ₀ ω} := by
  let proj : (Fin m₀ → 𝒬 × Bool) → (Fin m₀ → Bool) := fun ω i => (ω i).2
  have hproj : Measurable proj :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have hpre : {ω : Fin m₀ → 𝒬 × Bool | acceptsTranscript τ₀ ω} =
      proj ⁻¹' {b : Fin m₀ → Bool | ((Finset.univ.filter fun i => b i = false).card : ℝ) ≤ τ₀ * m₀} :=
    rfl
  rw [hpre]
  exact hproj (Set.toFinite _).measurableSet

private theorem preimage_acceptsTranscript {A B 𝒬 : Type*}
    (check : (A → B) → 𝒬 → Prop) (f : A → B) {m₀ : ℕ} (τ₀ : ℝ) :
    queryOutcomeMap check f (m₀ := m₀) ⁻¹' {ω | acceptsTranscript τ₀ ω} =
      {qs : Fin m₀ → 𝒬 | Accepts check f τ₀ qs} := by
  ext qs
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, acceptsTranscript, Accepts, violations,
    OpenTheory.BinomialTail.count, OpenTheory.BinomialTail.hits, queryOutcomeMap,
    decide_eq_false_iff_not]

/-- **`Problems.BlackBoxTesterCert` at `AccessModel.queries`** for any thresholded local check
(`rej Q check f < ENNReal.ofReal θ → distToSet P f R ≤ c * rej Q check f`) with threshold
`0 ≤ τ₀ ≤ θ` and query budget `m₀`. Clamping the effective margin at `min t (θ - τ₀)` certifies
soundness for all `t ≥ 0`, while exact-region completeness (`rej = 0`) is exact (`= 0`). -/
def localCheckThresholdTesterCert
    {A B 𝒬 : Type*} [MeasurableSpace A] [MeasurableSpace 𝒬]
    {P : Measure A} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c : ℝ≥0∞} {θ : ℝ}
    (hL : ∀ f : A → B, rej Q check f < ENNReal.ofReal θ → distToSet P f R ≤ c * rej Q check f)
    (hmeas : ∀ f : A → B, MeasurableSet {q | ¬ check f q})
    (hcomp : ∀ f ∈ R, rej Q check f = 0)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) (hτθ : τ₀ ≤ θ) :
    BlackBoxTesterCert (A → B) (Fin m₀ → 𝒬 × Bool) R (fun ε => {f | distToSet P f R ≤ ε}) where
  access := .queries
  obsLaw := fun f _ => (sampleLaw Q m₀).map (queryOutcomeMap check f (m₀ := m₀))
  accepts := fun _ ω => acceptsTranscript τ₀ ω
  radius := fun _ t => c * ENNReal.ofReal (τ₀ + min t (θ - τ₀))
  failProb := fun _ t => ENNReal.ofReal (Real.exp (-2 * m₀ * (min t (θ - τ₀)) ^ 2))
  sound := fun f _ _ t ht hnot => by
    have hfar : c * ENNReal.ofReal (τ₀ + min t (θ - τ₀)) < distToSet P f R := lt_of_not_ge hnot
    rw [Measure.map_apply (measurable_queryOutcomeMap (hmeas f) m₀)
      (measurableSet_acceptsTranscript (𝒬 := 𝒬) (m₀ := m₀) τ₀), preimage_acceptsTranscript]
    have hsub : {qs : Fin m₀ → 𝒬 | Accepts check f τ₀ qs} ⊆
        {qs | Accepts check f τ₀ qs ∧ c * ENNReal.ofReal (τ₀ + min t (θ - τ₀)) < distToSet P f R} :=
      fun _ hqs => ⟨hqs, hfar⟩
    have ht' : 0 ≤ min t (θ - τ₀) := le_min ht (by linarith)
    have hρ : ENNReal.ofReal (τ₀ + min t (θ - τ₀)) ≤ ENNReal.ofReal θ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have : min t (θ - τ₀) ≤ θ - τ₀ := min_le_right _ _
      linarith
    exact (measure_mono hsub).trans (locate_below (hL f) hρ (hmeas f) ht' m₀)
  complete := fun f _ _ _ _ hfR => by
    have hmeas_not : MeasurableSet {ω : Fin m₀ → 𝒬 × Bool | ¬ acceptsTranscript τ₀ ω} :=
      (measurableSet_acceptsTranscript (𝒬 := 𝒬) (m₀ := m₀) τ₀).compl
    rw [Measure.map_apply (measurable_queryOutcomeMap (hmeas f) m₀) hmeas_not]
    have hpre : queryOutcomeMap check f (m₀ := m₀) ⁻¹' {ω | ¬ acceptsTranscript τ₀ ω} =
        {qs : Fin m₀ → 𝒬 | ¬ Accepts check f τ₀ qs} := by
      ext qs
      have := Set.ext_iff.mp (preimage_acceptsTranscript check f (m₀ := m₀) τ₀) qs
      simpa [Set.mem_preimage] using not_congr this
    rw [hpre, reject_eq_zero (hcomp f hfR) hτ₀ m₀]
    exact zero_le

/-- **`Problems.BlackBoxTesterCert` at `AccessModel.queries`** for any unconditional
`LocalToGlobal P Q check R c` check on function space `A → B` with query budget `m₀` and
acceptance threshold `τ₀ ≥ 0`. -/
def localCheckTesterCert
    {A B 𝒬 : Type*} [MeasurableSpace A] [MeasurableSpace 𝒬]
    {P : Measure A} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c)
    (hmeas : ∀ f : A → B, MeasurableSet {q | ¬ check f q})
    (hcomp : ∀ f ∈ R, rej Q check f = 0)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (A → B) (Fin m₀ → 𝒬 × Bool) R (fun ε => {f | distToSet P f R ≤ ε}) where
  access := .queries
  obsLaw := fun f _ => (sampleLaw Q m₀).map (queryOutcomeMap check f (m₀ := m₀))
  accepts := fun _ ω => acceptsTranscript τ₀ ω
  radius := fun _ t => c * ENNReal.ofReal (τ₀ + t)
  failProb := fun _ t => ENNReal.ofReal (Real.exp (-2 * m₀ * t ^ 2))
  sound := fun f _ _ t ht hnot => by
    have hfar : c * ENNReal.ofReal (τ₀ + t) < distToSet P f R := lt_of_not_ge hnot
    rw [Measure.map_apply (measurable_queryOutcomeMap (hmeas f) m₀)
      (measurableSet_acceptsTranscript (𝒬 := 𝒬) (m₀ := m₀) τ₀), preimage_acceptsTranscript]
    have hsub : {qs : Fin m₀ → 𝒬 | Accepts check f τ₀ qs} ⊆
        {qs | Accepts check f τ₀ qs ∧ c * ENNReal.ofReal (τ₀ + t) < distToSet P f R} :=
      fun _ hqs => ⟨hqs, hfar⟩
    exact (measure_mono hsub).trans (locate hL (hmeas f) ht m₀)
  complete := fun f _ _ _ _ hfR => by
    have hmeas_not : MeasurableSet {ω : Fin m₀ → 𝒬 × Bool | ¬ acceptsTranscript τ₀ ω} :=
      (measurableSet_acceptsTranscript (𝒬 := 𝒬) (m₀ := m₀) τ₀).compl
    rw [Measure.map_apply (measurable_queryOutcomeMap (hmeas f) m₀) hmeas_not]
    have hpre : queryOutcomeMap check f (m₀ := m₀) ⁻¹' {ω | ¬ acceptsTranscript τ₀ ω} =
        {qs : Fin m₀ → 𝒬 | ¬ Accepts check f τ₀ qs} := by
      ext qs
      have := Set.ext_iff.mp (preimage_acceptsTranscript check f (m₀ := m₀) τ₀) qs
      simpa [Set.mem_preimage] using not_congr this
    rw [hpre, reject_eq_zero (hcomp f hfR) hτ₀ m₀]
    exact zero_le

/-- **`Problems.BlackBoxTesterCert` on fixed-population deterministic `Objects.Setup` fibers**:
maps `{s | s.val ∈ TaskIn R}` to `fun ε => {s | s.val ∈ NearDetTask ε R}` at `AccessModel.queries`
(wiring directly into `Problems.tester_compose_nearTransfer` in `EndToEndChain.lean`!). -/
def localCheckSetupTesterCert
    {A B O Θ U T D 𝒬 : Type*} [Zero T]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSpace D] [MeasurableSpace 𝒬]
    {P : Measure A} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c)
    (hmeas : ∀ f : A → B, MeasurableSet {q | ¬ check f q})
    (hcomp : ∀ f ∈ R, rej Q check f = 0)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (DetSetupFiber A B O Θ U T D P) (Fin m₀ → 𝒬 × Bool)
      {s | s.val ∈ (TaskIn R : Region A B O Θ U T D)}
      (fun ε => {s | s.val ∈ (NearDetTask ε R : Region A B O Θ U T D)}) where
  access := .queries
  obsLaw := fun s _ => (sampleLaw Q m₀).map (queryOutcomeMap check s.target (m₀ := m₀))
  accepts := fun _ ω => acceptsTranscript τ₀ ω
  radius := fun _ t => c * ENNReal.ofReal (τ₀ + t)
  failProb := fun _ t => ENNReal.ofReal (Real.exp (-2 * m₀ * t ^ 2))
  sound := fun s _ _ t ht hnot => by
    have hfar : c * ENNReal.ofReal (τ₀ + t) < distToSet P s.target R := by
      by_contra hle
      exact hnot ⟨s.target, s.deterministic_target, s.property.1.symm ▸ not_lt.mp hle⟩
    rw [Measure.map_apply (measurable_queryOutcomeMap (hmeas s.target) m₀)
      (measurableSet_acceptsTranscript (𝒬 := 𝒬) (m₀ := m₀) τ₀), preimage_acceptsTranscript]
    have hsub : {qs : Fin m₀ → 𝒬 | Accepts check s.target τ₀ qs} ⊆
        {qs | Accepts check s.target τ₀ qs ∧ c * ENNReal.ofReal (τ₀ + t) < distToSet P s.target R} :=
      fun _ hqs => ⟨hqs, hfar⟩
    exact (measure_mono hsub).trans (locate hL (hmeas s.target) ht m₀)
  complete := fun s _ _ _ _ hsR => by
    obtain ⟨f, hfR, hfdet⟩ := hsR
    have heq : s.target = f := by
      funext x
      have hdirac : Measure.dirac (s.target x) = Measure.dirac (f x) :=
        (s.deterministic_target x).symm.trans (hfdet x)
      by_contra hne
      have h1 := congrArg (fun μ : Measure B => μ {s.target x}) hdirac
      simp [Measure.dirac_apply' _ (measurableSet_singleton (s.target x)), Ne.symm hne] at h1
    have hmeas_not : MeasurableSet {ω : Fin m₀ → 𝒬 × Bool | ¬ acceptsTranscript τ₀ ω} :=
      (measurableSet_acceptsTranscript (𝒬 := 𝒬) (m₀ := m₀) τ₀).compl
    rw [Measure.map_apply (measurable_queryOutcomeMap (hmeas s.target) m₀) hmeas_not]
    have hpre : queryOutcomeMap check s.target (m₀ := m₀) ⁻¹' {ω | ¬ acceptsTranscript τ₀ ω} =
        {qs : Fin m₀ → 𝒬 | ¬ Accepts check s.target τ₀ qs} := by
      ext qs
      have := Set.ext_iff.mp (preimage_acceptsTranscript check s.target (m₀ := m₀) τ₀) qs
      simpa [Set.mem_preimage] using not_congr this
    rw [hpre, heq, reject_eq_zero (hcomp f hfR) hτ₀ m₀]
    exact zero_le

/-- Any unconditional `LocalToGlobal` check with measurable violation sets and exact-region
completeness certifies `Problems.IsBlackBoxTestable .queries`. -/
theorem localCheck_isBlackBoxTestable
    {A B : Type*} {𝒬 : Type} [MeasurableSpace A] [MeasurableSpace 𝒬]
    {P : Measure A} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c : ℝ≥0∞}
    (hL : LocalToGlobal P Q check R c)
    (hmeas : ∀ f : A → B, MeasurableSet {q | ¬ check f q})
    (hcomp : ∀ f ∈ R, rej Q check f = 0)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries R (fun ε => {f | distToSet P f R ≤ ε}) :=
  ⟨Fin m₀ → 𝒬 × Bool, inferInstance, localCheckTesterCert hL hmeas hcomp m₀ τ₀ hτ₀, le_rfl⟩

/-- Any thresholded local-to-global check certifies `Problems.IsBlackBoxTestable .queries`. -/
theorem localCheckThreshold_isBlackBoxTestable
    {A B : Type*} {𝒬 : Type} [MeasurableSpace A] [MeasurableSpace 𝒬]
    {P : Measure A} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (A → B) → 𝒬 → Prop} {R : Set (A → B)} {c : ℝ≥0∞} {θ : ℝ}
    (hL : ∀ f : A → B, rej Q check f < ENNReal.ofReal θ → distToSet P f R ≤ c * rej Q check f)
    (hmeas : ∀ f : A → B, MeasurableSet {q | ¬ check f q})
    (hcomp : ∀ f ∈ R, rej Q check f = 0)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) (hτθ : τ₀ ≤ θ) :
    IsBlackBoxTestable .queries R (fun ε => {f | distToSet P f R ≤ ε}) :=
  ⟨Fin m₀ → 𝒬 × Bool, inferInstance,
    localCheckThresholdTesterCert hL hmeas hcomp m₀ τ₀ hτ₀ hτθ, le_rfl⟩

/-- Shared guarantee signature for high-probability black-box Bridge localization theorems. -/
def blackBoxLocateSignature : GuaranteeSignature where
  observable := .bridgeTestability
  operator := .valueBound
  quantifier := .highProb
  modality := .upper

/-- `TheoremFamily` packaging `locate_near` on `Objects.Setup`. -/
def locateNear_theoremFamily
    {A B O Θ U T D 𝒬 : Type*} [Zero T]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace D]
    [MeasurableSpace 𝒬]
    {P : Measure A} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    (check : (A → B) → 𝒬 → Prop) (R : Set (A → B)) (c : ℝ≥0∞)
    (hL : LocalToGlobal P Q check R c)
    (hmeas : ∀ f : A → B, MeasurableSet {q | ¬ check f q})
    (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    TheoremFamily (Setup A B O Θ U T D) where
  region := {s | s.world.population = P ∧ ∃ f : A → B, Task.Deterministic s.world.task f}
  conclusion := fun s =>
    ∀ f : A → B, Task.Deterministic s.world.task f →
      sampleLaw Q m {qs | Accepts check f τ qs ∧
        s ∉ (NearDetTask (c * ENNReal.ofReal (τ + t)) R : Region A B O Θ U T D)} ≤
        ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))
  family := .bridge
  signature := blackBoxLocateSignature
  proved := fun s hs f hf => by
    have hsub : {qs : Fin m → 𝒬 | Accepts check f τ qs ∧
          s ∉ (NearDetTask (c * ENNReal.ofReal (τ + t)) R : Region A B O Θ U T D)} ⊆
        {qs : Fin m → 𝒬 | Accepts check f τ qs ∧ ∃ s' : Setup A B O Θ U T D,
          s'.world.population = P ∧ Task.Deterministic s'.world.task f ∧
          s' ∉ (NearDetTask (c * ENNReal.ofReal (τ + t)) R : Region A B O Θ U T D)} :=
      fun _ hqs => ⟨hqs.1, s, hs.1, hf, hqs.2⟩
    exact (measure_mono hsub).trans (locate_near hL (hmeas f) ht m)

end TesterCertificates

end OpenTheory.Theorems.Bridge
