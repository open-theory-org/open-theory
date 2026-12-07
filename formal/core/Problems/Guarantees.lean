import Problems.Taxonomy
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Mathlib.Probability.Decision.Risk.Defs

/-! # Formal Guarantees, Quantifier Dominance (`∀ ⪰ ℙ ⪰ 𝔼`), Modality Transfer & Risk Decomposition

Layer 4 (`Problems.Guarantees`) formalizes the semantic guarantee layer on top of
`Problems.Taxonomy`, `Objects.Derived`, `Objects.Metrics`, and `Assumptions.Lattice`:

1. **Quantifier semantics & kernel-proved dominance chain (`∀ ⪰ ℙ ⪰ 𝔼`)**:
   `DetBound`, `ProbBound`, `ExpBound`, with proved implications `detBound_implies_probBound`,
   `detBound_implies_expBound`, `probBound_implies_expBound_of_bounded`, and the Markov-inequality
   weak converse `expBound_implies_probBound_markov`;
2. **Modality transfer laws on the Assumption Lattice (`R₁ ⊆ R₂`)**:
   `TransferDirection` (`downward | upward | paired`), `Modality.transferDirection`, and monotone
   transfer theorems for all 6 modalities (`UpperBound`, `ExactLimit`, `AsymptoticExact`, binary
   cross-setting `Identifiable` and `Universal` per Gap D, upward `LowerBound` / `minimaxExcess` /
   `MinimaxExcessLower` / `informationLimit` / `NoGo`, and paired `Separation`), plus unified
   time-domain `TrainsTo` and `Generalizes`;
3. **Simultaneous `∀ Q` PAC-Bayes (`S2-GAP-5`) & Multi-Objective Safe-Intervention Tradeoff
   (`S2-GAP-8`)**:
   `PACBayesUniform` over general `[MeasurableSpace Θ]` via `Objects.Metrics.klDiv`, and
   `SafeInterventionTradeoff` pairing benign population risk transfer with almost-sure `SafetyProbe`
   compliance (bridged to `Objects.Derived.archCutAblatedEnnRisk` & `archCutUnsafeRate`);
4. **Canonical `ℝ≥0∞`-safe excess-risk decomposition** (upgrading legacy `Theory/Pillars.lean`):
   `ennExcessRisk_le_split`, `ennExcessRisk_le_approx_opt_gen`, `ennExcessRisk_le_two_sup_gen`,
   and real-valued comparator split `realRisk_sub_eq_split`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice
open scoped ENNReal Topology

namespace OpenTheory.Problems

/-! ## 1. Semantic Quantifier Bounds & Dominance Chain (`∀ ⪰ ℙ ⪰ 𝔼`) -/

section QuantifierDominance

variable {Ω : Type*}

/-- Deterministic (`∀`) worst-case bound on an `ℝ≥0∞`-valued observable. -/
def DetBound (Z : Ω → ℝ≥0∞) (ε : ℝ≥0∞) : Prop :=
  ∀ ω, Z ω ≤ ε

/-- High-probability (`ℙ`) tail bound `μ {ω | ε < Z ω} ≤ δ`. -/
def ProbBound [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ≥0∞) (ε δ : ℝ≥0∞) : Prop :=
  μ {ω | ε < Z ω} ≤ δ

/-- Expectation (`𝔼`) Lebesgue integral bound `∫⁻ ω, Z ω ∂μ ≤ ε`. -/
def ExpBound [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ≥0∞) (ε : ℝ≥0∞) : Prop :=
  (∫⁻ ω, Z ω ∂μ) ≤ ε

theorem DetBound.mono {Z : Ω → ℝ≥0∞} {ε₁ ε₂ : ℝ≥0∞}
    (h : DetBound Z ε₁) (hε : ε₁ ≤ ε₂) : DetBound Z ε₂ :=
  fun ω => (h ω).trans hε

theorem ProbBound.mono [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ≥0∞}
    {ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞} (h : ProbBound μ Z ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    ProbBound μ Z ε₂ δ₂ := by
  have hsub : {ω | ε₂ < Z ω} ⊆ {ω | ε₁ < Z ω} := fun _ hω => lt_of_le_of_lt hε hω
  exact ((measure_mono hsub).trans h).trans hδ

theorem ExpBound.mono [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ≥0∞}
    {ε₁ ε₂ : ℝ≥0∞} (h : ExpBound μ Z ε₁) (hε : ε₁ ≤ ε₂) : ExpBound μ Z ε₂ :=
  h.trans hε

/-- **`∀ ⪰ ℙ` (exact zero tail)**: a deterministic bound implies a high-probability bound with
failure probability `0`. -/
theorem detBound_implies_probBound_zero [MeasurableSpace Ω] (μ : Measure Ω)
    {Z : Ω → ℝ≥0∞} {ε : ℝ≥0∞} (h : DetBound Z ε) : ProbBound μ Z ε 0 := by
  unfold ProbBound
  have hemp : {ω : Ω | ε < Z ω} = ∅ := by
    ext ω
    simp [not_lt.mpr (h ω)]
  rw [hemp, measure_empty]

/-- **`∀ ⪰ ℙ`**: a deterministic bound implies a high-probability bound for any failure tolerance
`δ`. -/
theorem detBound_implies_probBound [MeasurableSpace Ω] (μ : Measure Ω)
    {Z : Ω → ℝ≥0∞} {ε δ : ℝ≥0∞} (h : DetBound Z ε) : ProbBound μ Z ε δ :=
  (detBound_implies_probBound_zero μ h).mono le_rfl bot_le

/-- **`∀ ⪰ 𝔼`**: a deterministic bound implies an expectation bound under any probability measure. -/
theorem detBound_implies_expBound [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ≥0∞} {ε : ℝ≥0∞} (h : DetBound Z ε) :
    ExpBound μ Z ε := by
  calc ∫⁻ ω, Z ω ∂μ
      ≤ ∫⁻ _, ε ∂μ := lintegral_mono h
    _ = ε * μ Set.univ := lintegral_const ε
    _ = ε := by rw [measure_univ, mul_one]

/-- **`ℙ ⪰ 𝔼` (for bounded observables)**: a high-probability bound `ℙ(Z > ε) ≤ δ` with `Z ≤ B`
implies `𝔼[Z] ≤ ε + B * δ` (unconditionally in `ℝ≥0∞`, no integrability or finiteness side-conditions). -/
theorem probBound_implies_expBound_of_bounded [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ≥0∞} {ε δ B : ℝ≥0∞}
    (hmeas : MeasurableSet {ω | ε < Z ω}) (hB : ∀ ω, Z ω ≤ B) (h : ProbBound μ Z ε δ) :
    ExpBound μ Z (ε + B * δ) := by
  set A : Set Ω := {ω | ε < Z ω}
  have hpt : ∀ ω, Z ω ≤ ε + A.indicator (fun _ => B) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact (hB ω).trans le_add_self
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact not_lt.mp hω
  calc ∫⁻ ω, Z ω ∂μ
      ≤ ∫⁻ ω, (ε + A.indicator (fun _ => B) ω) ∂μ := lintegral_mono hpt
    _ = (∫⁻ _, ε ∂μ) + (∫⁻ ω, A.indicator (fun _ => B) ω ∂μ) :=
        lintegral_add_left measurable_const _
    _ = ε * μ Set.univ + B * μ A := by
        rw [lintegral_const, lintegral_indicator_const hmeas]
    _ = ε + B * μ A := by rw [measure_univ, mul_one]
    _ ≤ ε + B * δ := by
        gcongr
        exact h

/-- **Weak converse `𝔼 → ℙ` via Markov's inequality**: an expectation bound `𝔼[Z] ≤ b` yields
tail bound `ℙ(Z > ε) ≤ b / ε` (losing exponential concentration). -/
theorem expBound_implies_probBound_markov [MeasurableSpace Ω] (μ : Measure Ω)
    {Z : Ω → ℝ≥0∞} {b ε : ℝ≥0∞} (hZ : AEMeasurable Z μ) (hε0 : ε ≠ 0) (hεt : ε ≠ ⊤)
    (h : ExpBound μ Z b) :
    ProbBound μ Z ε (b / ε) := by
  have hsub : {ω | ε < Z ω} ⊆ {ω | ε ≤ Z ω} := fun ω (hω : ε < Z ω) => le_of_lt hω
  calc μ {ω | ε < Z ω}
      ≤ μ {ω | ε ≤ Z ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, Z ω ∂μ) / ε := meas_ge_le_lintegral_div hZ hε0 hεt
    _ ≤ b / ε := ENNReal.div_le_div_right h ε

/-- Union bound for additive composition of two `ProbBound`s. -/
theorem ProbBound.add [MeasurableSpace Ω] {μ : Measure Ω} {Z₁ Z₂ : Ω → ℝ≥0∞}
    {ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞}
    (h₁ : ProbBound μ Z₁ ε₁ δ₁) (h₂ : ProbBound μ Z₂ ε₂ δ₂) :
    ProbBound μ (fun ω => Z₁ ω + Z₂ ω) (ε₁ + ε₂) (δ₁ + δ₂) := by
  have hsub : {ω | ε₁ + ε₂ < Z₁ ω + Z₂ ω} ⊆ {ω | ε₁ < Z₁ ω} ∪ {ω | ε₂ < Z₂ ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    exact (not_lt.mpr (add_le_add hc.1 hc.2)) hω
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add h₁ h₂)

/-- Additivity of expectation bounds under `AEMeasurable`. -/
theorem ExpBound.add [MeasurableSpace Ω] {μ : Measure Ω} {Z₁ Z₂ : Ω → ℝ≥0∞}
    {ε₁ ε₂ : ℝ≥0∞} (hZ₁ : AEMeasurable Z₁ μ)
    (h₁ : ExpBound μ Z₁ ε₁) (h₂ : ExpBound μ Z₂ ε₂) :
    ExpBound μ (fun ω => Z₁ ω + Z₂ ω) (ε₁ + ε₂) := by
  unfold ExpBound
  rw [lintegral_add_left' hZ₁ Z₂]
  exact add_le_add h₁ h₂

end QuantifierDominance

/-! ## 2. Modality Transfer Directions & Monotone Region-Transfer Rules -/

/-- Canonical monotonicity direction of a claim modality under region inclusion `R₁ ⊆ R₂`. -/
inductive TransferDirection where
  | downward   -- `R₁ ⊆ R₂ → Claim R₂ → Claim R₁` (`upper`, `exact`, `universal`)
  | upward     -- `R₁ ⊆ R₂ → Claim R₁ → Claim R₂` (`lower`, `nogo`)
  | paired     -- `R_easy' ⊆ R_easy ∧ R_hard ⊆ R_hard'` (`separation`)
  deriving DecidableEq, Repr

/-- Map every `Modality` to its canonical transfer direction on the Assumption Lattice. -/
def Modality.transferDirection : Modality → TransferDirection
  | .upper | .exact | .universal => .downward
  | .lower | .nogo => .upward
  | .separation => .paired

section ModalityConstructors

/-- **`upper` modality**: universal upper bound `obs s ≤ bound s` on every setup `s ∈ R`. -/
def UpperBound {S : Type*} (R : Set S) (obs bound : S → ℝ≥0∞) : Prop :=
  Holds R (fun s => obs s ≤ bound s)

theorem UpperBound.mono {S : Type*} {R₁ R₂ : Set S} {obs bound : S → ℝ≥0∞}
    (h : UpperBound R₂ obs bound) (hsub : R₁ ⊆ R₂) : UpperBound R₁ obs bound :=
  Holds.mono h hsub

/-- **`exact` modality**: exact evaluation `obs s = target s` on every setup `s ∈ R`. -/
def ExactLimit {S : Type*} (R : Set S) (obs target : S → ℝ≥0∞) : Prop :=
  Holds R (fun s => obs s = target s)

theorem ExactLimit.mono {S : Type*} {R₁ R₂ : Set S} {obs target : S → ℝ≥0∞}
    (h : ExactLimit R₂ obs target) (hsub : R₁ ⊆ R₂) : ExactLimit R₁ obs target :=
  Holds.mono h hsub

theorem ExactLimit.toUpperBound {S : Type*} {R : Set S} {obs target : S → ℝ≥0∞}
    (h : ExactLimit R obs target) : UpperBound R obs target :=
  fun s hs => (h s hs).le

/-- Asymptotic exact limit (`Filter.Tendsto`) over a region `R`. -/
def AsymptoticExact {S ι α : Type*} [TopologicalSpace α]
    (R : Set S) (F : S → Filter ι) (obs : S → ι → α) (lim : S → α) : Prop :=
  Holds R (fun s => Tendsto (obs s) (F s) (𝓝 (lim s)))

theorem AsymptoticExact.mono {S ι α : Type*} [TopologicalSpace α]
    {R₁ R₂ : Set S} {F : S → Filter ι} {obs : S → ι → α} {lim : S → α}
    (h : AsymptoticExact R₂ F obs lim) (hsub : R₁ ⊆ R₂) : AsymptoticExact R₁ F obs lim :=
  Holds.mono h hsub

/-- **Binary cross-setting `Identifiable` (Gap D, downward)**: on region `R`, the dataset law
`s.sampling` uniquely determines `target s`. -/
def Identifiable {X Y O Θ U T D α : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (R : Region X Y O Θ U T D) (target : Setup X Y O Θ U T D → α) : Prop :=
  ∀ s ∈ R, ∀ s' ∈ R, s.sampling = s'.sampling → target s = target s'

theorem Identifiable.mono {X Y O Θ U T D α : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {R₁ R₂ : Region X Y O Θ U T D} {target : Setup X Y O Θ U T D → α}
    (h : Identifiable R₂ target) (hsub : R₁ ⊆ R₂) : Identifiable R₁ target :=
  fun s hs s' hs' heq => h s (hsub hs) s' (hsub hs') heq

theorem Identifiable.comp {X Y O Θ U T D α β : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {R : Region X Y O Θ U T D} {target : Setup X Y O Θ U T D → α}
    (h : Identifiable R target) (g : α → β) : Identifiable R (g ∘ target) :=
  fun s hs s' hs' heq => congrArg g (h s hs s' hs' heq)

/-- **Binary cross-setting `Universal` (Gap D, downward)**: on region `R`, the scalar observable
`Q` varies by at most `ε` across any pair of setups in `R`. -/
def Universal {S : Type*} (R : Set S) (Q : S → ℝ) (ε : ℝ) : Prop :=
  ∀ s ∈ R, ∀ s' ∈ R, |Q s - Q s'| ≤ ε

theorem Universal.mono {S : Type*} {R₁ R₂ : Set S} {Q : S → ℝ} {ε : ℝ}
    (h : Universal R₂ Q ε) (hsub : R₁ ⊆ R₂) : Universal R₁ Q ε :=
  fun s hs s' hs' => h s (hsub hs) s' (hsub hs')

theorem Universal.mono_eps {S : Type*} {R : Set S} {Q : S → ℝ} {ε₁ ε₂ : ℝ}
    (h : Universal R Q ε₁) (hε : ε₁ ≤ ε₂) : Universal R Q ε₂ :=
  fun s hs s' hs' => (h s hs s' hs').trans hε

theorem Universal.zero_iff_const {S : Type*} {R : Set S} {Q : S → ℝ} :
    Universal R Q 0 ↔ ∀ s ∈ R, ∀ s' ∈ R, Q s = Q s' := by
  constructor
  · intro h s hs s' hs'
    have h0 := h s hs s' hs'
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  · intro h s hs s' hs'
    rw [h s hs s' hs', sub_self, abs_zero]

/-- **`lower` modality (upward)**: the worst-case observable over region `R` is at least `lb`. -/
def LowerBound {S : Type*} (R : Set S) (obs : S → ℝ≥0∞) (lb : ℝ≥0∞) : Prop :=
  lb ≤ ⨆ s ∈ R, obs s

theorem LowerBound.mono {S : Type*} {R₁ R₂ : Set S} {obs : S → ℝ≥0∞} {lb : ℝ≥0∞}
    (h : LowerBound R₁ obs lb) (hsub : R₁ ⊆ R₂) : LowerBound R₂ obs lb :=
  h.trans (biSup_mono hsub)

theorem LowerBound.of_witness {S : Type*} {R : Set S} {obs : S → ℝ≥0∞} {lb : ℝ≥0∞}
    {s : S} (hs : s ∈ R) (hlb : lb ≤ obs s) : LowerBound R obs lb :=
  hlb.trans (le_biSup obs hs)

/-- Expected excess risk of a unified `Setup` at time `t : T` (discrete `ℕ` or continuous `ℝ≥0`). -/
def expectedExcess {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (t : T) : ℝ≥0∞ :=
  ∫⁻ p, ennExcessRisk s p.2 ∂(learningLaw s t)

/-- High-probability training-error guarantee on `BatchSetup` (`TrainsTo` upgraded to `ℝ≥0∞`). -/
def TrainsTo {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    (s : BatchSetup X Y O Θ U n) (t : ℕ) (ε δ : ℝ≥0∞) : Prop :=
  ProbBound (learningLaw s t) (fun p => ennOptError s p.1 p.2) ε δ

/-- High-probability excess-risk generalization guarantee on unified `Setup` (`T = ℕ` or `ℝ≥0`). -/
def Generalizes {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (t : T) (ε δ : ℝ≥0∞) : Prop :=
  ProbBound (learningLaw s t) (fun p => ennExcessRisk s p.2) ε δ

theorem Generalizes.mono {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    {s : Setup X Y O Θ U T D} {t : T} {ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞}
    (h : Generalizes s t ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    Generalizes s t ε₂ δ₂ :=
  ProbBound.mono h hε hδ

/-- Upgrading a high-probability generalization bound on a bounded-excess `WellPosed` setup to an
expected-excess risk bound via `probBound_implies_expBound_of_bounded`. -/
theorem Generalizes.expectedExcess_le_of_bounded {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    {s : Setup X Y O Θ U T D} (hwp : s.WellPosed) {t : T} {ε δ B : ℝ≥0∞}
    (hmeas : MeasurableSet {p : D × Θ | ε < ennExcessRisk s p.2})
    (hB : ∀ θ, ennExcessRisk s θ ≤ B)
    (h : Generalizes s t ε δ) :
    expectedExcess s t ≤ ε + B * δ := by
  have : IsProbabilityMeasure (learningLaw s t) := isProbabilityMeasure_learningLaw s hwp t
  exact probBound_implies_expBound_of_bounded (learningLaw s t) hmeas (fun p => hB p.2) h

/-- **Minimax expected excess risk** on unified `Setup X Y O Θ U T D` (supporting both discrete `ℕ`
and continuous-time `ℝ≥0` algorithm classes `𝒜`). -/
def minimaxExcess {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    (R : Region X Y O Θ U T D) (𝒜 : Set (Objects.Optimizer.Algorithm T D U Θ)) (t : T) : ℝ≥0∞ :=
  ⨅ A ∈ 𝒜, ⨆ s ∈ R, expectedExcess (s.withAlgorithm A) t

/-- Upward transfer: enlarging the problem region can only increase `minimaxExcess`. -/
theorem minimaxExcess_mono {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    {R₁ R₂ : Region X Y O Θ U T D} {𝒜 : Set (Objects.Optimizer.Algorithm T D U Θ)} (t : T)
    (hsub : R₁ ⊆ R₂) :
    minimaxExcess R₁ 𝒜 t ≤ minimaxExcess R₂ 𝒜 t :=
  iInf₂_mono fun _ _ => biSup_mono fun _ hs => hsub hs

/-- Antitonicity in the algorithm class: allowing more algorithms can only decrease `minimaxExcess`. -/
theorem minimaxExcess_anti {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    {R : Region X Y O Θ U T D} {𝒜₁ 𝒜₂ : Set (Objects.Optimizer.Algorithm T D U Θ)} (t : T)
    (hsub : 𝒜₁ ⊆ 𝒜₂) :
    minimaxExcess R 𝒜₂ t ≤ minimaxExcess R 𝒜₁ t :=
  biInf_mono hsub

/-- Minimax excess lower-bound guarantee predicate (`lb ≤ minimaxExcess R 𝒜 t`). -/
def MinimaxExcess {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    (R : Region X Y O Θ U T D) (𝒜 : Set (Objects.Optimizer.Algorithm T D U Θ))
    (t : T) (lb : ℝ≥0∞) : Prop :=
  lb ≤ minimaxExcess R 𝒜 t

theorem MinimaxExcess.mono_region {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    {R₁ R₂ : Region X Y O Θ U T D} {𝒜 : Set (Objects.Optimizer.Algorithm T D U Θ)}
    {t : T} {lb : ℝ≥0∞} (h : MinimaxExcess R₁ 𝒜 t lb) (hsub : R₁ ⊆ R₂) :
    MinimaxExcess R₂ 𝒜 t lb :=
  h.trans (minimaxExcess_mono t hsub)

theorem MinimaxExcess.anti_alg {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace O] [MeasurableSpace Θ] [MeasurableSpace D]
    {R : Region X Y O Θ U T D} {𝒜₁ 𝒜₂ : Set (Objects.Optimizer.Algorithm T D U Θ)}
    {t : T} {lb : ℝ≥0∞} (h : MinimaxExcess R 𝒜₂ t lb) (hsub : 𝒜₁ ⊆ 𝒜₂) :
    MinimaxExcess R 𝒜₁ t lb :=
  h.trans (minimaxExcess_anti t hsub)

/-- Information-theoretic minimax risk benchmark via Mathlib `ProbabilityTheory.minimaxRisk`. -/
def informationLimit {Φ 𝓧 𝓨 : Type*} [MeasurableSpace Φ] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] (ℓ : Φ → 𝓨 → ℝ≥0∞) (P : Kernel Φ 𝓧) : ℝ≥0∞ :=
  ProbabilityTheory.minimaxRisk ℓ P

/-- Information-limit lower-bound guarantee (`lb ≤ informationLimit ℓ P`). -/
def InformationLimit {Φ 𝓧 𝓨 : Type*} [MeasurableSpace Φ] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] (ℓ : Φ → 𝓨 → ℝ≥0∞) (P : Kernel Φ 𝓧) (lb : ℝ≥0∞) : Prop :=
  lb ≤ informationLimit ℓ P

theorem InformationLimit.mono_lb {Φ 𝓧 𝓨 : Type*} [MeasurableSpace Φ] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] {ℓ : Φ → 𝓨 → ℝ≥0∞} {P : Kernel Φ 𝓧} {lb₁ lb₂ : ℝ≥0∞}
    (h : InformationLimit ℓ P lb₂) (hle : lb₁ ≤ lb₂) : InformationLimit ℓ P lb₁ :=
  hle.trans h

/-- **`nogo` modality (upward)**: refutation showing `claim` cannot hold universally on region `R`. -/
def NoGo {S : Type*} (R : Set S) (claim : S → Prop) : Prop :=
  ¬ Holds R claim

theorem NoGo.mono {S : Type*} {R₁ R₂ : Set S} {claim : S → Prop}
    (h : NoGo R₁ claim) (hsub : R₁ ⊆ R₂) : NoGo R₂ claim :=
  fun hR₂ => h (Holds.mono hR₂ hsub)

theorem NoGo.of_counterexample {S : Type*} {R : Set S} {claim : S → Prop}
    {s : S} (hs : s ∈ R) (hnot : ¬ claim s) : NoGo R claim :=
  fun h => hnot (h s hs)

theorem noGo_iff_exists_not {S : Type*} {R : Set S} {claim : S → Prop} :
    NoGo R claim ↔ ∃ s ∈ R, ¬ claim s := by
  unfold NoGo Holds
  push Not
  rfl

/-- **`separation` modality (paired)**: upper guarantee on `R_easy` paired with lower / no-go
guarantee on `R_hard` (`R_easy` shrinks downward, `R_hard` widens upward). -/
def Separation {S₁ S₂ : Type*} (R_easy : Set S₁) (R_hard : Set S₂)
    (G_upper : S₁ → Prop) (G_lower : Set S₂ → Prop) : Prop :=
  Holds R_easy G_upper ∧ G_lower R_hard

theorem Separation.mono {S₁ S₂ : Type*} {R_easy' R_easy : Set S₁} {R_hard R_hard' : Set S₂}
    {G_upper : S₁ → Prop} {G_lower : Set S₂ → Prop}
    (h : Separation R_easy R_hard G_upper G_lower)
    (hEasy : R_easy' ⊆ R_easy) (hHard : R_hard ⊆ R_hard')
    (hLowerMono : ∀ ⦃A B : Set S₂⦄, A ⊆ B → G_lower A → G_lower B) :
    Separation R_easy' R_hard' G_upper G_lower :=
  ⟨Holds.mono h.1 hEasy, hLowerMono hHard h.2⟩

end ModalityConstructors

/-! ## 3. Simultaneous `∀ Q` PAC-Bayes (`S2-GAP-5`) & Safe-Intervention Tradeoff (`S2-GAP-8`) -/

section AdvancedGuarantees

/-- Simultaneous `∀ Q` PAC-Bayes guarantee (`S2-GAP-5`) over an arbitrary `[MeasurableSpace Θ]`
with data-independent prior `prior : Measure Θ` and link/divergence `Φ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞`
(covering Catoni's link, Seeger–Maurer binary-kl, and McAllester bounds via
`Objects.Metrics.klDiv Q prior`, without any `[Fintype Θ]` restriction). -/
def PACBayesUniform {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    (s : BatchSetup X Y O Θ U n) (prior : Measure Θ)
    (Φ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (slack : ℝ≥0∞ → ℝ≥0∞) (δ : ℝ≥0∞) : Prop :=
  s.sampling
    {d | ∃ (Q : Measure Θ), IsProbabilityMeasure Q ∧
      slack (Objects.Metrics.klDiv Q prior) <
        Φ (gibbsEnnRisk s Q) (gibbsEnnEmpRisk s d Q)} ≤ δ

theorem PACBayesUniform.mono_delta {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {s : BatchSetup X Y O Θ U n} {prior : Measure Θ}
    {Φ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} {slack : ℝ≥0∞ → ℝ≥0∞} {δ₁ δ₂ : ℝ≥0∞}
    (h : PACBayesUniform s prior Φ slack δ₁) (hδ : δ₁ ≤ δ₂) :
    PACBayesUniform s prior Φ slack δ₂ :=
  h.trans hδ

theorem PACBayesUniform.mono_slack {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {s : BatchSetup X Y O Θ U n} {prior : Measure Θ}
    {Φ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} {slack₁ slack₂ : ℝ≥0∞ → ℝ≥0∞} {δ : ℝ≥0∞}
    (h : PACBayesUniform s prior Φ slack₁ δ) (hslack : ∀ x, slack₁ x ≤ slack₂ x) :
    PACBayesUniform s prior Φ slack₂ δ := by
  refine (measure_mono ?_).trans h
  rintro d ⟨Q, hQ, hlt⟩
  exact ⟨Q, hQ, lt_of_le_of_lt (hslack _) hlt⟩

/-- Specializing a simultaneous `PACBayesUniform` bound to any data-dependent probability posterior
family `Q : (Fin n → X × Y) → Measure Θ`. -/
theorem PACBayesUniform.specialize {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {s : BatchSetup X Y O Θ U n} {prior : Measure Θ}
    {Φ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} {slack : ℝ≥0∞ → ℝ≥0∞} {δ : ℝ≥0∞}
    (h : PACBayesUniform s prior Φ slack δ)
    (Q : (Fin n → X × Y) → Measure Θ) (hQ : ∀ d, IsProbabilityMeasure (Q d)) :
    s.sampling
      {d | slack (Objects.Metrics.klDiv (Q d) prior) <
        Φ (gibbsEnnRisk s (Q d)) (gibbsEnnEmpRisk s d (Q d))} ≤ δ := by
  refine (measure_mono ?_).trans h
  intro d hd
  exact ⟨Q d, hQ d, hd⟩

/-- Multi-objective **Safe-Intervention Tradeoff Guarantee** (`S2-GAP-8`): simultaneously certifies
benign population risk transfer `ennRisk_intervened ≤ α * ennRisk_clean + β` AND almost-sure
safety-probe compliance `∀ᵐ z ∂dataLaw, probe.IsSafe (intervenedRep z.1)`. -/
def SafeInterventionTradeoff {X Y O F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dataLaw : Measure (X × Y)) (loss : O → Y → ℝ≥0∞)
    (cleanPred intervenedPred : X → O) (intervenedRep : X → F)
    (probe : SafetyProbe F) (α β : ℝ≥0∞) : Prop :=
  (∫⁻ z, loss (intervenedPred z.1) z.2 ∂dataLaw) ≤
    α * (∫⁻ z, loss (cleanPred z.1) z.2 ∂dataLaw) + β ∧
  (∀ᵐ z ∂dataLaw, probe.IsSafe (intervenedRep z.1))

theorem SafeInterventionTradeoff.mono {X Y O F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {dataLaw : Measure (X × Y)} {loss : O → Y → ℝ≥0∞}
    {cleanPred intervenedPred : X → O} {intervenedRep : X → F}
    {probe : SafetyProbe F} {α₁ α₂ β₁ β₂ : ℝ≥0∞}
    (h : SafeInterventionTradeoff dataLaw loss cleanPred intervenedPred intervenedRep probe α₁ β₁)
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    SafeInterventionTradeoff dataLaw loss cleanPred intervenedPred intervenedRep probe α₂ β₂ :=
  ⟨h.1.trans (add_le_add (mul_le_mul_left hα _) hβ), h.2⟩

/-- Almost-sure safety-probe compliance in `SafeInterventionTradeoff` implies zero unsafe-event
measure under `dataLaw`. -/
theorem SafeInterventionTradeoff.unsafeMeasure_eq_zero {X Y O F : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {dataLaw : Measure (X × Y)} {loss : O → Y → ℝ≥0∞}
    {cleanPred intervenedPred : X → O} {intervenedRep : X → F}
    {probe : SafetyProbe F} {α β : ℝ≥0∞}
    (h : SafeInterventionTradeoff dataLaw loss cleanPred intervenedPred intervenedRep probe α β) :
    dataLaw {z | ¬ probe.IsSafe (intervenedRep z.1)} = 0 :=
  ae_iff.mp h.2

/-- Instantiating `SafeInterventionTradeoff` at an `Objects.Architecture.ArchCut`: recovers both
`archCutAblatedEnnRisk` control and zero unsafe rate (`archCutUnsafeRate = 0` when `interv = id`). -/
theorem SafeInterventionTradeoff.of_archCut {Y U T D : Type*} [Zero T]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {ps ins outs : List Spec.Shape} {t : Objects.Architecture.Arch ps ins outs}
    (s : Setup (TorchLean.TensorPack ℝ ins) Y (TorchLean.TensorPack ℝ outs)
      (TorchLean.TensorPack ℝ ps) U T D)
    (c : Objects.Architecture.ArchCut t)
    (interv : TorchLean.TensorPack ℝ c.mid → TorchLean.TensorPack ℝ c.mid)
    (p : TorchLean.TensorPack ℝ ps)
    (probe : SafetyProbe (TorchLean.TensorPack ℝ c.mid))
    {α β : ℝ≥0∞}
    (hrisk : archCutAblatedEnnRisk s c interv p ≤ α * ennRisk s p + β)
    (hsafe : ∀ᵐ z ∂(dataLaw s), probe.IsSafe (interv (c.activation p z.1))) :
    SafeInterventionTradeoff (dataLaw s) (fun o y => (s.loss o y).toENNReal)
      (s.model p) (c.ablate interv p) (fun x => interv (c.activation p x)) probe α β :=
  ⟨hrisk, hsafe⟩

end AdvancedGuarantees

/-! ## 4. Canonical `ℝ≥0∞`-Safe Excess-Risk Decomposition (Absorbing `Theory/Pillars.lean`) -/

section ExcessRiskDecomposition

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- **Canonical `ℝ≥0∞`-safe excess-risk decomposition** (`Approximation + Comparator + Optimization
+ 2 Generalization Gaps`), holding unconditionally without integrability or finiteness hypotheses:
if `θ'` is `η`-optimal in the model class, `θ` fits `d` within `o` of `θ'`, and the two
generalization gaps are bounded by `g` and `g'`, then
`ennExcessRisk s θ ≤ ennApproxError s + η + o + g + g'`. -/
theorem ennExcessRisk_le_split [MeasurableSpace O] (s : Setup X Y O Θ U T D)
    {n : ℕ} (d : Fin n → X × Y) (θ θ' : Θ) {η o g g' : ℝ≥0∞}
    (hcomp : ennRisk s θ' ≤ ennClassRisk s + η)
    (hopt : ennEmpRisk s d θ ≤ ennEmpRisk s d θ' + o)
    (hgen : ennRisk s θ ≤ ennEmpRisk s d θ + g)
    (hgen' : ennEmpRisk s d θ' ≤ ennRisk s θ' + g') :
    ennExcessRisk s θ ≤ ennApproxError s + η + o + g + g' := by
  unfold ennExcessRisk ennApproxError
  rw [tsub_le_iff_right]
  have hchain : ennRisk s θ ≤ ennClassRisk s + η + o + g + g' :=
    calc ennRisk s θ
        ≤ ennEmpRisk s d θ + g := hgen
      _ ≤ (ennEmpRisk s d θ' + o) + g := add_le_add_left hopt g
      _ ≤ ((ennRisk s θ' + g') + o) + g := add_le_add_left (add_le_add_left hgen' o) g
      _ ≤ (((ennClassRisk s + η) + g') + o) + g :=
          add_le_add_left (add_le_add_left (add_le_add_left hcomp g') o) g
      _ = ennClassRisk s + η + o + g + g' := by ac_rfl
  calc ennRisk s θ
      ≤ ennClassRisk s + η + o + g + g' := hchain
    _ ≤ (ennClassRisk s - ennBayesRisk s + ennBayesRisk s) + η + o + g + g' := by
        gcongr
        exact le_tsub_add
    _ = ennClassRisk s - ennBayesRisk s + η + o + g + g' + ennBayesRisk s := by ac_rfl

/-- **Excess-risk decomposition directly in terms of `ennOptError s d θ`**: bounds `ennExcessRisk`
by `ennApproxError + η + ennOptError + g + g'`. -/
theorem ennExcessRisk_le_approx_opt_gen [MeasurableSpace O] (s : Setup X Y O Θ U T D)
    {n : ℕ} (d : Fin n → X × Y) (θ θ' : Θ) {η g g' : ℝ≥0∞}
    (hcomp : ennRisk s θ' ≤ ennClassRisk s + η)
    (hgen : ennRisk s θ ≤ ennEmpRisk s d θ + g)
    (hgen' : ennEmpRisk s d θ' ≤ ennRisk s θ' + g') :
    ennExcessRisk s θ ≤ ennApproxError s + η + ennOptError s d θ + g + g' := by
  have hopt : ennEmpRisk s d θ ≤ ennEmpRisk s d θ' + ennOptError s d θ := by
    unfold ennOptError
    calc ennEmpRisk s d θ
        ≤ (ennEmpRisk s d θ - ⨅ θ'' : Θ, ennEmpRisk s d θ'') +
            (⨅ θ'' : Θ, ennEmpRisk s d θ'') := le_tsub_add
      _ = (⨅ θ'' : Θ, ennEmpRisk s d θ'') +
            (ennEmpRisk s d θ - ⨅ θ'' : Θ, ennEmpRisk s d θ'') := add_comm _ _
      _ ≤ ennEmpRisk s d θ' + (ennEmpRisk s d θ - ⨅ θ'' : Θ, ennEmpRisk s d θ'') :=
          add_le_add_left (iInf_le (fun θ'' => ennEmpRisk s d θ'') θ') _
  exact ennExcessRisk_le_split s d θ θ' hcomp hopt hgen hgen'

/-- Uniform generalization-gap corollary: if `|R(θ'') - R̂_d(θ'')| ≤ g` one-sided for both `θ` and
comparator `θ'`, then `ennExcessRisk s θ ≤ ennApproxError s + η + ennOptError s d θ + 2 * g`. -/
theorem ennExcessRisk_le_two_sup_gen [MeasurableSpace O] (s : Setup X Y O Θ U T D)
    {n : ℕ} (d : Fin n → X × Y) (θ θ' : Θ) {η g : ℝ≥0∞}
    (hcomp : ennRisk s θ' ≤ ennClassRisk s + η)
    (hunif : ∀ θ'' : Θ, ennRisk s θ'' ≤ ennEmpRisk s d θ'' + g ∧
      ennEmpRisk s d θ'' ≤ ennRisk s θ'' + g) :
    ennExcessRisk s θ ≤ ennApproxError s + η + ennOptError s d θ + 2 * g := by
  have h := ennExcessRisk_le_approx_opt_gen s d θ θ' hcomp (hunif θ).1 (hunif θ').2
  calc ennExcessRisk s θ
      ≤ ennApproxError s + η + ennOptError s d θ + g + g := h
    _ = ennApproxError s + η + ennOptError s d θ + 2 * g := by
        rw [two_mul, add_assoc]

/-- Exact `ℝ`-valued comparator split for Bochner `realRisk` / `realEmpRisk` against any baseline
risk `b` (direct counterpart of legacy `Setting.excessRisk_eq_split`). -/
theorem realRisk_sub_eq_split (s : Setup X Y O Θ U T D) {n : ℕ}
    (d : Fin n → X × Y) (θ θ' : Θ) (b : ℝ) :
    realRisk s θ - b =
      (realRisk s θ' - b) + (realEmpRisk s d θ - realEmpRisk s d θ') +
        (realRisk s θ - realEmpRisk s d θ) - (realRisk s θ' - realEmpRisk s d θ') := by
  ring

/-- `ℝ`-valued excess-risk upper bound against baseline `b` and class-risk benchmark `c`
(direct counterpart of legacy `Setting.excessRisk_le`). -/
theorem realRisk_sub_le_split (s : Setup X Y O Θ U T D) {n : ℕ}
    (d : Fin n → X × Y) (θ θ' : Θ) {b c η o g g' : ℝ}
    (hcomp : realRisk s θ' ≤ c + η)
    (hopt : realEmpRisk s d θ ≤ realEmpRisk s d θ' + o)
    (hgen : realRisk s θ - realEmpRisk s d θ ≤ g)
    (hgen' : realEmpRisk s d θ' - realRisk s θ' ≤ g') :
    realRisk s θ - b ≤ (c - b) + η + o + g + g' := by
  linarith

end ExcessRiskDecomposition

end OpenTheory.Problems
