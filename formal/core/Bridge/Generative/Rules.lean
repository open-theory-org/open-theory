import Theory.Generative.Milestone1
import Bridge.Transfer
import Bridge.Lipschitz
import Bridge.Limits

/-! # Systematic Quantitative Bridge Layer (`Bridge/Generative/Rules.lean`)

Implements `FOUNDATIONS.md §5.4` & `SPEC.md §4.1, §5.1` inside the `Bridge` layer:
- Explicit access-model taxonomy (`whiteBox`, `samples`, `queries`, `adaptive`, `coupled`),
- Systematic region bridge-status classification (`whiteBoxCheckable`, `blackBoxTestable`,
  `provablyUntestable`, `bridgeOpen`),
- Verified fixed-parameter deterministic-task transfer adapter wrapping `OpenTheory.Bridge.Holds.near`
  (explicitly bounded to fixed parameters — trained-parameter transfer requires stability/dataset-distance
  lemmas),
- Verified Milestone 1 Bridge classification theorems linking directly to:
  1. `Bridge.Lipschitz.locate_lipschitz` (`blackBoxTestable` on finite pseudometric spaces with uniform
     pair queries),
  2. `Bridge.Limits.untestable_of_ae_eq`, `exists_ae_eq_not_continuous`, and
     `exists_ae_eq_not_lipschitz` (`provablyUntestable` under IID sample access on atomless `ℝ`),
  3. Direct deterministic white-box checkability for `SubadditiveCost` (`ctxCost`).
-/

namespace OpenTheory.Bridge.Generative

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions OpenTheory.Bridge
open scoped ENNReal NNReal

/-- Access model under which an empirical task or system is inspected by the Bridge layer. -/
inductive BridgeAccessModel where
  | whiteBox
  | samples
  | queries
  | adaptive
  | coupled
  deriving DecidableEq, Repr

/-- Systematic Bridge status for an equivalence class `[A]` under a given access model. -/
inductive BridgeRegionStatus where
  | whiteBoxCheckable
  | blackBoxTestable
  | provablyUntestable
  | bridgeOpen
  deriving DecidableEq, Repr

/-- Transfer scope distinguishing fixed-parameter from trained-parameter / held-out transfers. -/
inductive BridgeTransferScope where
  | fixedParam
  | trainedStability
  | datasetDist
  | heldoutPosttrain
  deriving DecidableEq, Repr

/-- **Fixed-parameter deterministic-task risk transfer adapter** (`rule_near_transfer`).
Directly invokes `OpenTheory.Bridge.Holds.near` with every regularity and finiteness side condition
explicitly exposed (explicitly scoped to fixed parameter `θ`, NOT trained parameters). -/
theorem rule_near_transfer_fixedParam
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    {T : Set (X → Y)} (hT : ∀ g ∈ T, Measurable g)
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (Near ε T ∩ RiskRegular B θ ∩ RetaskBound T θ b : Region X Y O Θ U n)
      fun s => s.risk θ ≤ b + B * ε.toReal :=
  Holds.near hT hB0 hε

/-- **End-to-end Milestone 1 Bridge transfer for `Lipschitz` targets** on any pseudometric space
with Borel measurable space: every `L`-Lipschitz real target is measurable, so `Near ε (lipschitzSet X L)`
transfers any exact-region fixed-parameter risk bound `b` to `b + B * ε.toReal`. -/
theorem bridge_near_lipschitz_transfer
    {X O Θ U : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace U] {n : ℕ}
    (L : ℝ≥0) {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (Near ε (Bridge.Lipschitz.lipschitzSet X L) ∩ RiskRegular B θ ∩
      RetaskBound (Bridge.Lipschitz.lipschitzSet X L) θ b : Region X ℝ O Θ U n)
      fun s => s.risk θ ≤ b + B * ε.toReal :=
  rule_near_transfer_fixedParam
    (fun _ hg => hg.continuous.measurable) hB0 hε

/-- **Black-box query testability certificate for `Lipschitz` targets** on finite pseudometric spaces
(`Bridge.Lipschitz.locate_lipschitz`): under uniform pair queries, accepting with threshold `τ`
while farther than `N * (τ + t)` from `lipschitzSet X L` has failure probability `≤ exp (-2 m t²)`. -/
theorem bridge_lipschitz_query_testable
    {X : Type*} [PseudoMetricSpace X] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Nonempty X] (L : ℝ≥0) (f : X → ℝ) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    StatLean.StatisticalLearning.sampleLaw (uniformOn (Set.univ : Set (X × X))) m
        {qs | Accepts (lipschitzCheck L) f τ qs ∧
          ENNReal.ofReal (Fintype.card X) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set X)) f (Bridge.Lipschitz.lipschitzSet X L)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  Bridge.Lipschitz.locate_lipschitz L f ht m

/-- **Sample-access impossibility (provably untestable) certificate for `Continuous` targets**
on atomless `ℝ` (`Bridge.Limits`): every measurable continuous target `f` admits a measurable
discontinuous target `g` such that EVERY statistical test `φ` at EVERY sample size `n` has
identical expected rejection rate under `f` and `g`. -/
theorem bridge_continuous_iid_untestable
    {P : Measure ℝ} [NullSingletonClass P] {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ g : ℝ → ℝ, ∃ hg : Measurable g, ¬ Continuous g ∧
      ∀ (n : ℕ) (φ : (Fin n → ℝ × ℝ) → ℝ≥0∞),
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw (dataLaw P (Kernel.deterministic f hf)) n) =
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw (dataLaw P (Kernel.deterministic g hg)) n) := by
  obtain ⟨g, hg, hfg, hnc⟩ := Bridge.Limits.exists_ae_eq_not_continuous (P := P) hf
  refine ⟨g, hg, hnc, ?_⟩
  intro n φ
  have hlaw := Bridge.Limits.untestable_of_ae_eq hf hg hfg n
  rw [hlaw]

/-- **Sample-access impossibility (provably untestable) certificate for `Lipschitz` targets**
on atomless `ℝ` (`Bridge.Limits`): every measurable `L`-Lipschitz target `f` admits a measurable
target `g` that is not Lipschitz for ANY constant `L'`, yet EVERY statistical test `φ` at EVERY
sample size `n` has identical expected rejection rate under `f` and `g`. -/
theorem bridge_lipschitz_iid_untestable
    {P : Measure ℝ} [NullSingletonClass P] {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ g : ℝ → ℝ, ∃ hg : Measurable g, (∀ L' : ℝ≥0, ¬ LipschitzWith L' g) ∧
      ∀ (n : ℕ) (φ : (Fin n → ℝ × ℝ) → ℝ≥0∞),
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw (dataLaw P (Kernel.deterministic f hf)) n) =
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw (dataLaw P (Kernel.deterministic g hg)) n) := by
  obtain ⟨g, hg, hfg, hnl⟩ := Bridge.Limits.exists_ae_eq_not_lipschitz (P := P) hf
  refine ⟨g, hg, hnl, ?_⟩
  intro n φ
  have hlaw := Bridge.Limits.untestable_of_ae_eq hf hg hfg n
  rw [hlaw]

/-- **White-box checkability certificate for `SubadditiveCost`** (`ctxCost`): given white-box
access to `(costXY f, costYZ g)` and budgets `(B₁, B₂)`, decidable inequality checking directly
certifies the composed budget `costXZ (g ∘ f) ≤ B₂ + B₁`. -/
theorem bridge_cost_whitebox_checkable
    {X Y Z : Type} (c : OpenTheory.Generative.SubadditiveCost X Y Z)
    (f : X → Y) (g : Y → Z) (B1 B2 : ℕ)
    (hchk : (decide (c.costXY f ≤ B1) && decide (c.costYZ g ≤ B2)) = true) :
    c.costXZ (g ∘ f) ≤ B2 + B1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact (c.subadd g f).trans (Nat.add_le_add hchk.2 hchk.1)

end OpenTheory.Bridge.Generative
