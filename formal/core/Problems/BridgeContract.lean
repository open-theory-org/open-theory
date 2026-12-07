import Objects.Setup
import Objects.Metrics
import Assumptions.Lattice
import Mathlib.MeasureTheory.Measure.Prod

/-! # Typed Access-Model Lattice, Bridge Certificates, and Coupled Near-Transfer Contracts

Layer 4 (`Problems.BridgeContract`) formalizes the Quantitative Bridge contract separating
assumption checking/testing from theorem transfer and surfacing residual untestable assumptions:
* **6-element `PartialOrder AccessModel` (`S2-GAP-10`)**:
  `{fixedDesign, samples, twoSamples, queries, adaptive, whiteBox}` with `whiteBox` as unique top
  element, verified antisymmetry/transitivity (`decide`), and non-linearity witnesses;
* **Exhaustive `BridgeStatus`** (`whiteBox`, `testable`, `untestable`, `openGap`);
* **Semantic certificates**:
  - `WhiteBoxCert` (computable `Bool` checker + kernel soundness),
  - `LocalToGlobalCert` (violation rate → `nearRegion` modulus),
  - `BlackBoxTesterCert` / `TesterCert` (with upward simulation monotonicity `of_le` /
    `testable_of_le`),
  - `UntestableCert` / `NoGoCert` (with downward simulation monotonicity `of_simulation` via TV
    data-processing `tvDist_comp_le`, plus Le Cam testing-error lower bound);
* **Transfer channels & residual assumptions**:
  - `TransferChannel` (`fixedParam`, `trainedStability`, `trainedPureDP`, `datasetDistribution`,
    `surrogateCalibration`, `heldoutPosttrain`),
  - `ResidualAssumptions` (explicitly naming unchecked assumptions carried forward),
  - Fibered `NearTransferContract` + end-to-end **`tester_compose_nearTransfer`**;
* **`CoupledEmpiricalBridgeContract` (`S2-GAP-10`)** unifying product-space empirical Bridge
  bounds `(μ_loc.prod μ_train)` and `(heldoutLaw.prod twoSampleLaw)` with proved union bound
  `CoupledEmpiricalBridgeContract.joint_failure_le`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory.Objects OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice
open scoped ENNReal

namespace OpenTheory.Problems

/-! ## 6-Element Access-Model Poset (`S2-GAP-10`) -/

/-- **6-element Access-Model Poset (`S2-GAP-10`)** under which an assumption is checked or tested,
ordered by canonical simulation strength:
* `fixedDesign ≤ queries ≤ adaptive ≤ whiteBox`,
* `samples ≤ queries ≤ adaptive ≤ whiteBox`,
* `samples ≤ twoSamples ≤ whiteBox`,
with `whiteBox` as the unique top element. -/
inductive AccessModel where
  | fixedDesign   -- labels only at fixed design points (off-support untestability)
  | samples       -- single-law IID / sample access to `P_X ⊗ κ`
  | twoSamples    -- paired samples from `(P_ref, P_deploy)` (two-sample IPM/KL/W₁ testing)
  | queries       -- sample access + black-box target queries at chosen `x`
  | adaptive      -- interactive / adaptive query-feedback access
  | whiteBox      -- full inspection of model/code/architecture representation (unique top)
  deriving DecidableEq, Repr

/-- Decidable order relation implementing the exact 6-element `AccessModel` Hasse diagram. -/
def AccessModel.leBool : AccessModel → AccessModel → Bool
  | .fixedDesign, .fixedDesign | .fixedDesign, .queries | .fixedDesign, .adaptive
  | .fixedDesign, .whiteBox => true
  | .samples, .samples | .samples, .twoSamples | .samples, .queries | .samples, .adaptive
  | .samples, .whiteBox => true
  | .twoSamples, .twoSamples | .twoSamples, .whiteBox => true
  | .queries, .queries | .queries, .adaptive | .queries, .whiteBox => true
  | .adaptive, .adaptive | .adaptive, .whiteBox => true
  | .whiteBox, .whiteBox => true
  | _, _ => false

instance : PartialOrder AccessModel where
  le a b := a.leBool b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

instance : DecidableRel (· ≤ · : AccessModel → AccessModel → Prop) :=
  fun a b => inferInstanceAs (Decidable (a.leBool b = true))

theorem fixedDesign_le_queries : AccessModel.fixedDesign ≤ AccessModel.queries := rfl
theorem samples_le_twoSamples : AccessModel.samples ≤ AccessModel.twoSamples := rfl
theorem samples_le_queries : AccessModel.samples ≤ AccessModel.queries := rfl
theorem queries_le_adaptive : AccessModel.queries ≤ AccessModel.adaptive := rfl
theorem adaptive_le_whiteBox : AccessModel.adaptive ≤ AccessModel.whiteBox := rfl
theorem le_whiteBox (a : AccessModel) : a ≤ AccessModel.whiteBox := by cases a <;> rfl

/-- Genuine non-linearity witnesses separating incomparable access models. -/
theorem not_fixedDesign_le_samples : ¬ (AccessModel.fixedDesign ≤ AccessModel.samples) := by decide
theorem not_samples_le_fixedDesign : ¬ (AccessModel.samples ≤ AccessModel.fixedDesign) := by decide
theorem not_twoSamples_le_queries : ¬ (AccessModel.twoSamples ≤ AccessModel.queries) := by decide
theorem not_queries_le_twoSamples : ¬ (AccessModel.queries ≤ AccessModel.twoSamples) := by decide

/-! ## Bridge Status Classification & Semantic Certificates -/

/-- Exhaustive Bridge status classification for `(Region, AccessModel)`. -/
inductive BridgeStatus where
  | whiteBox     -- deterministically checkable (`ε = 0, δ = 0`) under `whiteBox`
  | testable     -- black-box testable with proved sample/query complexity & local-to-global bound
  | untestable   -- provably untestable (information-theoretic no-go under this access model)
  | openGap      -- neither tester nor impossibility proof known yet
  deriving DecidableEq, Repr

/-- Semantic white-box checker certificate: computable `Bool` checker + kernel soundness proof. -/
structure WhiteBoxCert {α : Type*} (P : α → Prop) where
  check : α → Bool
  sound : ∀ a, check a = true → P a

/-- Conjunction of two white-box certificates. -/
def WhiteBoxCert.and {α : Type*} {P Q : α → Prop}
    (c₁ : WhiteBoxCert P) (c₂ : WhiteBoxCert Q) : WhiteBoxCert (fun a => P a ∧ Q a) where
  check := fun a => c₁.check a && c₂.check a
  sound := fun a h => by
    have hboth := Bool.and_eq_true_iff.mp h
    exact ⟨c₁.sound a hboth.1, c₂.sound a hboth.2⟩

/-- Semantic local-to-global certificate turning a local violation rate into membership in a
metric neighborhood `nearRegion (modulus τ)`. -/
structure LocalToGlobalCert (S : Type*) (exactRegion : Set S) (nearRegion : ℝ≥0∞ → Set S) where
  violationRate : S → ℝ
  modulus : ℝ → ℝ≥0∞
  exact_zero : ∀ s ∈ exactRegion, violationRate s = 0
  local_to_global : ∀ (s : S) (τ : ℝ), violationRate s ≤ τ → s ∈ nearRegion (modulus τ)

/-- Contrapositive form: any setup outside `nearRegion (modulus τ)` exhibits violation rate
strictly exceeding `τ`. -/
theorem LocalToGlobalCert.violation_gt_of_not_mem {S : Type*}
    {exactRegion : Set S} {nearRegion : ℝ≥0∞ → Set S}
    (c : LocalToGlobalCert S exactRegion nearRegion) {s : S} {τ : ℝ}
    (hnot : s ∉ nearRegion (c.modulus τ)) :
    τ < c.violationRate s := by
  by_contra hle
  exact hnot (c.local_to_global s τ (not_lt.mp hle))

/-- Semantic black-box tester certificate: observation law, acceptance event, soundness outside
`nearRegion (radius τ t)`, and completeness on `exactRegion`. -/
structure BlackBoxTesterCert (S Ω : Type*) [MeasurableSpace Ω]
    (exactRegion : Set S) (nearRegion : ℝ≥0∞ → Set S) where
  access : AccessModel
  obsLaw : S → ℕ → Measure Ω
  accepts : ℕ → Ω → Prop
  radius : ℝ → ℝ → ℝ≥0∞              -- `(τ, t) ↦ ε`
  failProb : ℕ → ℝ → ℝ≥0∞            -- `(m, t) ↦ δ`
  sound : ∀ (s : S) (m : ℕ) (τ t : ℝ), 0 ≤ t →
    s ∉ nearRegion (radius τ t) → obsLaw s m {ω | accepts m ω} ≤ failProb m t
  complete : ∀ (s : S) (m : ℕ) (_τ t : ℝ), 0 ≤ t →
    s ∈ exactRegion → obsLaw s m {ω | ¬ accepts m ω} ≤ failProb m t

/-- Convenience alias for `BlackBoxTesterCert`. -/
abbrev TesterCert := @BlackBoxTesterCert

/-- **Upward simulation monotonicity for testers**: any black-box tester valid under access model
`a₁` immediately yields a valid tester under any stronger access model `a₂` (`a₁ ≤ a₂`). -/
def BlackBoxTesterCert.of_le {S Ω : Type*} [MeasurableSpace Ω]
    {exactRegion : Set S} {nearRegion : ℝ≥0∞ → Set S}
    (cert : BlackBoxTesterCert S Ω exactRegion nearRegion)
    {a₂ : AccessModel} (_hle : cert.access ≤ a₂) :
    BlackBoxTesterCert S Ω exactRegion nearRegion where
  access := a₂
  obsLaw := cert.obsLaw
  accepts := cert.accepts
  radius := cert.radius
  failProb := cert.failProb
  sound := cert.sound
  complete := cert.complete

/-- Testability predicate at a given `AccessModel`: there exists a black-box tester certificate
requiring access at most `a` (`cert.access ≤ a`). -/
def IsBlackBoxTestable {S : Type*} (a : AccessModel)
    (exactRegion : Set S) (nearRegion : ℝ≥0∞ → Set S) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (cert : BlackBoxTesterCert S Ω exactRegion nearRegion),
    cert.access ≤ a

/-- Upward monotonicity of `IsBlackBoxTestable` along `AccessModel` (`a₁ ≤ a₂`). -/
theorem testable_of_le {S : Type*} {a₁ a₂ : AccessModel} (hle : a₁ ≤ a₂)
    {exactRegion : Set S} {nearRegion : ℝ≥0∞ → Set S}
    (htest : IsBlackBoxTestable a₁ exactRegion nearRegion) :
    IsBlackBoxTestable a₂ exactRegion nearRegion := by
  obtain ⟨Ω, inst, cert, hacc⟩ := htest
  exact ⟨Ω, inst, cert, hacc.trans hle⟩

/-- Semantic untestability / information-theoretic no-go certificate under `access`. -/
structure UntestableCert (S Ω : Type*) [MeasurableSpace Ω] (R : Set S) where
  access : AccessModel
  obsLaw : S → Measure Ω
  witnessIn : S
  witnessOut : S
  mem_in : witnessIn ∈ R
  not_mem_out : witnessOut ∉ R
  tv_slack : ℝ≥0∞
  indistinguishable : Metrics.tvDist (obsLaw witnessIn) (obsLaw witnessOut) ≤ tv_slack

/-- Convenience alias for `UntestableCert`. -/
abbrev NoGoCert := @UntestableCert

/-- **Downward simulation monotonicity for untestability**: any `UntestableCert` at stronger
access `a₂` yields an `UntestableCert` at weaker access `a₁ ≤ a₂` via any Markov reduction
channel `κ` (using TV data-processing `tvDist_comp_le`). -/
def UntestableCert.of_simulation {S Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {R : Set S} (cert : UntestableCert S Ω₂ R) (a₁ : AccessModel) (_hsim : a₁ ≤ cert.access)
    (κ : Kernel Ω₂ Ω₁) [IsMarkovKernel κ]
    [IsProbabilityMeasure (cert.obsLaw cert.witnessIn)]
    [IsProbabilityMeasure (cert.obsLaw cert.witnessOut)] :
    UntestableCert S Ω₁ R where
  access := a₁
  obsLaw := fun s => κ ∘ₘ cert.obsLaw s
  witnessIn := cert.witnessIn
  witnessOut := cert.witnessOut
  mem_in := cert.mem_in
  not_mem_out := cert.not_mem_out
  tv_slack := cert.tv_slack
  indistinguishable := (Metrics.tvDist_comp_le _ _ κ).trans cert.indistinguishable

/-- Untestability predicate at a given `AccessModel` with TV slack `≤ δ`: there exists an
information-theoretic no-go certificate at some access model at least as strong as `a`
(`a ≤ cert.access`) with indistinguishability slack `≤ δ`. -/
def IsUntestableAt {S : Type*} (a : AccessModel) (R : Set S) (δ : ℝ≥0∞) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (cert : UntestableCert S Ω R),
    a ≤ cert.access ∧ cert.tv_slack ≤ δ

/-- Downward monotonicity of `IsUntestableAt` along `AccessModel` (`a₁ ≤ a₂`): any region
untestable under stronger access `a₂` remains untestable under weaker access `a₁`. -/
theorem untestable_of_le {S : Type*} {a₁ a₂ : AccessModel} (hle : a₁ ≤ a₂)
    {R : Set S} {δ : ℝ≥0∞} (hno : IsUntestableAt a₂ R δ) :
    IsUntestableAt a₁ R δ := by
  obtain ⟨Ω, inst, cert, hacc, hslack⟩ := hno
  exact ⟨Ω, inst, cert, hle.trans hacc, hslack⟩

/-- Le Cam testing-error lower bound implied by any `UntestableCert` with probability observation
laws: for any measurable acceptance event `E`, the sum of type-I (`witnessIn` rejected) and
type-II (`witnessOut` accepted) errors is at least `1 - cert.tv_slack`. -/
theorem UntestableCert.testing_error_ge {S Ω : Type*} [MeasurableSpace Ω] {R : Set S}
    (cert : UntestableCert S Ω R)
    [IsProbabilityMeasure (cert.obsLaw cert.witnessIn)]
    [IsProbabilityMeasure (cert.obsLaw cert.witnessOut)]
    {E : Set Ω} (hE : MeasurableSet E) :
    1 - cert.tv_slack ≤
      cert.obsLaw cert.witnessIn Eᶜ + cert.obsLaw cert.witnessOut E := by
  have hlecam := OpenTheory.Probability.leCam_testing_tv
    (cert.obsLaw cert.witnessOut) (cert.obsLaw cert.witnessIn) hE
  have hcomm : Metrics.tvDist (cert.obsLaw cert.witnessOut) (cert.obsLaw cert.witnessIn) =
      Metrics.tvDist (cert.obsLaw cert.witnessIn) (cert.obsLaw cert.witnessOut) :=
    Metrics.tvDist_comm _ _
  have htsub : 1 - cert.tv_slack ≤
      1 - Metrics.tvDist (cert.obsLaw cert.witnessOut) (cert.obsLaw cert.witnessIn) := by
    rw [hcomm]
    exact tsub_le_tsub_left cert.indistinguishable 1
  calc 1 - cert.tv_slack
      ≤ 1 - Metrics.tvDist (cert.obsLaw cert.witnessOut) (cert.obsLaw cert.witnessIn) := htsub
    _ ≤ cert.obsLaw cert.witnessOut E + cert.obsLaw cert.witnessIn Eᶜ := hlecam
    _ = cert.obsLaw cert.witnessIn Eᶜ + cert.obsLaw cert.witnessOut E := add_comm _ _

/-! ## Transfer Channels, Residual Assumptions & Fibered `NearTransferContract` -/

/-- Explicit transfer-channel tag preventing conflation of fixed-`θ` transfer with trained-learner
or held-out post-training transfer (Honesty Invariant #8). -/
inductive TransferChannel where
  | fixedParam
  | trainedStability
  | trainedPureDP
  | datasetDistribution
  | surrogateCalibration
  | heldoutPosttrain
  deriving DecidableEq, Repr

/-- Explicit residual assumptions NOT checked by a Bridge tester that MUST be carried forward
visibly in every end-to-end guarantee. -/
structure ResidualAssumptions (S : Type*) where
  labels : List String
  holds : S → Prop

/-- Empty residual assumption bundle (only valid when every hypothesis is checked). -/
def ResidualAssumptions.trivial (S : Type*) : ResidualAssumptions S where
  labels := []
  holds := fun _ => True

/-- Combine two residual assumption bundles by concatenating labels and conjoining predicates. -/
def ResidualAssumptions.and {S : Type*} (r₁ r₂ : ResidualAssumptions S) :
    ResidualAssumptions S where
  labels := r₁.labels ++ r₂.labels
  holds := fun s => r₁.holds s ∧ r₂.holds s

/-- **Fibered Quantitative `NearTransferContract`**:
Unifies fixed-`θ` transfer, trained-learner stability / Pure-DP transfer, and dataset-distribution
transfer while keeping `channel`, `sameContext` fiber, and `residual` completely explicit. -/
structure NearTransferContract (S : Type*) where
  channel : TransferChannel
  exactRegion : Set S
  nearRegion : ℝ≥0∞ → Set S
  exact_subset_near_zero : exactRegion ⊆ nearRegion 0
  near_mono : ∀ ⦃ε₁ ε₂ : ℝ≥0∞⦄, ε₁ ≤ ε₂ → nearRegion ε₁ ⊆ nearRegion ε₂
  sameContext : S → S → Prop
  residual : ResidualAssumptions S
  observable : S → ℝ
  penalty : ℝ≥0∞ → ℝ
  penalty_zero : penalty 0 = 0
  transfer_sound :
    ∀ (ε : ℝ≥0∞), ε ≠ ⊤ → ∀ (s : S) (b : ℝ),
      s ∈ nearRegion ε →
      residual.holds s →
      (∀ s' ∈ exactRegion, sameContext s s' → observable s' ≤ b) →
      observable s ≤ b + penalty ε

/-- **End-to-end Tester + `NearTransferContract` composition theorem**:
Accepting a `BlackBoxTesterCert` under a `NearTransferContract` certifies
`observable s ≤ b + penalty (radius τ t)` outside an event of probability `≤ failProb m t`,
explicitly conditioned on `contract.residual.holds s`. -/
theorem tester_compose_nearTransfer {S Ω : Type*} [MeasurableSpace Ω]
    (contract : NearTransferContract S)
    (tester : BlackBoxTesterCert S Ω contract.exactRegion contract.nearRegion)
    (s : S) (m : ℕ) (τ t b : ℝ) (ht : 0 ≤ t)
    (hfin : tester.radius τ t ≠ ⊤)
    (hres : contract.residual.holds s)
    (hexact : ∀ s' ∈ contract.exactRegion, contract.sameContext s s' → contract.observable s' ≤ b) :
    tester.obsLaw s m
      {ω | tester.accepts m ω ∧ b + contract.penalty (tester.radius τ t) < contract.observable s} ≤
      tester.failProb m t := by
  by_cases hs : s ∈ contract.nearRegion (tester.radius τ t)
  · have hbound : contract.observable s ≤ b + contract.penalty (tester.radius τ t) :=
      contract.transfer_sound (tester.radius τ t) hfin s b hs hres hexact
    have hemp :
        {ω : Ω | tester.accepts m ω ∧
          b + contract.penalty (tester.radius τ t) < contract.observable s} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      exact hbound
    rw [hemp, measure_empty]
    exact zero_le
  · have hsub :
        {ω : Ω | tester.accepts m ω ∧
          b + contract.penalty (tester.radius τ t) < contract.observable s} ⊆
        {ω : Ω | tester.accepts m ω} :=
      fun _ h => h.1
    exact (measure_mono hsub).trans (tester.sound s m τ t ht hs)

/-! ## Coupled Product-Space Empirical Bridge Contract (`S2-GAP-10`) -/

/-- **Coupled Product-Space Empirical Bridge Contract (`S2-GAP-10`)**:
Unifies BOTH `(μ_loc.prod μ_train)` (Bridge localization + algorithmic-stability concentration)
AND `(sampleLaw refLaw n_held).prod (twoSampleLaw ref deploy m)` (held-out binomial + two-sample
IPM shift) on ONE coupled product probability space `μ₁.prod μ₂` with explicit `residual`. -/
structure CoupledEmpiricalBridgeContract (Ω₁ Ω₂ : Type*)
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] where
  μ₁ : Measure Ω₁
  μ₂ : Measure Ω₂
  prob₁ : IsProbabilityMeasure μ₁
  prob₂ : IsProbabilityMeasure μ₂
  accept₁ : Set Ω₁
  accept₂ : Set Ω₂
  bad₁ : Set Ω₁
  bad₂ : Set Ω₂
  jointBad : Set (Ω₁ × Ω₂)
  δ₁ : ℝ≥0∞
  δ₂ : ℝ≥0∞
  residual : Prop
  residual_labels : List String
  bound₁ : residual → μ₁ bad₁ ≤ δ₁
  bound₂ : residual → μ₂ bad₂ ≤ δ₂
  joint_subset : residual →
    (accept₁ ×ˢ accept₂) ∩ jointBad ⊆ (bad₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ bad₂)

/-- Product-space union-bound soundness theorem for `CoupledEmpiricalBridgeContract`:
under `c.residual`, the joint failure probability on `c.μ₁.prod c.μ₂` is at most `c.δ₁ + c.δ₂`. -/
theorem CoupledEmpiricalBridgeContract.joint_failure_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (c : CoupledEmpiricalBridgeContract Ω₁ Ω₂) (hres : c.residual) :
    (c.μ₁.prod c.μ₂) ((c.accept₁ ×ˢ c.accept₂) ∩ c.jointBad) ≤ c.δ₁ + c.δ₂ := by
  have := c.prob₁
  have := c.prob₂
  calc (c.μ₁.prod c.μ₂) ((c.accept₁ ×ˢ c.accept₂) ∩ c.jointBad)
      ≤ (c.μ₁.prod c.μ₂) ((c.bad₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ c.bad₂)) :=
        measure_mono (c.joint_subset hres)
    _ ≤ (c.μ₁.prod c.μ₂) (c.bad₁ ×ˢ Set.univ) + (c.μ₁.prod c.μ₂) (Set.univ ×ˢ c.bad₂) :=
        measure_union_le _ _
    _ = c.μ₁ c.bad₁ * c.μ₂ Set.univ + c.μ₁ Set.univ * c.μ₂ c.bad₂ := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = c.μ₁ c.bad₁ + c.μ₂ c.bad₂ := by
        rw [measure_univ, measure_univ, mul_one, one_mul]
    _ ≤ c.δ₁ + c.δ₂ := add_le_add (c.bound₁ hres) (c.bound₂ hres)

/-- Helper constructor combining a `BlackBoxTesterCert` (event 1) and an independent concentration
event (event 2) into a `CoupledEmpiricalBridgeContract`. -/
def CoupledEmpiricalBridgeContract.ofTesterAndTail {S Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {exactRegion : Set S} {nearRegion : ℝ≥0∞ → Set S}
    (tester : BlackBoxTesterCert S Ω₁ exactRegion nearRegion)
    (s : S) (m : ℕ) (τ t : ℝ) (ht : 0 ≤ t)
    (hprob₁ : IsProbabilityMeasure (tester.obsLaw s m))
    (μ₂ : Measure Ω₂) (hprob₂ : IsProbabilityMeasure μ₂)
    (accept₂ bad₂ : Set Ω₂) (jointBad : Set (Ω₁ × Ω₂))
    (δ₂ : ℝ≥0∞) (residual : Prop) (residual_labels : List String)
    (hbound₂ : residual → μ₂ bad₂ ≤ δ₂)
    (hjoint : residual →
      (({ω | tester.accepts m ω} ×ˢ accept₂) ∩ jointBad) ⊆
        (({ω | tester.accepts m ω ∧ s ∉ nearRegion (tester.radius τ t)} ×ˢ Set.univ) ∪
          (Set.univ ×ˢ bad₂))) :
    CoupledEmpiricalBridgeContract Ω₁ Ω₂ where
  μ₁ := tester.obsLaw s m
  μ₂ := μ₂
  prob₁ := hprob₁
  prob₂ := hprob₂
  accept₁ := {ω | tester.accepts m ω}
  accept₂ := accept₂
  bad₁ := {ω | tester.accepts m ω ∧ s ∉ nearRegion (tester.radius τ t)}
  bad₂ := bad₂
  jointBad := jointBad
  δ₁ := tester.failProb m t
  δ₂ := δ₂
  residual := residual
  residual_labels := residual_labels
  bound₁ := fun _ => by
    by_cases hs : s ∈ nearRegion (tester.radius τ t)
    · have hemp : {ω : Ω₁ | tester.accepts m ω ∧ s ∉ nearRegion (tester.radius τ t)} = ∅ := by
        ext ω; simp [hs]
      rw [hemp, measure_empty]
      exact zero_le
    · have hsub : {ω : Ω₁ | tester.accepts m ω ∧ s ∉ nearRegion (tester.radius τ t)} ⊆
          {ω : Ω₁ | tester.accepts m ω} := fun _ h => h.1
      exact (measure_mono hsub).trans (tester.sound s m τ t ht hs)
  bound₂ := hbound₂
  joint_subset := hjoint

end OpenTheory.Problems
