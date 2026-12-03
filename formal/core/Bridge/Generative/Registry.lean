import Bridge.Generative.Rules
import Bridge.Generative.GroupLawTester
import Bridge.Generative.FoldedModTester
import Bridge.Generative.TrainedTransferBridge
import Bridge.Generative.EmpiricalBridgeCert
import Bridge.Generative.BridgePropagation
import Theory.Generative.Witnesses
import Theory.Generative.Countermodels
import Theory.Function.AttentionAblation
import Assumptions.Architecture
import Bridge.Basic
import Bridge.Tester
import Bridge.Transfer
import Bridge.Linearity
import Bridge.LinearityZMod
import Bridge.Junta
import Bridge.Invariance
import Bridge.Instances
import Bridge.Lipschitz
import Bridge.Limits
import Bridge.Sampling
import Bridge.Demo.Chain
import Bridge.Demo.SparseParity
import Bridge.Demo.ModularAddition
import Bridge.Demo.RealWorld
import Bridge.Demo.Thresholds
import Bridge.Demo.GroupLaw

/-! # Systematic Quantitative Bridge Registry (`Bridge/Generative/Registry.lean`)

Indexes all 24 Bridge modules (100% of `formal/core/Bridge/**/*.lean`: the 17 core `Bridge/`
modules plus all 7 generative Bridge modules `Rules`, `Registry`, `GroupLawTester`,
`FoldedModTester`, `TrainedTransferBridge`, `EmpiricalBridgeCert`, and `BridgePropagation`), all 16
`atlas/bridge/` cards, proved white-box
checkers, black-box testers (queries & samples), sample-access no-go boundaries (`Bridge.Limits`),
and quantitative `NearTransfer` channels — explicitly separating fixed-parameter transfer from
coupled localization/training transfer, dataset-TV/IPM transfer, architecture intervention
transfer, and post-training held-out certification (`FOUNDATIONS.md §5.4`).

Exports:
- Proved white-box checkers (`bridge_arch_depth_width_whitebox_checkable`,
  `bridge_arch_numParams_whitebox_checkable`, `bridge_bounded01_finite_whitebox_checkable`),
- Proved sampling no-go wrapper (`bridge_iid_vs_mixture_untestable`),
- Proved coupled probability space union/conjunction bounds (`bridge_coupled_union_bound`,
  `bridge_coupled_conjunction_bound`) honoring `Near ε₁ T₁ ∩ Near ε₂ T₂` precision,
- Proved dataset-TV & IPM transfer theorems (`bridge_dataset_tv_transfer`,
  `bridge_dataset_ipm_event_transfer`, `bridge_setting_sampling_transfer`),
- Proved lattice inheritance (`bridge_near_lattice_inheritance`),
- Structured metadata catalogs (`BridgeRegistryEntry`, `BridgeTransferEntry`,
  `bridgeRegistryCatalog`, `bridgeTransferCatalog`) paired with kernel-typechecked Lean proof
  bindings (`BridgeKernelBinding`, `verifiedBridgeBindings`, `verifiedTransferBindings`) ready
  for direct consumption by `tools/generative/CertifyGraph.lean`.
-/

namespace OpenTheory.Bridge.Generative

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions OpenTheory.Bridge
open OpenTheory.Generative
open scoped ENNReal NNReal

/-! ## 1. White-Box Checkability Theorems (Exact `ε = 0, δ = 0`) -/

/-- **White-box checkability for `Models.Grammar.Arch` depth and width**: given an architecture
matching grammar term `t`, decidable syntactic checks on `t.depth` and `t.width` certify
`Architecture.DepthLE k t model ∧ Architecture.WidthLE w t model` with zero statistical error. -/
theorem bridge_arch_depth_width_whitebox_checkable
    {Θ : Type*} {ps : List TorchLean.Shape} {σ τ : TorchLean.Shape}
    (t : OpenTheory.Grammar.Arch ps [σ] [τ])
    (model : Θ → TorchLean.Tensor ℝ σ → TorchLean.Tensor ℝ τ)
    (harch : Architecture.ArchitectureIs t model)
    (k w : ℕ)
    (hchk : (decide (t.depth ≤ k) && decide (t.width ≤ w)) = true) :
    Architecture.DepthLE k t model ∧ Architecture.WidthLE w t model := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact ⟨⟨harch, hchk.1⟩, ⟨harch, hchk.2⟩⟩

/-- **White-box checkability for `Models.Grammar.Arch` parameter count**: given an architecture
matching grammar term `t`, decidable check on `OpenTheory.Grammar.Arch.numParams ps` certifies
exact parameter-budget compliance. -/
theorem bridge_arch_numParams_whitebox_checkable
    {Θ : Type*} {ps : List TorchLean.Shape} {σ τ : TorchLean.Shape}
    (t : OpenTheory.Grammar.Arch ps [σ] [τ])
    (model : Θ → TorchLean.Tensor ℝ σ → TorchLean.Tensor ℝ τ)
    (harch : Architecture.ArchitectureIs t model) (B : ℕ)
    (hchk : decide (OpenTheory.Grammar.Arch.numParams ps ≤ B) = true) :
    Architecture.ArchitectureIs t model ∧ OpenTheory.Grammar.Arch.numParams ps ≤ B := by
  have hle : OpenTheory.Grammar.Arch.numParams ps ≤ B := of_decide_eq_true hchk
  exact ⟨harch, hle⟩

/-- **White-box checkability for `Objective.Bounded01` on finite domains**: exhaustive finite
verification over `O × Y` certifies `Objective.Bounded01 loss` deterministically. -/
theorem bridge_bounded01_finite_whitebox_checkable
    {O Y : Type*} [Fintype O] [Fintype Y]
    (loss : O → Y → ℝ)
    [∀ o y, Decidable (0 ≤ loss o y ∧ loss o y ≤ 1)]
    (hchk : decide (∀ p : O × Y, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1) = true) :
    Objective.Bounded01 loss := by
  have hall : ∀ p : O × Y, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1 :=
    of_decide_eq_true hchk
  intro o y
  exact hall (o, y)

/-! ## 2. Sampling Impossibility Wrapper (`Bridge.Limits`) -/

/-- **Single-dataset sample-access impossibility for `Sampling.IID` vs `Sampling.MixtureOfIID`**
(`Bridge.Limits.mixtureOfIID_undetectable'`): any measurable `[0, 1]`-valued test whose rejection
rate is at most `α` on every IID law in `laws` has rejection rate at most `α` on every mixture of
those IID laws. -/
theorem bridge_iid_vs_mixture_untestable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {laws : Set (Measure (X × Y))} {M : Measure (Measure (X × Y))}
    [IsProbabilityMeasure M] {S : Measure (Fin n → X × Y)}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → X × Y) → ℝ≥0∞} (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ →
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw ρ n) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α :=
  Bridge.Limits.mixtureOfIID_undetectable' hM hS hφ hφ_one hLevel

/-! ## 3. Coupled Probability-Space Composition & Dataset-TV Transfer (`FOUNDATIONS.md §5.4`) -/

/-- **Coupled probability-space union bound**: combining an independent localization experiment
`(Ω_loc, μ_loc)` with failure event `Bad_loc` (`μ_loc Bad_loc ≤ δ_loc`) and a training/evaluation
experiment `(Ω_train, μ_train)` with failure event `Bad_train` (`μ_train Bad_train ≤ δ_train`) on
their product space `μ_loc.prod μ_train` bounds any end-to-end failure event covered by
`(Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)` by `δ_loc + δ_train`. -/
theorem bridge_coupled_union_bound
    {Ω_loc Ω_train : Type*} [MeasurableSpace Ω_loc] [MeasurableSpace Ω_train]
    {μ_loc : Measure Ω_loc} {μ_train : Measure Ω_train}
    [IsProbabilityMeasure μ_loc] [IsProbabilityMeasure μ_train]
    {Bad_loc : Set Ω_loc} {Bad_train : Set Ω_train}
    {Bad_e2e : Set (Ω_loc × Ω_train)}
    {δ_loc δ_train : ℝ≥0∞}
    (hloc : μ_loc Bad_loc ≤ δ_loc)
    (htrain : μ_train Bad_train ≤ δ_train)
    (hcov : Bad_e2e ⊆ (Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :
    (μ_loc.prod μ_train) Bad_e2e ≤ δ_loc + δ_train := by
  calc (μ_loc.prod μ_train) Bad_e2e
      ≤ (μ_loc.prod μ_train) ((Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :=
        measure_mono hcov
    _ ≤ (μ_loc.prod μ_train) (Bad_loc ×ˢ Set.univ) +
          (μ_loc.prod μ_train) (Set.univ ×ˢ Bad_train) :=
        measure_union_le _ _
    _ = μ_loc Bad_loc * μ_train Set.univ + μ_loc Set.univ * μ_train Bad_train := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = μ_loc Bad_loc + μ_train Bad_train := by
        rw [measure_univ, measure_univ, mul_one, one_mul]
    _ ≤ δ_loc + δ_train := add_le_add hloc htrain

/-- **Conjunction precision on a coupled product space** (`FOUNDATIONS.md §5.4`): combining two
independent Bridge testers certifying `s ∈ Near ε₁ T₁` (failure `≤ δ₁`) and `s ∈ Near ε₂ T₂`
(failure `≤ δ₂`) certifies membership in the *intersection of balls* `Near ε₁ T₁ ∩ Near ε₂ T₂`
with total failure probability `≤ δ₁ + δ₂` — never silently collapsing to `Near ε (T₁ ∩ T₂)`. -/
theorem bridge_coupled_conjunction_bound
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Acc₁ : Ω₁ → Prop} {Acc₂ : Ω₂ → Prop}
    {s : Setting X Y O Θ U n} {T₁ T₂ : Set (X → Y)} {ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞}
    (h₁ : μ₁ {ω₁ | Acc₁ ω₁ ∧ s ∉ (Near ε₁ T₁ : Region X Y O Θ U n)} ≤ δ₁)
    (h₂ : μ₂ {ω₂ | Acc₂ ω₂ ∧ s ∉ (Near ε₂ T₂ : Region X Y O Θ U n)} ≤ δ₂) :
    (μ₁.prod μ₂)
      {p | Acc₁ p.1 ∧ Acc₂ p.2 ∧
        s ∉ ((Near ε₁ T₁ : Region X Y O Θ U n) ∩ (Near ε₂ T₂ : Region X Y O Θ U n))} ≤
      δ₁ + δ₂ := by
  refine bridge_coupled_union_bound h₁ h₂ ?_
  rintro ⟨ω₁, ω₂⟩ ⟨hacc₁, hacc₂, hnot⟩
  by_cases hs₁ : s ∈ (Near ε₁ T₁ : Region X Y O Θ U n)
  · right
    refine ⟨trivial, hacc₂, ?_⟩
    intro hs₂
    exact hnot ⟨hs₁, hs₂⟩
  · left
    exact ⟨⟨hacc₁, hs₁⟩, trivial⟩

/-- **Dataset-TV transfer lemma**: if two finite dataset laws `S₁, S₂` satisfy
`|S₁(E) - S₂(E)| ≤ ε` on a bad event `E`, then any `δ`-probability guarantee `S₁ E ≤ δ` transfers
directly to `S₂ E ≤ δ + ε` (closing the trained-learner dataset-distance channel of
`FOUNDATIONS.md §5.4`). -/
theorem bridge_dataset_tv_transfer
    {D : Type*} [MeasurableSpace D]
    {S₁ S₂ : Measure D} [IsFiniteMeasure S₁] [IsFiniteMeasure S₂]
    {E : Set D} {δ ε : ℝ≥0∞}
    (hS₁ : S₁ E ≤ δ)
    (htv : ENNReal.ofReal |(S₁ E).toReal - (S₂ E).toReal| ≤ ε) :
    S₂ E ≤ δ + ε := by
  have hfin₁ : S₁ E ≠ ⊤ := measure_ne_top S₁ E
  have hfin₂ : S₂ E ≠ ⊤ := measure_ne_top S₂ E
  have hreal : (S₂ E).toReal ≤ (S₁ E).toReal + |(S₁ E).toReal - (S₂ E).toReal| := by
    have hsub : (S₂ E).toReal - (S₁ E).toReal ≤ |(S₁ E).toReal - (S₂ E).toReal| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  calc S₂ E
      = ENNReal.ofReal (S₂ E).toReal := (ENNReal.ofReal_toReal hfin₂).symm
    _ ≤ ENNReal.ofReal ((S₁ E).toReal + |(S₁ E).toReal - (S₂ E).toReal|) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (S₁ E).toReal + ENNReal.ofReal |(S₁ E).toReal - (S₂ E).toReal| :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)
    _ = S₁ E + ENNReal.ofReal |(S₁ E).toReal - (S₂ E).toReal| := by
        rw [ENNReal.ofReal_toReal hfin₁]
    _ ≤ δ + ε := add_le_add hS₁ htv

/-- **Dataset-IPM event transfer**: whenever a measurable bad event `E` has its indicator in a
`TestClass` `𝒯`, any `δ`-probability guarantee under `S₁` transfers to `δ + ipmDist 𝒯 S₁ S₂`
under `S₂`. -/
theorem bridge_dataset_ipm_event_transfer
    {D : Type*} [MeasurableSpace D]
    {𝒯 : TestClass D} {S₁ S₂ : Measure D} [IsFiniteMeasure S₁] [IsFiniteMeasure S₂]
    {E : Set D} (hE : MeasurableSet E)
    (hmem : E.indicator (1 : D → ℝ) ∈ 𝒯.tests)
    {δ : ℝ≥0∞} (hS₁ : S₁ E ≤ δ) :
    S₂ E ≤ δ + ipmDist 𝒯 S₁ S₂ := by
  refine bridge_dataset_tv_transfer hS₁ ?_
  have h1 : ∫ d, E.indicator (1 : D → ℝ) d ∂S₁ = (S₁ E).toReal := integral_indicator_one hE
  have h2 : ∫ d, E.indicator (1 : D → ℝ) d ∂S₂ = (S₂ E).toReal := integral_indicator_one hE
  rw [← h1, ← h2]
  exact abs_integral_sub_le_ipmDist hmem S₁ S₂

/-- **`Setting`-level dataset-sampling transfer**: transfers any high-probability dataset guarantee
from `s₁.sampling` to `s₂.sampling` at additive cost `|(s₁.sampling E).toReal - (s₂.sampling E).toReal|`. -/
theorem bridge_setting_sampling_transfer
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    {s₁ s₂ : Setting X Y O Θ U n}
    [IsFiniteMeasure s₁.sampling] [IsFiniteMeasure s₂.sampling]
    {E : Set (Fin n → X × Y)} {δ ε : ℝ≥0∞}
    (hS₁ : s₁.sampling E ≤ δ)
    (htv : ENNReal.ofReal |(s₁.sampling E).toReal - (s₂.sampling E).toReal| ≤ ε) :
    s₂.sampling E ≤ δ + ε :=
  bridge_dataset_tv_transfer hS₁ htv

/-- **Lattice inheritance for `Near` regions** (`FOUNDATIONS.md §5.4`): locating a task in a
tighter ball `Near ε₁ T₁` around a stronger task region `T₁ ⊆ T₂` (`ε₁ ≤ ε₂`) automatically
inherits every guarantee `Holds (Near ε₂ T₂) G` on the coarser neighbourhood. -/
theorem bridge_near_lattice_inheritance
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    {T₁ T₂ : Set (X → Y)} {ε₁ ε₂ : ℝ≥0∞}
    (hT : T₁ ⊆ T₂) (hε : ε₁ ≤ ε₂)
    {G : Setting X Y O Θ U n → Prop}
    (hG : Holds (Near ε₂ T₂ : Region X Y O Θ U n) G) :
    Holds (Near ε₁ T₁ : Region X Y O Θ U n) G :=
  hG.mono ((Near.mono_set hT).trans (Near.mono hε))

/-! ## 4. Structured Registry & Transfer Metadata Types -/

/-- Metadata entry in the systematic Bridge registry, indexing a kernel-verified Bridge module,
card, access model, classification status, distance metric, and exact Lean declaration names. -/
structure BridgeRegistryEntry where
  entryId : String
  bridgeModule : String
  cardId : Option String
  axis : String
  targetPrimitives : List String
  againstPrimitives : List String
  accessModel : BridgeAccessModel
  status : BridgeRegionStatus
  distanceMetric : String
  localToGlobalConst : Option String
  leanDecls : List String
  notes : String
  deriving DecidableEq, Repr

/-- Metadata entry for a proved quantitative `NearTransfer` / end-to-end transfer channel,
explicitly separating fixed-parameter from trained-learner, dataset-distance, and post-training
held-out scopes (`FOUNDATIONS.md §5.4`). -/
structure BridgeTransferEntry where
  transferId : String
  bridgeModule : String
  cardId : Option String
  axis : String
  scope : BridgeTransferScope
  distanceMetric : String
  degradationRate : String
  residualAssumptions : List String
  leanDecls : List String
  deriving DecidableEq, Repr

/-- A kernel-typechecked witness binding a catalog entry identifier to a real Lean theorem
statement and proof term. Every entry in `verifiedBridgeBindings` and `verifiedTransferBindings`
is checked directly by Lean's kernel on build. -/
structure BridgeKernelBinding where
  entryId : String
  stmt : Prop
  proof : stmt

/-- Construct a kernel-verified binding directly from any proved Lean proposition. -/
def BridgeKernelBinding.ofProof (entryId : String) {P : Prop} (proof : P) : BridgeKernelBinding :=
  ⟨entryId, P, proof⟩

/-! ## 5. Complete Systematic Bridge Registry Catalog (All 17 `Bridge/` Modules + All 16 Cards) -/

/-- Canonical list of all white-box checkable, black-box testable, distance, and provably
untestable entries across the Bridge layer, consumable directly by `CertifyGraph.lean`. -/
def bridgeRegistryCatalog : List BridgeRegistryEntry :=
  [ -- White-box checkable entries (`ε = 0, δ = 0`)
    { entryId := "wb-subadditive-cost"
      bridgeModule := "Bridge.Generative.Rules"
      cardId := none
      axis := "computation"
      targetPrimitives := ["subadditive-cost"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "exact"
      localToGlobalConst := none
      leanDecls := ["OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable"]
      notes := "Decidable white-box cost budget certification under SubadditiveCost" },
    { entryId := "wb-grammar-arch-depth-width"
      bridgeModule := "Bridge.Generative.Registry"
      cardId := none
      axis := "architecture"
      targetPrimitives := ["depth-le", "width-le", "num-params-le"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "exact"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.bridge_arch_depth_width_whitebox_checkable",
          "OpenTheory.Bridge.Generative.bridge_arch_numParams_whitebox_checkable" ]
      notes := "Syntactic white-box checkability of Models.Grammar.Arch depth, width, and parameter count" },
    { entryId := "wb-bounded01-finite"
      bridgeModule := "Bridge.Generative.Registry"
      cardId := none
      axis := "objective"
      targetPrimitives := ["bounded-01"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "exact"
      localToGlobalConst := none
      leanDecls := ["OpenTheory.Bridge.Generative.bridge_bounded01_finite_whitebox_checkable"]
      notes := "Exhaustive finite-domain white-box check certifying Objective.Bounded01" },

    -- Distance & core local-check infrastructure
    { entryId := "bridge-task-distance"
      bridgeModule := "Bridge.Basic"
      cardId := some "bridge-task-distance"
      axis := "task"
      targetPrimitives := ["deterministic"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Assumptions.taskDist",
          "OpenTheory.Assumptions.distToSet",
          "OpenTheory.Assumptions.Near",
          "OpenTheory.Bridge.LocalToGlobal",
          "OpenTheory.Bridge.localToGlobal_of_counting" ]
      notes := "Core disagreement metric, Near neighbourhoods, and counting LocalToGlobal bridge" },
    { entryId := "bridge-population-distance"
      bridgeModule := "Bridge.Sampling"
      cardId := some "bridge-population-distance"
      axis := "population"
      targetPrimitives := ["probability"]
      againstPrimitives := []
      accessModel := .samples
      status := .blackBoxTestable
      distanceMetric := "ipmDist"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Assumptions.TestClass",
          "OpenTheory.Assumptions.ipmDist",
          "OpenTheory.Assumptions.NearPopulation",
          "OpenTheory.Assumptions.ipmDist_triangle" ]
      notes := "Integral probability metric for uniformly bounded measurable test classes" },
    { entryId := "bridge-tester"
      bridgeModule := "Bridge.Tester"
      cardId := some "bridge-tester"
      axis := "task"
      targetPrimitives := ["local-to-global"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "c"
      leanDecls :=
        [ "OpenTheory.Bridge.accept_le",
          "OpenTheory.Bridge.reject_le",
          "OpenTheory.Bridge.locate",
          "OpenTheory.Bridge.locate_near" ]
      notes := "Generic Hoeffding local-check tester lifting LocalToGlobal to Near(c(τ+t))" },

    -- Black-box testable task & sampling regions
    { entryId := "bridge-linearity-f2"
      bridgeModule := "Bridge.Linearity"
      cardId := some "bridge-linearity"
      axis := "task"
      targetPrimitives := ["add-hom"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "1"
      leanDecls :=
        [ "OpenTheory.Bridge.Linearity.blr",
          "OpenTheory.Bridge.linearity_localToGlobal",
          "OpenTheory.Bridge.locate_linearity" ]
      notes := "BLR linearity test on finite F₂-vector spaces under uniform pair queries" },
    { entryId := "bridge-additivity-finite-group"
      bridgeModule := "Bridge.LinearityZMod"
      cardId := some "bridge-additivity-finite-group"
      axis := "task"
      targetPrimitives := ["add-hom"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "(3 - sqrt 5)/2 (rej < 1/6)"
      leanDecls :=
        [ "OpenTheory.Bridge.LinearityZMod.blr",
          "OpenTheory.Bridge.localToGlobal_zmod_of_lt",
          "OpenTheory.Bridge.locate_zmod" ]
      notes := "Thresholded BLR majority-vote additivity tester on finite abelian groups / ZMod p" },
    { entryId := "bridge-junta"
      bridgeModule := "Bridge.Junta"
      cardId := some "bridge-junta"
      axis := "task"
      targetPrimitives := ["junta"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "|Jᶜ| / 2"
      leanDecls :=
        [ "OpenTheory.Bridge.Junta.exists_junta_dist_le",
          "OpenTheory.Bridge.junta_localToGlobal",
          "OpenTheory.Bridge.locate_junta" ]
      notes := "Hybrid flip-query junta tester on the Boolean hypercube" },
    { entryId := "bridge-invariance"
      bridgeModule := "Bridge.Invariance"
      cardId := some "bridge-invariance"
      axis := "task"
      targetPrimitives := ["invariant", "invariant-law"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "1"
      leanDecls :=
        [ "OpenTheory.Bridge.Invariance.distToSet_le_rej",
          "OpenTheory.Bridge.Invariance.invariance_localToGlobal",
          "OpenTheory.Bridge.Invariance.locate_invariance" ]
      notes := "Orbit-plurality invariance tester for finite groups under G-invariant populations" },
    { entryId := "bridge-symmetry"
      bridgeModule := "Bridge.Instances"
      cardId := some "bridge-symmetry"
      axis := "task"
      targetPrimitives := ["invariant", "invariant-law"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "1"
      leanDecls :=
        [ "OpenTheory.Bridge.symmetry_distToSet_le_rej",
          "OpenTheory.Bridge.symmetry_localToGlobal",
          "OpenTheory.Bridge.locate_symmetry",
          "OpenTheory.Bridge.locate_symmetry_pi",
          "OpenTheory.Bridge.locate_symmetry_uniformOn" ]
      notes := "Coordinate permutation symmetry tester via DomMulAct (Equiv.Perm ι)" },
    { entryId := "bridge-lipschitz-finite"
      bridgeModule := "Bridge.Lipschitz"
      cardId := some "bridge-lipschitz"
      axis := "task"
      targetPrimitives := ["lipschitz"]
      againstPrimitives := []
      accessModel := .samples
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "|X|"
      leanDecls :=
        [ "OpenTheory.Bridge.Lipschitz.exists_lipschitz_card_le",
          "OpenTheory.Bridge.Lipschitz.lipschitz_localToGlobal",
          "OpenTheory.Bridge.Lipschitz.locate_lipschitz",
          "OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable" ]
      notes := "McShane-extension Lipschitz tester on finite pseudometric spaces with uniform pairs" },
    { entryId := "bridge-two-sample-ipm"
      bridgeModule := "Bridge.Sampling"
      cardId := some "bridge-two-sample"
      axis := "sampling"
      targetPrimitives := ["iid", "shifted"]
      againstPrimitives := []
      accessModel := .samples
      status := .blackBoxTestable
      distanceMetric := "ipmDist"
      localToGlobalConst := some "1"
      leanDecls :=
        [ "OpenTheory.Bridge.Sampling.soundness",
          "OpenTheory.Bridge.Sampling.completeness",
          "OpenTheory.Bridge.Sampling.risk_gap_le",
          "OpenTheory.Bridge.Sampling.risk_transfer" ]
      notes := "Two-sample finite-battery IPM distribution-shift tester and uniform risk-gap transfer" },
    { entryId := "bridge-group-law"
      bridgeModule := "Bridge.Demo.GroupLaw"
      cardId := some "bridge-group-law"
      axis := "task"
      targetPrimitives := ["group-law"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "(3 - sqrt 5)/2 (rej < 1/6)"
      leanDecls :=
        [ "OpenTheory.Bridge.Demo.generator_accept_le",
          "OpenTheory.Bridge.Demo.locate_groupLaw",
          "OpenTheory.Bridge.Demo.modularAddition_chain_exact" ]
      notes := "Three-test sampled identification of modular addition (additivity + two generator votes)" },
    { entryId := "bridge-thresholds-adaptive"
      bridgeModule := "Bridge.Demo.Thresholds"
      cardId := none
      axis := "task"
      targetPrimitives := ["add-hom"]
      againstPrimitives := []
      accessModel := .adaptive
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "c (grid size K)"
      leanDecls :=
        [ "OpenTheory.Bridge.Demo.locate_thresholds",
          "OpenTheory.Bridge.Demo.chain_adaptive",
          "OpenTheory.Bridge.Demo.sparseParity_chain_adaptive" ]
      notes := "Data-chosen finite-grid threshold selection with union bound over K thresholds" },

    -- Provably untestable regions (`Bridge.Limits`)
    { entryId := "bridge-limit-mixture"
      bridgeModule := "Bridge.Limits"
      cardId := some "bridge-limit-mixture"
      axis := "sampling"
      targetPrimitives := ["iid"]
      againstPrimitives := ["mixture-of-iid"]
      accessModel := .samples
      status := .provablyUntestable
      distanceMetric := "TV"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Limits.mixtureOfIID_undetectable",
          "OpenTheory.Bridge.Limits.mixtureOfIID_undetectable'",
          "OpenTheory.Bridge.Generative.bridge_iid_vs_mixture_untestable" ]
      notes := "Single-dataset sample-access no-go: IID cannot be separated from MixtureOfIID" },
    { entryId := "bridge-limit-ae-continuous"
      bridgeModule := "Bridge.Limits"
      cardId := some "bridge-limit-ae-version"
      axis := "task"
      targetPrimitives := ["continuous"]
      againstPrimitives := []
      accessModel := .samples
      status := .provablyUntestable
      distanceMetric := "TV"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Limits.untestable_of_ae_eq",
          "OpenTheory.Bridge.Limits.exists_ae_eq_not_continuous",
          "OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable" ]
      notes := "Atomless IID sample-access no-go: continuous targets have discontinuous a.e.-equal versions" },
    { entryId := "bridge-limit-ae-lipschitz"
      bridgeModule := "Bridge.Limits"
      cardId := some "bridge-limit-ae-version"
      axis := "task"
      targetPrimitives := ["lipschitz"]
      againstPrimitives := []
      accessModel := .samples
      status := .provablyUntestable
      distanceMetric := "TV"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Limits.untestable_of_ae_eq",
          "OpenTheory.Bridge.Limits.exists_ae_eq_not_lipschitz",
          "OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable",
          "OpenTheory.Bridge.Limits.labelled_eq_of_ae_eq_of_marginals" ]
      notes := "Atomless IID & marginal-AC design no-go: Lipschitz targets have non-Lipschitz a.e.-equal versions" },

    -- Generative Task 1 (`GroupLawTester`) & Task 2 (`FoldedModTester`) compositional testers & boundaries
    { entryId := "bridge-relabel-group-law"
      bridgeModule := "Bridge.Generative.GroupLawTester"
      cardId := none
      axis := "task"
      targetPrimitives := ["relabel-group-law"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "p ^ 3"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.GroupLawTester.relabelGroupCheck_localToGlobal_prime",
          "OpenTheory.Bridge.Generative.GroupLawTester.locate_relabelGroup_prime",
          "OpenTheory.Bridge.Generative.GroupLawTester.locate_relabelGroup_near_prime",
          "OpenTheory.Bridge.Generative.GroupLawTester.groupLawTester_relabel_invariant_summary" ]
      notes := "π-invariant abelian group-law tester (commutativity, associativity, left cancellation) for Task 1" },
    { entryId := "bridge-relabel-comm-sharp"
      bridgeModule := "Bridge.Generative.GroupLawTester"
      cardId := none
      axis := "task"
      targetPrimitives := ["commutative"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "1/2 (O(1), independent of p)"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.GroupLawTester.commCheck_localToGlobal_half",
          "OpenTheory.Bridge.Generative.GroupLawTester.commCheck_localToGlobal_const",
          "OpenTheory.Bridge.Generative.GroupLawTester.locate_comm_sharp",
          "OpenTheory.Bridge.Generative.GroupLawTester.locate_comm_sharp_query_complexity" ]
      notes := "Dimension-free O(1/ε² log(1/δ)) commutativity tester with sharp constant 1/2 independent of p" },
    { entryId := "bridge-folded-mod-tester"
      bridgeModule := "Bridge.Generative.FoldedModTester"
      cardId := none
      axis := "task"
      targetPrimitives := ["folded-mod-add"]
      againstPrimitives := ["relabel-group-law"]
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "p ^ 3 (counting constant; full-table verifier: p² queries & O(p!) permutation search per check, NOT O(1)-query local)"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.groupLawTester_rejects_foldedModAdd",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedStructuralCheck_relabel_invariant",
          "OpenTheory.Bridge.Generative.FoldedModTester.mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedModTester_localToGlobal",
          "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_prime",
          "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_near_prime" ]
      notes := "Full-table (π_in, π_out)-invariant structural verifier for Task 2 folded modular addition (primes q < p): evaluates p² queries & O(p!) permutation search per check with counting LocalToGlobal constant p³, NOT an O(1)-query local property tester (contrast bridge-folded-comm-sharp & bridge-relabel-comm-sharp: genuine 2-query local testers with dimension-free constant 1/2 and O(1/ε² log(1/δ)) query complexity)" },
    { entryId := "bridge-folded-comm-sharp"
      bridgeModule := "Bridge.Generative.FoldedModTester"
      cardId := none
      axis := "task"
      targetPrimitives := ["commutative"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "1/2 (O(1), independent of p, q; 2 queries/check, O(1/ε² log(1/δ)) query complexity)"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedCommCheck_relabel_invariant",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedCommCheck_localToGlobal_half",
          "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_comm" ]
      notes := "Genuine 2-query (π_in, π_out)-invariant local commutativity tester for ZMod p × ZMod p → ZMod q with dimension-free constant 1/2 and O(1/ε² log(1/δ)) query complexity (matching GroupLawTester.locate_comm_sharp; contrast full-table verifier bridge-folded-mod-tester)" },
    { entryId := "wb-folded-composed-arch"
      bridgeModule := "Bridge.Generative.FoldedModTester"
      cardId := none
      axis := "architecture"
      targetPrimitives := ["depth-le", "width-le", "num-params-le", "sgd-step", "bounded-01"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "exact"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_composed_arch_whitebox_checkable" ]
      notes := "Exact white-box checkability for sequentially composed Grammar.Arch budgets, TorchLean SGD step, and Task-2 loss" },
    { entryId := "bridge-limit-folded-mixture"
      bridgeModule := "Bridge.Generative.FoldedModTester"
      cardId := none
      axis := "sampling"
      targetPrimitives := ["iid", "folded-mod-add"]
      againstPrimitives := ["mixture-of-iid"]
      accessModel := .samples
      status := .provablyUntestable
      distanceMetric := "TV"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_iid_vs_mixture_untestable",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_whitebox_and_untestable_boundaries" ]
      notes := "Sample-access no-go on foldedModAddSetting: IID cannot be separated from MixtureOfIID" },

    -- White-box surrogate calibration & certified adversarial perturbation robustness (`TrainedTransferBridge`)
    { entryId := "wb-softmax-ce-calibration"
      bridgeModule := "Bridge.Generative.TrainedTransferBridge"
      cardId := none
      axis := "objective"
      targetPrimitives := ["softmax-ce-calibration", "eval-mixin"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "softmaxCE / log 2"
      localToGlobalConst := some "1 / log 2 (tight on ZMod 2)"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_softmaxCE_margin_whitebox_cert",
          "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_softmaxCE_to_zeroOne_calibration_transfer" ]
      notes := "White-box pointwise margin certificate (softmaxCE < log 2 -> 0-1 loss = 0) and exact 1 / log 2 surrogate calibration" },
    { entryId := "wb-adversarial-robustness-task1"
      bridgeModule := "Bridge.Generative.TrainedTransferBridge"
      cardId := none
      axis := "architecture"
      targetPrimitives := ["relabel-group-law", "adversarial-robustness"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "l2 / linf perturbation"
      localToGlobalConst := some "l2 bracket [1 / (50 * sqrt p), sqrt 2]; linf bracket [1 / (50 * p), 1]"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_adversarial_robustness_cert_task1" ]
      notes := "White-box certified l2 and linf perturbation robustness bracket [1/(50 sqrt p), sqrt 2] for Task 1 Fourier QuadMLP" },
    { entryId := "wb-adversarial-robustness-task2"
      bridgeModule := "Bridge.Generative.TrainedTransferBridge"
      cardId := none
      axis := "architecture"
      targetPrimitives := ["folded-mod-add", "adversarial-robustness"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "l2 / linf perturbation"
      localToGlobalConst := some "l2 bracket [1 / (50 * (p / q + 1) * sqrt p), sqrt 2]; linf bracket [1 / (50 * (p / q + 1) * p), 1]"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_adversarial_robustness_cert_task2" ]
      notes := "White-box certified l2 and linf perturbation robustness bracket [1/(50 (p/q + 1) sqrt p), sqrt 2] for Task 2 foldModHead ∘ fourierQuadMLP" },

    -- Systematic Lattice Propagation rules (`BridgePropagation`) & Empirical Bridge Certificates (`EmpiricalBridgeCert`)
    { entryId := "wb-propagation-mlp-dynamics-cost"
      bridgeModule := "Bridge.Generative.BridgePropagation"
      cardId := none
      axis := "architecture"
      targetPrimitives := ["two-layer-mlp", "contractive-step", "trajectory-ball", "preconditioned-curvature", "cost-vector", "finite-class"]
      againstPrimitives := []
      accessModel := .whiteBox
      status := .whiteBoxCheckable
      distanceMetric := "exact-whitebox"
      localToGlobalConst := some "0"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_conjunction",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_weaken",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_nat_costVector_budget",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_costVector_add",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_twoLayerNet_hyperparams",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_trajectoryBall",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_preconditioned_curvature",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_finite_class_card" ]
      notes := "White-box decidable lattice propagation for TwoLayerNet hyperparameters, contractive rates, trajectory balls, anisotropic curvature, CostVector budgets, and finite hypothesis classes" },
    { entryId := "bridge-propagation-shift-invariance"
      bridgeModule := "Bridge.Generative.BridgePropagation"
      cardId := none
      axis := "task"
      targetPrimitives := ["group-shift-invariance", "cnn-equivariance", "superset-inheritance"]
      againstPrimitives := []
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist"
      localToGlobalConst := some "1"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_testable_superset_inherit",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_testable_group_shift_invariance" ]
      notes := "Black-box superset inheritance and group/CNN shift-invariance query testability with LocalToGlobal constant 1 and Hoeffding tail exp(-2 m t^2)" },
    { entryId := "bridge-propagation-untestable-subfamilies"
      bridgeModule := "Bridge.Generative.BridgePropagation"
      cardId := none
      axis := "sampling"
      targetPrimitives := ["iid-subfamily", "ae-noninvariant-target", "fixed-design-extrapolation"]
      againstPrimitives := ["mixture-of-iid", "ae-equal-countertarget", "off-design-target"]
      accessModel := .samples
      status := .provablyUntestable
      distanceMetric := "TV / sampleLaw"
      localToGlobalConst := none
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_iid_subfamily",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_ae_noninvariant_property",
          "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_fixed_design_outside_support" ]
      notes := "Downward lattice propagation of sample-access untestability across IID subfamilies, P-a.e.-non-invariant target predicates, and fixed-design off-support extrapolation" },
    { entryId := "bridge-empirical-cert-tightness"
      bridgeModule := "Bridge.Generative.EmpiricalBridgeCert"
      cardId := none
      axis := "sampling"
      targetPrimitives := ["empirical-bridge-cert", "perturbed-mod-add-17", "digits-8x8-bridge"]
      againstPrimitives := ["naive-dataset-tv", "mixture-of-iid"]
      accessModel := .queries
      status := .blackBoxTestable
      distanceMetric := "taskDist / IPM / McDiarmid"
      localToGlobalConst := some "n-independent (B + C / wd) vs O(n) naive dataset-TV"
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation",
          "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee",
          "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.digits8x8_bridge_cert_nonvacuous" ]
      notes := "Coupled product-space empirical bridge certificates (perturbed mod-17 and real digits-8x8) with finite-space McDiarmid concentration and strict separation from naive dataset-TV" } ]

/-- Canonical list of all proved quantitative `NearTransfer` and end-to-end transfer channels,
explicitly separating fixed-parameter from trained-learner, dataset-distance, architecture-edit,
and post-training held-out scopes (`FOUNDATIONS.md §5.4`). -/
def bridgeTransferCatalog : List BridgeTransferEntry :=
  [ { transferId := "transfer-fixedparam-risk"
      bridgeModule := "Bridge.Transfer"
      cardId := some "bridge-risk-transfer"
      axis := "task"
      scope := .fixedParam
      distanceMetric := "taskDist"
      degradationRate := "B * ε (2 * B * ε for comparisons)"
      residualAssumptions :=
        [ "Fixed parameter θ (NOT trained on task-dependent sample)",
          "Loss in [0, B]",
          "Finite population and measurable pointLoss",
          "Finite ε ≠ ⊤" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Holds.near",
          "OpenTheory.Bridge.Holds.near_compare",
          "OpenTheory.Bridge.Generative.rule_near_transfer_fixedParam",
          "OpenTheory.Bridge.Generative.bridge_near_lipschitz_transfer" ] },
    { transferId := "transfer-erm-near-chain"
      bridgeModule := "Bridge.Demo.Chain"
      cardId := none
      axis := "task"
      scope := .trainedStability
      distanceMetric := "taskDist"
      degradationRate := "c * (τ + t) + 2 * sqrt (log (2 |Θ| / δ) / (2 n))"
      residualAssumptions :=
        [ "Sampling.IID on independent training sample",
          "Objective.ZeroOne",
          "Finite Θ realizing finite target set R",
          "Fixed threshold τ before queries" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Chain.erm_risk_le_of_near",
          "OpenTheory.Bridge.Chain.erm_risk_le_of_near_delta",
          "OpenTheory.Bridge.Chain.chain" ] },
    { transferId := "transfer-sparse-parity-chain"
      bridgeModule := "Bridge.Demo.SparseParity"
      cardId := none
      axis := "task"
      scope := .trainedStability
      distanceMetric := "taskDist"
      degradationRate := "(τ + t) + 2 * sqrt ((d log 2 + log (2 / δ)) / (2 n))"
      residualAssumptions :=
        [ "Population.Uniform on (Fin d → ZMod 2)",
          "Task.Deterministic",
          "Sampling.IID" ]
      leanDecls := ["OpenTheory.Bridge.Demo.sparseParity_chain"] },
    { transferId := "transfer-modular-addition-chain"
      bridgeModule := "Bridge.Demo.ModularAddition"
      cardId := none
      axis := "task"
      scope := .trainedStability
      distanceMetric := "taskDist"
      degradationRate := "((3 - sqrt 5) / 2) * (τ + t) + 2 * sqrt ((2 log p + log (2 / δ)) / (2 n))"
      residualAssumptions :=
        [ "Population.Uniform on (ZMod p × ZMod p)",
          "Task.Deterministic",
          "Sampling.IID (not WithoutReplacement)",
          "τ + t ≤ 1/6" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Demo.modularAddition_chain",
          "OpenTheory.Bridge.Demo.modularAddition_chain_exact" ] },
    { transferId := "transfer-coupled-union-and-conjunction"
      bridgeModule := "Bridge.Generative.Registry"
      cardId := none
      axis := "sampling"
      scope := .trainedStability
      distanceMetric := "product-measure"
      degradationRate := "δ_loc + δ_train (conjunction lands in Near ε₁ T₁ ∩ Near ε₂ T₂)"
      residualAssumptions :=
        [ "Independent localization and training samples on explicit product probability space",
          "Intersection of balls is NOT upgraded to ball of intersection without metric regularity" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.bridge_coupled_union_bound",
          "OpenTheory.Bridge.Generative.bridge_coupled_conjunction_bound",
          "OpenTheory.Bridge.Generative.bridge_near_lattice_inheritance" ] },
    { transferId := "transfer-dataset-tv-ipm"
      bridgeModule := "Bridge.Generative.Registry"
      cardId := some "bridge-sampling-distance"
      axis := "sampling"
      scope := .datasetDist
      distanceMetric := "TV / ipmDist"
      degradationRate := "δ + ε (or δ + ipmDist 𝒯 S₁ S₂)"
      residualAssumptions :=
        [ "Finite dataset measures S₁, S₂",
          "For IPM form: measurable bad-event indicator belongs to TestClass 𝒯" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer",
          "OpenTheory.Bridge.Generative.bridge_dataset_ipm_event_transfer",
          "OpenTheory.Bridge.Generative.bridge_setting_sampling_transfer",
          "OpenTheory.Bridge.Sampling.risk_transfer" ] },
    { transferId := "transfer-attention-ablation"
      bridgeModule := "Theory.Function.AttentionAblation"
      cardId := some "bridge-attention-ablation"
      axis := "architecture"
      scope := .fixedParam
      distanceMetric := "opNorm * valueBound"
      degradationRate := "2 * R(full) + 2 * (∑_{h ∉ keep} ‖W_O,h‖ B_V,h)^2"
      residualAssumptions :=
        [ "Hard-masked multi-head attention with unmasked key per ablated head",
          "Almost-sure value norm bounds B_V,h",
          "Squared loss" ]
      leanDecls :=
        [ "OpenTheory.AttentionAblation.ablation_population_mse_le",
          "OpenTheory.AttentionAblation.single_head_ablation_population_mse_le",
          "OpenTheory.AttentionAblation.multilayer_residual_perturbation" ] },
    { transferId := "transfer-heldout-posttrain"
      bridgeModule := "Bridge.Demo.RealWorld"
      cardId := none
      axis := "sampling"
      scope := .heldoutPosttrain
      distanceMetric := "exact-binomial"
      degradationRate := "Clopper-Pearson / exact binomial tail δ"
      residualAssumptions :=
        [ "Post-training fixed parameter θ independent of held-out set",
          "Sampling.IID superpopulation assumption (untestable against MixtureOfIID)",
          "Specs-layer counterpart: OpenTheory.heldOut_sound_setting" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Demo.heldout_certificate",
          "OpenTheory.Bridge.Demo.heldout_clopperPearson" ] },
    { transferId := "transfer-relabel-group-near"
      bridgeModule := "Bridge.Generative.GroupLawTester"
      cardId := none
      axis := "task"
      scope := .fixedParam
      distanceMetric := "taskDist"
      degradationRate := "B * ε (with ε = p^3 * (τ + t) from GroupLawTester)"
      residualAssumptions :=
        [ "Fixed parameter θ (NOT trained on task-dependent sample)",
          "Loss in [0, B]",
          "Finite uniform population on ZMod p × ZMod p",
          "Finite ε ≠ ⊤" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.GroupLawTester.relabelGroup_near_risk_transfer" ] },
    { transferId := "transfer-folded-mod-near"
      bridgeModule := "Bridge.Generative.FoldedModTester"
      cardId := none
      axis := "task"
      scope := .fixedParam
      distanceMetric := "taskDist"
      degradationRate := "B * ε (when localized via locate_foldedMod_prime: ε = p^3 * (τ + t) from full-table structural verifier with p² queries & O(p!) permutation search per check, NOT an O(1)-query local tester)"
      residualAssumptions :=
        [ "Fixed parameter θ (NOT trained on task-dependent sample)",
          "Loss in [0, B]",
          "Finite uniform population on ZMod p × ZMod p with primes q < p",
          "Finite ε ≠ ⊤",
          "When ε is supplied by locate_foldedMod_prime, localization uses the full-table (π_in, π_out)-invariant structural verifier (p² queries & O(p!) permutation search per check; counting LocalToGlobal constant p³), NOT an O(1)-query local property tester (contrast locate_foldedMod_comm / GroupLawTester.locate_comm_sharp: genuine 2-query local tester with constant 1/2 and O(1/ε² log(1/δ)) query complexity)" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_near_risk_transfer",
          "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_risk_le_of_near" ] },
    { transferId := "transfer-trained-stability-near"
      bridgeModule := "Bridge.Generative.TrainedTransferBridge"
      cardId := none
      axis := "algorithm"
      scope := .trainedStability
      distanceMetric := "TV"
      degradationRate := "(B + n * β) * ε (tightens naive B * (n + 1) * ε via optimal maximal coupling)"
      residualAssumptions :=
        [ "Finite example space Z (or finite X, Y for Near ε T region form)",
          "Sampling.IID on coupled product probability space",
          "Loss bounded in [0, B]",
          "β-uniform loss stability (β ≥ 0)" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_stability_near_transfer",
          "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_near_region_transfer" ] },
    { transferId := "transfer-ridge-n-independent"
      bridgeModule := "Bridge.Generative.TrainedTransferBridge"
      cardId := none
      axis := "algorithm"
      scope := .trainedStability
      distanceMetric := "TV"
      degradationRate := "(B + C / wd) * ε (n-independent; empirical ridge C = L_w * (2 * R * M_err); Fourier Task 1/2: R = sqrt p, B_y = 1)"
      residualAssumptions :=
        [ "Finite X, Y, J and n ≥ 1",
          "Bounded features ‖Φ(x)‖² ≤ R_sq and targets ‖enc y‖² ≤ B_y²",
          "Positive weight decay wd > 0",
          "Sampling.IID on coupled probability space" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_ridge_trained_learner_n_independent_transfer",
          "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_empRidge_sqLoss_n_independent_transfer",
          "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task1",
          "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task2" ] },
    { transferId := "transfer-trained-taskDist-kl"
      bridgeModule := "Bridge.Generative.TrainedTransferBridge"
      cardId := none
      axis := "task"
      scope := .trainedStability
      distanceMetric := "taskDist / KL (Pinsker)"
      degradationRate := "(B + n * β) * ε (taskDist) or (B + n * β) * sqrt(klDiv / 2) (KL Pinsker)"
      residualAssumptions :=
        [ "Finite X, Y with probability population P (for taskDist) or finite Z with klDiv ρ ρ' ≠ ⊤ (for KL)",
          "Deterministic tasks f, g (for taskDist form)",
          "Loss bounded in [0, B] and β-uniformly loss-stable trained learner" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_taskDist_transfer",
          "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_kl_transfer" ] },
    { transferId := "transfer-pureDP-trained"
      bridgeModule := "Bridge.Generative.TrainedTransferBridge"
      cardId := none
      axis := "algorithm"
      scope := .trainedStability
      distanceMetric := "TV"
      degradationRate := "(B + n * (B * (exp ε_dp - 1))) * ε"
      residualAssumptions :=
        [ "Finite example space Z and finite parameter space Θ",
          "ε_dp-PureDP randomized learner (ε_dp ≥ 0) returning probability measures",
          "Loss bounded in [0, B]",
          "Sampling.IID on coupled probability space" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_pureDP_trained_learner_transfer" ] },
    { transferId := "transfer-softmaxCE-zeroOne-calibration"
      bridgeModule := "Bridge.Generative.TrainedTransferBridge"
      cardId := none
      axis := "objective"
      scope := .fixedParam
      distanceMetric := "softmaxCE / log 2"
      degradationRate := "popZeroOneRisk ≤ popSoftmaxCERisk / log 2 (exact tightness on ZMod 2)"
      residualAssumptions :=
        [ "Finite input space X and finite label space Y",
          "Finite measure P on X × Y",
          "Strict-argmax 0-1 evaluation metric paired with softmax cross-entropy training loss" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_softmaxCE_to_zeroOne_calibration_transfer" ] },
    { transferId := "transfer-whitebox-plus-blackbox-coupled"
      bridgeModule := "Bridge.Generative.BridgePropagation"
      cardId := none
      axis := "sampling"
      scope := .trainedStability
      distanceMetric := "product-measure"
      degradationRate := "δ_loc + δ_train (white-box deterministic checks add 0 statistical failure probability)"
      residualAssumptions :=
        [ "White-box property WB certified deterministically (b = true → WB)",
          "Independent localization and training spaces μ_loc × μ_train" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_plus_blackbox_coupled" ] },
    { transferId := "transfer-empirical-bridge-mcdiarmid"
      bridgeModule := "Bridge.Generative.EmpiricalBridgeCert"
      cardId := none
      axis := "algorithm"
      scope := .trainedStability
      distanceMetric := "taskDist / McDiarmid"
      degradationRate := "b + (B + C / wd) * ε_hat + η with failure ≤ exp(-2 m_loc t^2) + exp(-2 n wd^2 η^2 / C^2)"
      residualAssumptions :=
        [ "IID query and training access (ResidualAssumptions)",
          "Label fidelity A4 and zero held-out leakage A2",
          "Ridge stability β = C / (n * wd) on finite example space" ]
      leanDecls :=
        [ "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee",
          "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation",
          "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.digits8x8_bridge_cert_nonvacuous" ] } ]

/-! ## 6. Kernel-Typechecked Proof Bindings & Coverage Verification -/

/-- Kernel-typechecked theorem bindings corresponding 1-to-1 with `bridgeRegistryCatalog`.
Every entry embeds an actual Lean theorem proof term verified by Lean's kernel. -/
def verifiedBridgeBindings : List BridgeKernelBinding :=
  [ BridgeKernelBinding.ofProof "wb-subadditive-cost"
      (fun (X Y Z : Type) (c : OpenTheory.Generative.SubadditiveCost X Y Z)
        (f : X → Y) (g : Y → Z) (B1 B2 : ℕ)
        (hchk : (decide (c.costXY f ≤ B1) && decide (c.costYZ g ≤ B2)) = true) =>
        bridge_cost_whitebox_checkable c f g B1 B2 hchk),
    BridgeKernelBinding.ofProof "wb-grammar-arch-depth-width"
      (fun (Θ : Type) (ps : List TorchLean.Shape) (σ τ : TorchLean.Shape)
        (t : OpenTheory.Grammar.Arch ps [σ] [τ])
        (model : Θ → TorchLean.Tensor ℝ σ → TorchLean.Tensor ℝ τ)
        (harch : Architecture.ArchitectureIs t model) (k w : ℕ)
        (hchk : (decide (t.depth ≤ k) && decide (t.width ≤ w)) = true) =>
        bridge_arch_depth_width_whitebox_checkable t model harch k w hchk),
    BridgeKernelBinding.ofProof "wb-bounded01-finite"
      (fun (O Y : Type) [Fintype O] [Fintype Y] (loss : O → Y → ℝ)
        [∀ o y, Decidable (0 ≤ loss o y ∧ loss o y ≤ 1)]
        (hchk : decide (∀ p : O × Y, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1) = true) =>
        bridge_bounded01_finite_whitebox_checkable loss hchk),
    BridgeKernelBinding.ofProof "bridge-task-distance"
      (fun (X Y : Type) [MeasurableSpace X] (P : Measure X) (f g h : X → Y) =>
        Assumptions.taskDist_triangle P f g h),
    BridgeKernelBinding.ofProof "bridge-population-distance"
      (fun (X : Type) [MeasurableSpace X] (𝒯 : TestClass X) (P Q R : Measure X)
        [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] =>
        Assumptions.ipmDist_triangle 𝒯 P Q R),
    BridgeKernelBinding.ofProof "bridge-tester"
      (fun (A B 𝒬 : Type) [MeasurableSpace A] [MeasurableSpace 𝒬]
        (P : Measure A) (Q : Measure 𝒬) [IsProbabilityMeasure Q]
        (check : (A → B) → 𝒬 → Prop) (f : A → B) (R : Set (A → B)) (c : ℝ≥0∞)
        (τ t : ℝ) (hL : LocalToGlobal P Q check R c)
        (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t) (m : ℕ) =>
        Bridge.locate (τ := τ) hL hE ht m),
    BridgeKernelBinding.ofProof "bridge-linearity-f2"
      (fun (V : Type) [AddCommGroup V] [Fintype V] [MeasurableSpace V]
        [MeasurableSingletonClass V] (hV : ∀ x : V, x + x = 0)
        (f : V → ZMod 2) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        Bridge.locate_linearity (τ := τ) hV f ht m),
    BridgeKernelBinding.ofProof "bridge-additivity-finite-group"
      (fun (G A : Type) [AddCommGroup G] [Fintype G] [MeasurableSpace G]
        [MeasurableSingletonClass G] [AddCommGroup A]
        (f : G → A) (τ t : ℝ) (ht : 0 ≤ t) (hθ : τ + t ≤ 1 / 6) (m : ℕ) =>
        Bridge.locate_zmod (τ := τ) f ht hθ m),
    BridgeKernelBinding.ofProof "bridge-junta"
      (fun (ι B : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] =>
        @Bridge.locate_junta ι B _ _ _),
    BridgeKernelBinding.ofProof "bridge-invariance"
      (fun (X Y G : Type) [Group G] [Fintype G] [MulAction G X]
        [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
        [MeasurableConstSMul G X] [MeasurableSpace G] [MeasurableSingletonClass G]
        (P : Measure X) [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
        (f : X → Y) (hf : Measurable f) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        Bridge.Invariance.locate_invariance (G := G) (τ := τ) P hf ht m),
    BridgeKernelBinding.ofProof "bridge-symmetry"
      (fun (ι R Y : Type) [Fintype ι] [MeasurableSpace R]
        [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
        [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
        (P : Measure (ι → R)) [IsProbabilityMeasure P]
        [SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) P]
        (f : (ι → R) → Y) (hf : Measurable f) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        Bridge.locate_symmetry (τ := τ) P hf ht m),
    BridgeKernelBinding.ofProof "bridge-lipschitz-finite"
      (fun (X : Type) [PseudoMetricSpace X] [Fintype X] [MeasurableSpace X]
        [MeasurableSingletonClass X] [Nonempty X]
        (L : ℝ≥0) (f : X → ℝ) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        Bridge.Lipschitz.locate_lipschitz (τ := τ) L f ht m),
    BridgeKernelBinding.ofProof "bridge-two-sample-ipm"
      (fun (Z : Type) [MeasurableSpace Z] (m : ℕ) (P Q : Measure Z)
        [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (tests : Finset (Z → ℝ)) (s τ : ℝ) (hm : 0 < m) (hs : 0 ≤ s) (hτ : 0 ≤ τ)
        (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1) =>
        Bridge.Sampling.soundness (P := P) (Q := Q) (s := s) (τ := τ) hm hs hτ ht hb),
    BridgeKernelBinding.ofProof "bridge-group-law"
      (fun (p : ℕ) [NeZero p] (f : ZMod p × ZMod p → ZMod p)
        (τ t : ℝ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (m : ℕ) =>
        Bridge.Demo.locate_groupLaw (τ := τ) f ht hτt m),
    BridgeKernelBinding.ofProof "bridge-thresholds-adaptive"
      (fun (A B Q : Type) [MeasurableSpace A] [MeasurableSpace Q]
        (P : Measure A) (D : Measure Q) [IsProbabilityMeasure D]
        (check : (A → B) → Q → Prop) (f : A → B) (R : Set (A → B)) (c ρ : ℝ≥0∞)
        (hL : rej D check f < ρ → distToSet P f R ≤ c * rej D check f)
        (hE : MeasurableSet {q | ¬ check f q}) (K : ℕ) (τ : Fin K → ℝ)
        (t : ℝ) (ht : 0 ≤ t) (hρ : ∀ k, ENNReal.ofReal (τ k + t) ≤ ρ) (m : ℕ) =>
        Bridge.Demo.locate_thresholds hL hE τ ht hρ m),
    BridgeKernelBinding.ofProof "bridge-limit-mixture"
      (fun (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ)
        (laws : Set (Measure (X × Y))) (M : Measure (Measure (X × Y)))
        [IsProbabilityMeasure M] (S : Measure (Fin n → X × Y))
        (hM : ∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ)
        (hS : Sampling.MixtureOfIID M S)
        (φ : (Fin n → X × Y) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∀ d, φ d ≤ 1)
        (α : ℝ≥0∞)
        (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ →
          (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw ρ n) ≤ α) =>
        bridge_iid_vs_mixture_untestable hM hS hφ hφ1 hLevel),
    BridgeKernelBinding.ofProof "bridge-limit-ae-continuous"
      (fun (P : Measure ℝ) [NullSingletonClass P] (f : ℝ → ℝ) (hf : Measurable f) =>
        bridge_continuous_iid_untestable (P := P) hf),
    BridgeKernelBinding.ofProof "bridge-limit-ae-lipschitz"
      (fun (P : Measure ℝ) [NullSingletonClass P] (f : ℝ → ℝ) (hf : Measurable f) =>
        bridge_lipschitz_iid_untestable (P := P) hf),
    BridgeKernelBinding.ofProof "bridge-relabel-group-law"
      (fun (p : ℕ) [Fact (Nat.Prime p)] (f : ZMod p × ZMod p → ZMod p)
        (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        GroupLawTester.locate_relabelGroup_prime (τ := τ) f ht m),
    BridgeKernelBinding.ofProof "bridge-relabel-comm-sharp"
      (fun (p : ℕ) [NeZero p] (f : ZMod p × ZMod p → ZMod p)
        (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (m : ℕ)
        (hm : Real.log (1 / δ) / (8 * ε ^ 2) ≤ (m : ℝ)) =>
        GroupLawTester.locate_comm_sharp_query_complexity f hε hδ hm),
    BridgeKernelBinding.ofProof "bridge-folded-mod-tester"
      (fun (p q : ℕ) [NeZero p] [NeZero q] (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
        (f : ZMod p × ZMod p → ZMod q) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        FoldedModTester.locate_foldedMod_prime (τ := τ) hp hq hqp f ht m),
    BridgeKernelBinding.ofProof "bridge-folded-comm-sharp"
      (fun (p qMod : ℕ) [NeZero p] (f : ZMod p × ZMod p → ZMod qMod)
        (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        FoldedModTester.locate_foldedMod_comm (τ := τ) f ht m),
    BridgeKernelBinding.ofProof "wb-folded-composed-arch"
      (fun (p q n : ℕ) [NeZero p] [NeZero q]
        (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
        (Θ : Type) (ps₁ ps₂ : List TorchLean.Shape) (σ τ ρ s : TorchLean.Shape)
        (t₁ : OpenTheory.Grammar.Arch ps₁ [σ] [τ])
        (t₂ : OpenTheory.Grammar.Arch ps₂ [τ] [ρ])
        (model : Θ → TorchLean.Tensor ℝ σ → TorchLean.Tensor ℝ ρ)
        (harch : Architecture.ArchitectureIs (OpenTheory.Grammar.Arch.seq t₁ t₂) model)
        (k w B₁ B₂ : ℕ)
        (hchk :
          (decide ((OpenTheory.Grammar.Arch.seq t₁ t₂).depth ≤ k) &&
           decide (t₁.width ≤ w) &&
           decide (t₂.width ≤ w) &&
           decide (OpenTheory.Grammar.Arch.numParams ps₁ ≤ B₁) &&
           decide (OpenTheory.Grammar.Arch.numParams ps₂ ≤ B₂)) = true)
        (state : Optim.SGD.State ℝ s) (parameters gradients : TorchLean.Tensor ℝ s) =>
        FoldedModTester.foldedMod_composed_arch_whitebox_checkable
          (n := n) π_in π_out t₁ t₂ model harch k w B₁ B₂ hchk state parameters gradients),
    BridgeKernelBinding.ofProof "bridge-limit-folded-mixture"
      (fun (p q n : ℕ) [NeZero p] [NeZero q]
        (M : Measure (Measure ((ZMod p × ZMod p) × ZMod q))) [IsProbabilityMeasure M]
        (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q))
        (hM : ∀ᵐ ρ ∂M, ρ ∈ FoldedModTester.foldedSettingDataLaws p q n)
        (hS : Sampling.MixtureOfIID M S)
        (φ : (Fin n → (ZMod p × ZMod p) × ZMod q) → ℝ≥0∞)
        (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1) (α : ℝ≥0∞)
        (hLevel : ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
          (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
            (Assumptions.Instances.FoldedModularAddition.foldedModAddSetting p q π_in π_out n).law
            n) ≤ α) =>
        FoldedModTester.foldedMod_iid_vs_mixture_untestable hM hS hφ hφ_one hLevel),
    BridgeKernelBinding.ofProof "wb-softmax-ce-calibration"
      (fun (Y : Type) [Fintype Y] (z : Y → ℝ) (y : Y)
        (hce : OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxCELoss z y < Real.log 2) =>
        TrainedTransferBridge.bridge_softmaxCE_margin_whitebox_cert z y hce),
    BridgeKernelBinding.ofProof "wb-adversarial-robustness-task1"
      (fun (p : ℕ) [NeZero p] (hp : 2 ≤ p) (π : Equiv.Perm (ZMod p)) (a b : ZMod p) =>
        TrainedTransferBridge.bridge_adversarial_robustness_cert_task1 hp π a b),
    BridgeKernelBinding.ofProof "wb-adversarial-robustness-task2"
      (fun (p q : ℕ) [NeZero p] [NeZero q] (hq : 2 ≤ q) (hqp : q ≤ p)
        (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) =>
        TrainedTransferBridge.bridge_adversarial_robustness_cert_task2 hq hqp π_in π_out a b),
    BridgeKernelBinding.ofProof "wb-propagation-mlp-dynamics-cost"
      (And.intro
        (fun (c B : BridgePropagation.NatCostBudget)
          (hchk : BridgePropagation.checkNatCostBudget c B = true) =>
          BridgePropagation.bridge_whitebox_nat_costVector_budget c B hchk)
        (fun (d m n : ℕ) (net : TwoLayerNet d m) (η lam A L E : ℚ) (w2 : Fin m → ℚ)
          (hw2 : ∀ i : Fin m, net.W₂ 0 i = (w2 i : ℝ))
          (hchk : BridgePropagation.checkRatMLPContractive m n η lam A L E w2 = true) =>
          BridgePropagation.bridge_whitebox_rat_twoLayerNet_hyperparams net η lam A L E w2 hw2 hchk)),
    BridgeKernelBinding.ofProof "bridge-propagation-shift-invariance"
      (fun (X Y G : Type) [Group G] [Fintype G] [MulAction G X]
        [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
        [MeasurableConstSMul G X] [MeasurableSpace G] [MeasurableSingletonClass G]
        (P : Measure X) [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
        (f : X → Y) (hf : Measurable f) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) =>
        BridgePropagation.bridge_testable_group_shift_invariance (G := G) (τ := τ) P hf ht m),
    BridgeKernelBinding.ofProof "bridge-propagation-untestable-subfamilies"
      (fun (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ)
        (laws' laws : Set (Measure (X × Y))) (hsub : laws' ⊆ laws)
        (M : Measure (Measure (X × Y))) [IsProbabilityMeasure M]
        (S : Measure (Fin n → X × Y))
        (hM : ∀ᵐ ρ ∂M, ρ ∈ laws' ∧ IsProbabilityMeasure ρ)
        (hS : Sampling.MixtureOfIID M S)
        (φ : (Fin n → X × Y) → ℝ≥0∞) (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
        (α : ℝ≥0∞)
        (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ →
          (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw ρ n) ≤ α) =>
        BridgePropagation.bridge_untestable_iid_subfamily hsub hM hS hφ hφ_one hLevel),
    BridgeKernelBinding.ofProof "bridge-empirical-cert-tightness"
      (fun (b B C wd ε τ_base : ℝ) (hB : 0 < B) (hC : 0 ≤ C) (hwd : 0 < wd)
        (hε_pos : 0 < ε) (hε_lt : ε < (τ_base - b) / (B + C / wd)) =>
        EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation hB hC hwd hε_pos hε_lt) ]

/-- Kernel-typechecked theorem bindings corresponding 1-to-1 with `bridgeTransferCatalog`. -/
def verifiedTransferBindings : List BridgeKernelBinding :=
  [ BridgeKernelBinding.ofProof "transfer-fixedparam-risk"
      (fun (X Y O Θ U : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
        (n : ℕ) (T : Set (X → Y)) (hT : ∀ g ∈ T, Measurable g)
        (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) =>
        Bridge.Holds.near (O := O) (U := U) (n := n) (θ := θ) (b := b) hT hB0 hε),
    BridgeKernelBinding.ofProof "transfer-erm-near-chain"
      (fun (X Y Θ U : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
        [DecidableEq Y] [Fintype Θ] (n : ℕ) (s : Setting X Y Y Θ U n)
        [IsProbabilityMeasure s.population] (hS : Sampling.IID s.law s.sampling)
        (hloss : Objective.ZeroOne s.loss) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
        (R : Set (X → Y)) (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
        (η : ℝ) (hη : 0 ≤ η) (hnear : s ∈ Near (ENNReal.ofReal η) R)
        (erm : (Fin n → X × Y) → Θ)
        (herm : ∀ S, StatLean.StatisticalLearning.IsERM Set.univ s.pointLoss S (erm S))
        (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) =>
        Bridge.Chain.erm_risk_le_of_near s hS hloss hmeas hR hreal hη hnear erm herm hn hε),
    BridgeKernelBinding.ofProof "transfer-sparse-parity-chain"
      (fun (d : ℕ) (U : Type) [MeasurableSpace U] (n : ℕ)
        (s : Setting (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n)
        (hP : Population.Uniform s.population) (f : (Fin d → ZMod 2) → ZMod 2)
        (hf : Task.Deterministic s.task f) (hS : Sampling.IID s.law s.sampling)
        (hmodel : s.model = Bridge.Demo.parity) (hloss : Objective.ZeroOne s.loss)
        (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
        (herm : ∀ S, StatLean.StatisticalLearning.IsERM Set.univ s.pointLoss S (erm S))
        (hn : 1 ≤ n) (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
        (m : ℕ) =>
        Bridge.Demo.sparseParity_chain s hP hf hS hmodel hloss erm herm hn hτ ht hδ hδ1 m),
    BridgeKernelBinding.ofProof "transfer-modular-addition-chain"
      (fun (p : ℕ) [NeZero p] (U : Type) [MeasurableSpace U] (n : ℕ)
        (s : Setting (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n)
        (hP : Population.Uniform s.population) (f : ZMod p × ZMod p → ZMod p)
        (hf : Task.Deterministic s.task f) (hS : Sampling.IID s.law s.sampling)
        (hmodel : s.model = Bridge.Demo.pairLinear) (hloss : Objective.ZeroOne s.loss)
        (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p)
        (herm : ∀ S, StatLean.StatisticalLearning.IsERM Set.univ s.pointLoss S (erm S))
        (hn : 1 ≤ n) (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6)
        (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) =>
        Bridge.Demo.modularAddition_chain s hP hf hS hmodel hloss erm herm hn hτ ht hτt hδ hδ1 m),
    BridgeKernelBinding.ofProof "transfer-coupled-union-and-conjunction"
      (fun (Ω₁ Ω₂ : Type) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
        [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
        (Bad₁ : Set Ω₁) (Bad₂ : Set Ω₂) (Bad_e2e : Set (Ω₁ × Ω₂))
        (δ₁ δ₂ : ℝ≥0∞) (h₁ : μ₁ Bad₁ ≤ δ₁) (h₂ : μ₂ Bad₂ ≤ δ₂)
        (hcov : Bad_e2e ⊆ (Bad₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad₂)) =>
        bridge_coupled_union_bound h₁ h₂ hcov),
    BridgeKernelBinding.ofProof "transfer-dataset-tv-ipm"
      (fun (D : Type) [MeasurableSpace D] (S₁ S₂ : Measure D)
        [IsFiniteMeasure S₁] [IsFiniteMeasure S₂]
        (E : Set D) (δ ε : ℝ≥0∞) (hS₁ : S₁ E ≤ δ)
        (htv : ENNReal.ofReal |(S₁ E).toReal - (S₂ E).toReal| ≤ ε) =>
        bridge_dataset_tv_transfer hS₁ htv),
    BridgeKernelBinding.ofProof "transfer-attention-ablation"
      (fun (E F Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Z]
        (H n : ℕ) (P : OpenTheory.Population Z)
        (scores : Z → Fin H → TorchLean.Tensor ℝ [n])
        (mask : Z → Fin H → TorchLean.Tensor Bool [n])
        (values : Z → Fin H → Fin n → E)
        (proj : Fin H → (E →L[ℝ] F))
        (h₀ : Fin H) (B_V : Fin H → ℝ) (label : Z → F) (hB : 0 ≤ B_V h₀)
        (hmeas : AEStronglyMeasurable
          (fun z => ‖AttentionAblation.ablateSingleHead (scores z) (mask z) (values z) proj h₀ -
            label z‖ ^ 2) P.law)
        (hint : P.IntegrableLoss
          (fun z => ‖AttentionAblation.multiHeadOutput (scores z) (mask z) (values z) proj -
            label z‖ ^ 2))
        (hae : ∀ᵐ z ∂P.law,
          (∃ i, (mask z h₀).getScalar i = true) ∧ (∀ i, ‖values z h₀ i‖ ≤ B_V h₀)) =>
        AttentionAblation.single_head_ablation_population_mse_le
          P scores mask values proj h₀ B_V label hB hmeas hint hae),
    BridgeKernelBinding.ofProof "transfer-heldout-posttrain"
      (fun (X Y O Θ U : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
        (n : ℕ) (s : Setting X Y O Θ U n)
        [IsProbabilityMeasure s.population] [IsMarkovKernel s.task]
        (hS : Sampling.IID s.law s.sampling) (θ : Θ)
        (h01 : ∀ z, s.pointLoss θ z = 0 ∨ s.pointLoss θ z = 1)
        (hmeas : Measurable (s.pointLoss θ)) (δ : ℝ) =>
        Bridge.Demo.heldout_clopperPearson s hS h01 hmeas δ),
    BridgeKernelBinding.ofProof "transfer-relabel-group-near"
      (fun (p : ℕ) [NeZero p] (O Θ U : Type) [MeasurableSpace U] (n : ℕ)
        (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
        (s : Setting (ZMod p × ZMod p) (ZMod p) O Θ U n)
        (hs : s ∈ Near ε (Assumptions.Instances.RelabelledModularAddition.hypothesisClass p))
        (hreg : s ∈ RiskRegular B θ)
        (h : s ∈ RetaskBound (Assumptions.Instances.RelabelledModularAddition.hypothesisClass p) θ b) =>
        GroupLawTester.relabelGroup_near_risk_transfer hB0 hε hs hreg h),
    BridgeKernelBinding.ofProof "transfer-folded-mod-near"
      (fun (p q : ℕ) [NeZero p] [NeZero q] (O Θ U : Type) [MeasurableSpace U] (n : ℕ)
        (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) =>
        FoldedModTester.foldedMod_near_risk_transfer (p := p) (q := q)
          (O := O) (U := U) (n := n) (θ := θ) (b := b) hB0 hε),
    BridgeKernelBinding.ofProof "transfer-trained-stability-near"
      (And.intro
        (fun (n : ℕ) (Z Θ : Type) [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
          (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
          (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) (B β ε : ℝ)
          (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
          (hstab : OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable A loss β)
          (hβ : 0 ≤ β) (htv : (OpenTheory.Probability.tvDist ρ ρ').toReal ≤ ε) =>
          TrainedTransferBridge.bridge_trained_learner_stability_near_transfer
            ρ ρ' A loss hbound hstab hβ htv)
        (fun (n : ℕ) (X Y O Θ U : Type) [Fintype X] [Fintype Y]
          [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
          [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
          (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.population]
          (hiid : Sampling.IID s.law s.sampling)
          (T : Set (X → Y)) (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
          (hnear : s ∈ (Near ε T : Region X Y O Θ U n))
          (A : (Fin n → X × Y) → Θ) (B β b : ℝ)
          (hbound : ∀ θ z, 0 ≤ s.pointLoss θ z ∧ s.pointLoss θ z ≤ B)
          (hstab : OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable
            A s.pointLoss β)
          (hβ : 0 ≤ β)
          (hT : ∀ g ∈ T,
            ∫ S, StatLean.StatisticalLearning.risk
                (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g)))
                s.pointLoss (A S)
              ∂(StatLean.StatisticalLearning.sampleLaw
                (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g))) n) ≤ b) =>
          TrainedTransferBridge.bridge_trained_learner_near_region_transfer
            s hiid hε hnear A hbound hstab hβ hT)),
    BridgeKernelBinding.ofProof "transfer-ridge-n-independent"
      (And.intro
        (fun (X Y J : Type) [Fintype X] [Fintype Y] [Fintype J]
          [MeasurableSpace X] [MeasurableSpace Y]
          [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
          (n : ℕ) (hn : 1 ≤ n)
          (ρ ρ' : Measure (X × Y)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
          (Φ : X → J → ℝ) (enc : Y → Y → ℝ)
          (loss : (Y → J → ℝ) → (X × Y) → ℝ)
          (wd R_sq B_y B L_w ε : ℝ)
          (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y) (hLw : 0 ≤ L_w)
          (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
          (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
          (hbound : ∀ W z, 0 ≤ loss W z ∧ loss W z ≤ B)
          (hlip : ∀ W W' z, |loss W z - loss W' z| ≤
            L_w * Real.sqrt (OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq
              (fun c j => W c j - W' c j)))
          (htv : (OpenTheory.Probability.tvDist ρ ρ').toReal ≤ ε) =>
          TrainedTransferBridge.bridge_ridge_trained_learner_n_independent_transfer
            hn ρ ρ' Φ enc loss hwd hR hBy hLw hΦ henc hbound hlip htv)
        (And.intro
          (fun (X Y J : Type) [Fintype X] [Fintype Y] [Fintype J]
            [MeasurableSpace X] [MeasurableSpace Y]
            [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
            (n : ℕ) (hn : 1 ≤ n)
            (ρ ρ' : Measure (X × Y)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
            (Φ : X → J → ℝ) (enc : Y → Y → ℝ)
            (wd R_sq B_y ε : ℝ)
            (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y)
            (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
            (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
            (htv : (OpenTheory.Probability.tvDist ρ ρ').toReal ≤ ε) =>
            TrainedTransferBridge.bridge_empRidge_sqLoss_n_independent_transfer
              hn ρ ρ' Φ enc hwd hR hBy hΦ henc htv)
          (And.intro
            (fun (p n : ℕ) [NeZero p] (hn : 1 ≤ n) (π : Equiv.Perm (ZMod p))
              (ρ ρ' : Measure ((ZMod p × ZMod p) × ZMod p))
              [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
              (wd ε : ℝ) (hwd : 0 < wd) (htv : (OpenTheory.Probability.tvDist ρ ρ').toReal ≤ ε) =>
              TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task1
                hn π ρ ρ' hwd htv)
            (fun (p q n : ℕ) [NeZero p] [NeZero q] (hn : 1 ≤ n) (π_in : Equiv.Perm (ZMod p))
              (ρ ρ' : Measure ((ZMod p × ZMod p) × ZMod q))
              [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
              (wd ε : ℝ) (hwd : 0 < wd) (htv : (OpenTheory.Probability.tvDist ρ ρ').toReal ≤ ε) =>
              TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task2
                hn π_in ρ ρ' hwd htv)))),
    BridgeKernelBinding.ofProof "transfer-trained-taskDist-kl"
      (And.intro
        (fun (n : ℕ) (X Y Θ : Type) [Fintype X] [Fintype Y]
          [MeasurableSpace X] [MeasurableSpace Y]
          [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
          (P : Measure X) [IsProbabilityMeasure P]
          (f g : X → Y) (A : (Fin n → X × Y) → Θ) (loss : Θ → X × Y → ℝ) (B β ε : ℝ)
          (hε : 0 ≤ ε) (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
          (hstab : OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable A loss β)
          (hβ : 0 ≤ β) (hdist : taskDist P f g ≤ ENNReal.ofReal ε) =>
          TrainedTransferBridge.bridge_trained_learner_taskDist_transfer
            P f g A loss hε hbound hstab hβ hdist)
        (fun (n : ℕ) (Z Θ : Type) [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
          (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
          (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) (B β : ℝ)
          (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
          (hstab : OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable A loss β)
          (hβ : 0 ≤ β) (hkl : InformationTheory.klDiv ρ ρ' ≠ ⊤) =>
          TrainedTransferBridge.bridge_trained_learner_kl_transfer
            ρ ρ' A loss hbound hstab hβ hkl)),
    BridgeKernelBinding.ofProof "transfer-pureDP-trained"
      (fun (n : ℕ) (Z Θ : Type) [Fintype Z] [Fintype Θ]
        [MeasurableSpace Z] [MeasurableSpace Θ]
        [MeasurableSingletonClass Z] [MeasurableSingletonClass Θ]
        (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
        (A : (Fin n → Z) → Measure Θ) [∀ S, IsProbabilityMeasure (A S)]
        (loss : Θ → Z → ℝ) (B ε_dp ε : ℝ)
        (hε : 0 ≤ ε_dp) (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
        (hdp : OpenTheory.Generative.CoupledStabilityAndRobustness.PureDP A ε_dp)
        (htv : (OpenTheory.Probability.tvDist ρ ρ').toReal ≤ ε) =>
        TrainedTransferBridge.bridge_pureDP_trained_learner_transfer
          ρ ρ' A loss hε hbound hdp htv),
    BridgeKernelBinding.ofProof "transfer-softmaxCE-zeroOne-calibration"
      (fun (X Y : Type) [Fintype X] [Fintype Y]
        [MeasurableSpace X] [MeasurableSpace Y]
        [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
        (P : Measure (X × Y)) [IsFiniteMeasure P] (f : X → Y → ℝ) =>
        TrainedTransferBridge.bridge_softmaxCE_to_zeroOne_calibration_transfer P f),
    BridgeKernelBinding.ofProof "transfer-whitebox-plus-blackbox-coupled"
      (fun (Ω_loc Ω_train : Type) [MeasurableSpace Ω_loc] [MeasurableSpace Ω_train]
        (μ_loc : Measure Ω_loc) (μ_train : Measure Ω_train)
        [IsProbabilityMeasure μ_loc] [IsProbabilityMeasure μ_train]
        (WB : Prop) (b : Bool) (hwb : b = true → WB) (hchk : b = true)
        (Bad_loc : Set Ω_loc) (Bad_train : Set Ω_train) (Bad_e2e : Set (Ω_loc × Ω_train))
        (δ_loc δ_train : ℝ≥0∞)
        (hloc : μ_loc Bad_loc ≤ δ_loc) (htrain : μ_train Bad_train ≤ δ_train)
        (hcov : WB → Bad_e2e ⊆ (Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) =>
        BridgePropagation.bridge_whitebox_plus_blackbox_coupled hwb hchk hloc htrain hcov),
    BridgeKernelBinding.ofProof "transfer-empirical-bridge-mcdiarmid"
      (fun (b B C wd ε τ_base : ℝ) (hB : 0 < B) (hC : 0 ≤ C) (hwd : 0 < wd)
        (hε_pos : 0 < ε) (hε_lt : ε < (τ_base - b) / (B + C / wd)) =>
        EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation hB hC hwd hε_pos hε_lt) ]

/-- Every entry in `bridgeRegistryCatalog` is paired 1-to-1 with a kernel-typechecked Lean proof
binding in `verifiedBridgeBindings`. -/
theorem bridgeRegistryCatalog_ids_match_bindings :
    bridgeRegistryCatalog.map (·.entryId) = verifiedBridgeBindings.map (·.entryId) := by
  simp only [bridgeRegistryCatalog, verifiedBridgeBindings, List.map]
  rfl

/-- Every entry in `bridgeTransferCatalog` is paired 1-to-1 with a kernel-typechecked Lean proof
binding in `verifiedTransferBindings`. -/
theorem bridgeTransferCatalog_ids_match_bindings :
    bridgeTransferCatalog.map (·.transferId) = verifiedTransferBindings.map (·.entryId) := by
  simp only [bridgeTransferCatalog, verifiedTransferBindings, List.map]
  rfl

/-- Canonical list of all 24 indexed `Bridge/` Lean modules (100% of `formal/core/Bridge/**/*.lean`:
17 core modules plus all 7 generative Bridge modules). -/
def indexedBridgeModules : List String :=
  [ "Bridge.Basic",
    "Bridge.Tester",
    "Bridge.Transfer",
    "Bridge.Linearity",
    "Bridge.LinearityZMod",
    "Bridge.Junta",
    "Bridge.Invariance",
    "Bridge.Instances",
    "Bridge.Lipschitz",
    "Bridge.Limits",
    "Bridge.Sampling",
    "Bridge.Demo.Chain",
    "Bridge.Demo.SparseParity",
    "Bridge.Demo.ModularAddition",
    "Bridge.Demo.RealWorld",
    "Bridge.Demo.Thresholds",
    "Bridge.Demo.GroupLaw",
    "Bridge.Generative.Rules",
    "Bridge.Generative.Registry",
    "Bridge.Generative.GroupLawTester",
    "Bridge.Generative.FoldedModTester",
    "Bridge.Generative.TrainedTransferBridge",
    "Bridge.Generative.EmpiricalBridgeCert",
    "Bridge.Generative.BridgePropagation" ]

/-- Kernel-checked completeness of module indexing: every one of the 24 indexed `Bridge/` files
is covered in `bridgeRegistryCatalog` or `bridgeTransferCatalog`. -/
theorem indexedBridgeModules_all_covered :
    ∀ m ∈ indexedBridgeModules,
      m ∈ (bridgeRegistryCatalog.map (·.bridgeModule) ++
        bridgeTransferCatalog.map (·.bridgeModule)) := by
  intro m hm
  simp only [indexedBridgeModules, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bridgeRegistryCatalog, bridgeTransferCatalog]

end OpenTheory.Bridge.Generative
