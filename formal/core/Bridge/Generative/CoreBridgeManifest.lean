import Foundations.Generative.AtlasMeta
import Bridge.Generative.Rules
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
import Bridge.Demo.RealWorld
import Bridge.Demo.Thresholds
import Bridge.Demo.GroupLaw

/-! # Core Systematic Quantitative Bridge Manifest (`Bridge/Generative/CoreBridgeManifest.lean`)

Provides general Layer 1 white-box checkers, sample-access impossibility wrappers, coupled
product-space composition and dataset-TV/IPM transfer theorems, `nativeBridgeNearWitness`,
and the decentralized `coreBridgeManifest` covering all 16 `atlas/bridge/bridge-*.md` cards
and general Bridge propagation rules (zero task-instance hardcoding).
-/

namespace OpenTheory.Bridge.Generative

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions OpenTheory.Bridge
open OpenTheory.Generative
open scoped ENNReal NNReal

/-! ## 1. Core General White-Box Checkers, No-Go Wrappers & Coupled Transfers -/

/-- White-box checkability for `Models.Grammar.Arch` depth and width. -/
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

/-- White-box checkability for `Models.Grammar.Arch` parameter count. -/
theorem bridge_arch_numParams_whitebox_checkable
    {Θ : Type*} {ps : List TorchLean.Shape} {σ τ : TorchLean.Shape}
    (t : OpenTheory.Grammar.Arch ps [σ] [τ])
    (model : Θ → TorchLean.Tensor ℝ σ → TorchLean.Tensor ℝ τ)
    (harch : Architecture.ArchitectureIs t model) (B : ℕ)
    (hchk : decide (OpenTheory.Grammar.Arch.numParams ps ≤ B) = true) :
    Architecture.ArchitectureIs t model ∧ OpenTheory.Grammar.Arch.numParams ps ≤ B := by
  have hle : OpenTheory.Grammar.Arch.numParams ps ≤ B := of_decide_eq_true hchk
  exact ⟨harch, hle⟩

/-- White-box checkability for `Objective.Bounded01` on finite domains. -/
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

/-- Single-dataset sample-access impossibility for `Sampling.IID` vs `Sampling.MixtureOfIID`. -/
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

/-- Coupled probability-space union bound combining independent localization and training events. -/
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

/-- Conjunction precision on a coupled product space (`Near ε₁ T₁ ∩ Near ε₂ T₂`). -/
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

/-- Dataset-TV event transfer between finite dataset measures `S₁, S₂`. -/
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

/-- Dataset-IPM event transfer when `E.indicator 1 ∈ 𝒯.tests`. -/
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

/-- `Setting`-level dataset-sampling transfer. -/
theorem bridge_setting_sampling_transfer
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    {s₁ s₂ : Setting X Y O Θ U n}
    [IsFiniteMeasure s₁.sampling] [IsFiniteMeasure s₂.sampling]
    {E : Set (Fin n → X × Y)} {δ ε : ℝ≥0∞}
    (hS₁ : s₁.sampling E ≤ δ)
    (htv : ENNReal.ofReal |(s₁.sampling E).toReal - (s₂.sampling E).toReal| ≤ ε) :
    s₂.sampling E ≤ δ + ε :=
  bridge_dataset_tv_transfer hS₁ htv

/-- Lattice inheritance for `Near` regions (`T₁ ⊆ T₂`, `ε₁ ≤ ε₂`). -/
theorem bridge_near_lattice_inheritance
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    {T₁ T₂ : Set (X → Y)} {ε₁ ε₂ : ℝ≥0∞}
    (hT : T₁ ⊆ T₂) (hε : ε₁ ≤ ε₂)
    {G : Setting X Y O Θ U n → Prop}
    (hG : Holds (Near ε₂ T₂ : Region X Y O Θ U n) G) :
    Holds (Near ε₁ T₁ : Region X Y O Θ U n) G :=
  hG.mono ((Near.mono_set hT).trans (Near.mono hε))

/-- Monotonicity of `Bridge.LocalToGlobal` in the stability constant `c`. -/
theorem localToGlobal_mono {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {P : Measure X} {Q : Measure Ω} {check : (X → Y) → Ω → Prop}
    {T : Set (X → Y)} {c₁ c₂ : ℝ≥0∞} (hc : c₁ ≤ c₂)
    (hL : OpenTheory.Bridge.LocalToGlobal P Q check T c₁) :
    OpenTheory.Bridge.LocalToGlobal P Q check T c₂ :=
  fun f => (hL f).trans (mul_le_mul_of_nonneg_right hc zero_le)

/-- Non-vacuity witness for `ctx_setting_bridge_near`. -/
theorem nativeBridgeNearWitness :
    ∃ s : Setting Bool Bool Bool Unit Unit 0,
      s ∈ (Near 0 {id} ∩ Bridge.RiskRegular 1 () ∩ Bridge.RetaskBound {id} () 0 :
        Region Bool Bool Bool Unit Unit 0) ∧
      s ∉ (TaskIn {id} : Region Bool Bool Bool Unit Unit 0) := by
  have hNear := Bridge.exampleSetting_near
  have hReg := Bridge.exampleSetting_regular
  have hRetask := Bridge.exampleSetting_retaskBound
  have hNotExact := Bridge.exampleSetting_not_taskIn
  refine ⟨Bridge.exampleSetting, ⟨⟨hNear, hReg⟩, hRetask⟩, hNotExact⟩

/-! ## 2. Decentralized Core Bridge Manifest (All 16 `atlas/bridge/*.md` Cards + General Rules) -/

/-- Decentralized manifest covering core `Bridge/` modules, all 16 `atlas/bridge/bridge-*.md`
cards, general Bridge lattice propagation rules, and coupled transfer channels. -/
def coreBridgeManifest : AtlasModuleManifest :=
  { manifestId := "core-bridge-layer1"
    scope := .coreGeneral
    coveredModules :=
      [ "Bridge.Basic", "Bridge.Tester", "Bridge.Transfer", "Bridge.Linearity",
        "Bridge.LinearityZMod", "Bridge.Junta", "Bridge.Invariance", "Bridge.Instances",
        "Bridge.Lipschitz", "Bridge.Limits", "Bridge.Sampling",
        "Bridge.Demo.Chain", "Bridge.Demo.RealWorld", "Bridge.Demo.Thresholds",
        "Bridge.Demo.GroupLaw", "Bridge.Generative.Rules", "Bridge.Generative.CoreBridgeManifest" ]
    witnesses :=
      [ { witnessDecl := "OpenTheory.Bridge.Generative.nativeBridgeNearWitness",
          contextId := "ctx_setting_bridge_near",
          notes := "Setting in Near 0 {id} ∩ RiskRegular ∩ RetaskBound outside exact TaskIn" } ]
    bridgeCerts :=
      [ { entryId := "wb-subadditive-cost",
          bridgeModule := "Bridge.Generative.Rules",
          axis := "computation",
          targetPrimitives := ["subadditive-cost"],
          accessModel := .whiteBox,
          status := .whiteBoxCheckable,
          distanceMetric := "exact",
          leanDecls := ["OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable"],
          notes := "Decidable white-box cost budget certification under SubadditiveCost" },
        { entryId := "wb-grammar-arch-depth-width",
          bridgeModule := "Bridge.Generative.CoreBridgeManifest",
          axis := "architecture",
          targetPrimitives := ["depth-le", "width-le", "num-params-le"],
          accessModel := .whiteBox,
          status := .whiteBoxCheckable,
          distanceMetric := "exact",
          leanDecls :=
            [ "OpenTheory.Bridge.Generative.bridge_arch_depth_width_whitebox_checkable",
              "OpenTheory.Bridge.Generative.bridge_arch_numParams_whitebox_checkable" ],
          notes := "Syntactic white-box checkability of Models.Grammar.Arch depth, width, and parameter count" },
        { entryId := "wb-bounded01-finite",
          bridgeModule := "Bridge.Generative.CoreBridgeManifest",
          axis := "objective",
          targetPrimitives := ["bounded-01"],
          accessModel := .whiteBox,
          status := .whiteBoxCheckable,
          distanceMetric := "exact",
          leanDecls := ["OpenTheory.Bridge.Generative.bridge_bounded01_finite_whitebox_checkable"],
          notes := "Exhaustive finite-domain white-box check certifying Objective.Bounded01" },
        { entryId := "bridge-task-distance",
          bridgeModule := "Bridge.Basic",
          cardId := some "bridge-task-distance",
          axis := "task",
          targetPrimitives := ["deterministic"],
          accessModel := .queries,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          leanDecls :=
            [ "OpenTheory.Assumptions.taskDist",
              "OpenTheory.Assumptions.distToSet",
              "OpenTheory.Assumptions.Near",
              "OpenTheory.Bridge.LocalToGlobal",
              "OpenTheory.Bridge.localToGlobal_of_counting" ],
          notes := "Core disagreement metric, Near neighbourhoods, and counting LocalToGlobal bridge" },
        { entryId := "bridge-population-distance",
          bridgeModule := "Bridge.Sampling",
          cardId := some "bridge-population-distance",
          axis := "population",
          targetPrimitives := ["probability"],
          accessModel := .samples,
          status := .blackBoxTestable,
          distanceMetric := "ipmDist",
          leanDecls :=
            [ "OpenTheory.Assumptions.TestClass",
              "OpenTheory.Assumptions.ipmDist",
              "OpenTheory.Assumptions.NearPopulation",
              "OpenTheory.Assumptions.ipmDist_triangle" ],
          notes := "Integral probability metric for uniformly bounded measurable test classes" },
        { entryId := "bridge-tester",
          bridgeModule := "Bridge.Tester",
          cardId := some "bridge-tester",
          axis := "task",
          targetPrimitives := ["local-to-global"],
          accessModel := .queries,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          localToGlobalConst := some "c",
          leanDecls :=
            [ "OpenTheory.Bridge.accept_le",
              "OpenTheory.Bridge.reject_le",
              "OpenTheory.Bridge.locate",
              "OpenTheory.Bridge.locate_near" ],
          notes := "Generic Hoeffding local-check tester lifting LocalToGlobal to Near(c(τ+t))" },
        { entryId := "bridge-linearity-f2",
          bridgeModule := "Bridge.Linearity",
          cardId := some "bridge-linearity",
          axis := "task",
          targetPrimitives := ["add-hom"],
          accessModel := .queries,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          localToGlobalConst := some "1",
          leanDecls :=
            [ "OpenTheory.Bridge.Linearity.blr",
              "OpenTheory.Bridge.linearity_localToGlobal",
              "OpenTheory.Bridge.locate_linearity" ],
          notes := "BLR linearity test on finite F₂-vector spaces under uniform pair queries" },
        { entryId := "bridge-additivity-finite-group",
          bridgeModule := "Bridge.LinearityZMod",
          cardId := some "bridge-additivity-finite-group",
          axis := "task",
          targetPrimitives := ["add-hom"],
          accessModel := .queries,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          localToGlobalConst := some "(3 - sqrt 5)/2 (rej < 1/6)",
          leanDecls :=
            [ "OpenTheory.Bridge.LinearityZMod.blr",
              "OpenTheory.Bridge.localToGlobal_zmod_of_lt",
              "OpenTheory.Bridge.locate_zmod" ],
          notes := "Thresholded BLR majority-vote additivity tester on finite abelian groups / ZMod p" },
        { entryId := "bridge-junta",
          bridgeModule := "Bridge.Junta",
          cardId := some "bridge-junta",
          axis := "task",
          targetPrimitives := ["junta"],
          accessModel := .queries,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          localToGlobalConst := some "|Jᶜ| / 2",
          leanDecls :=
            [ "OpenTheory.Bridge.Junta.exists_junta_dist_le",
              "OpenTheory.Bridge.junta_localToGlobal",
              "OpenTheory.Bridge.locate_junta" ],
          notes := "Hybrid flip-query junta tester on the Boolean hypercube" },
        { entryId := "bridge-invariance",
          bridgeModule := "Bridge.Invariance",
          cardId := some "bridge-invariance",
          axis := "task",
          targetPrimitives := ["invariant", "invariant-law"],
          accessModel := .queries,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          localToGlobalConst := some "1",
          leanDecls :=
            [ "OpenTheory.Bridge.Invariance.distToSet_le_rej",
              "OpenTheory.Bridge.Invariance.invariance_localToGlobal",
              "OpenTheory.Bridge.Invariance.locate_invariance" ],
          notes := "Orbit-plurality invariance tester for finite groups under G-invariant populations" },
        { entryId := "bridge-symmetry",
          bridgeModule := "Bridge.Instances",
          cardId := some "bridge-symmetry",
          axis := "task",
          targetPrimitives := ["invariant", "invariant-law"],
          accessModel := .queries,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          localToGlobalConst := some "1",
          leanDecls :=
            [ "OpenTheory.Bridge.symmetry_distToSet_le_rej",
              "OpenTheory.Bridge.symmetry_localToGlobal",
              "OpenTheory.Bridge.locate_symmetry",
              "OpenTheory.Bridge.locate_symmetry_pi",
              "OpenTheory.Bridge.locate_symmetry_uniformOn" ],
          notes := "Coordinate permutation symmetry tester via DomMulAct (Equiv.Perm ι)" },
        { entryId := "bridge-lipschitz-finite",
          bridgeModule := "Bridge.Lipschitz",
          cardId := some "bridge-lipschitz",
          axis := "task",
          targetPrimitives := ["lipschitz"],
          accessModel := .queries,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          localToGlobalConst := some "|X|",
          leanDecls :=
            [ "OpenTheory.Bridge.Lipschitz.exists_lipschitz_card_le",
              "OpenTheory.Bridge.Lipschitz.lipschitz_localToGlobal",
              "OpenTheory.Bridge.Lipschitz.locate_lipschitz",
              "OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable" ],
          notes := "McShane-extension Lipschitz tester on finite pseudometric spaces with uniform pairs" },
        { entryId := "bridge-two-sample-ipm",
          bridgeModule := "Bridge.Sampling",
          cardId := some "bridge-two-sample",
          axis := "sampling",
          targetPrimitives := ["iid", "shifted"],
          accessModel := .samples,
          status := .blackBoxTestable,
          distanceMetric := "ipmDist",
          localToGlobalConst := some "1",
          leanDecls :=
            [ "OpenTheory.Bridge.Sampling.soundness",
              "OpenTheory.Bridge.Sampling.completeness",
              "OpenTheory.Bridge.Sampling.risk_gap_le",
              "OpenTheory.Bridge.Sampling.risk_transfer" ],
          notes := "Two-sample finite-battery IPM distribution-shift tester and uniform risk-gap transfer" },
        { entryId := "bridge-group-law",
          bridgeModule := "Bridge.Demo.GroupLaw",
          cardId := some "bridge-group-law",
          axis := "task",
          targetPrimitives := ["group-law"],
          accessModel := .queries,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          localToGlobalConst := some "(3 - sqrt 5)/2 (rej < 1/6)",
          leanDecls :=
            [ "OpenTheory.Bridge.Demo.generator_accept_le",
              "OpenTheory.Bridge.Demo.locate_groupLaw",
              "OpenTheory.Bridge.Demo.modularAddition_chain_exact" ],
          notes := "Three-test sampled identification of finite group addition laws" },
        { entryId := "bridge-thresholds-adaptive",
          bridgeModule := "Bridge.Demo.Thresholds",
          axis := "task",
          targetPrimitives := ["add-hom"],
          accessModel := .adaptive,
          status := .blackBoxTestable,
          distanceMetric := "taskDist",
          localToGlobalConst := some "c (grid size K)",
          leanDecls :=
            [ "OpenTheory.Bridge.Demo.locate_thresholds",
              "OpenTheory.Bridge.Demo.chain_adaptive" ],
          notes := "Data-chosen finite-grid threshold selection with union bound over K thresholds" },
        { entryId := "bridge-limit-mixture",
          bridgeModule := "Bridge.Limits",
          cardId := some "bridge-limit-mixture",
          axis := "sampling",
          targetPrimitives := ["iid"],
          againstPrimitives := ["mixture-of-iid"],
          accessModel := .samples,
          status := .provablyUntestable,
          distanceMetric := "TV",
          leanDecls :=
            [ "OpenTheory.Bridge.Limits.mixtureOfIID_undetectable",
              "OpenTheory.Bridge.Limits.mixtureOfIID_undetectable'",
              "OpenTheory.Bridge.Generative.bridge_iid_vs_mixture_untestable" ],
          notes := "Single-dataset sample-access no-go: IID cannot be separated from MixtureOfIID" },
        { entryId := "bridge-limit-ae-continuous",
          bridgeModule := "Bridge.Limits",
          cardId := some "bridge-limit-ae-version",
          axis := "task",
          targetPrimitives := ["continuous"],
          accessModel := .samples,
          status := .provablyUntestable,
          distanceMetric := "TV",
          leanDecls :=
            [ "OpenTheory.Bridge.Limits.untestable_of_ae_eq",
              "OpenTheory.Bridge.Limits.exists_ae_eq_not_continuous",
              "OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable" ],
          notes := "Atomless IID sample-access no-go: continuous targets have discontinuous a.e.-equal versions" },
        { entryId := "bridge-limit-ae-lipschitz",
          bridgeModule := "Bridge.Limits",
          cardId := some "bridge-limit-ae-version",
          axis := "task",
          targetPrimitives := ["lipschitz"],
          accessModel := .samples,
          status := .provablyUntestable,
          distanceMetric := "TV",
          leanDecls :=
            [ "OpenTheory.Bridge.Limits.untestable_of_ae_eq",
              "OpenTheory.Bridge.Limits.exists_ae_eq_not_lipschitz",
              "OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable",
              "OpenTheory.Bridge.Limits.labelled_eq_of_ae_eq_of_marginals" ],
          notes := "Atomless IID & marginal-AC design no-go: Lipschitz targets have non-Lipschitz a.e.-equal versions" } ]
    bridgeRules :=
      [ { ruleId := "rule_wb_arch_depth_width",
          leanDecl := "OpenTheory.Bridge.Generative.bridge_arch_depth_width_whitebox_checkable",
          accessModel := .whiteBox,
          bridgeStatus := .whiteBoxCheckable,
          distanceMetric := "exact",
          sampleQueryComplexity := "O(1) deterministic AST depth/width check",
          regionAlignment := "exact-context-model",
          domainSpecialization := "Models.Grammar.Arch syntactic depth and width checks",
          requiredHeadSubstrs := ["ArchitectureIs", "DepthLE", "WidthLE"] },
        { ruleId := "rule_wb_bounded01_finite",
          leanDecl := "OpenTheory.Bridge.Generative.bridge_bounded01_finite_whitebox_checkable",
          accessModel := .whiteBox,
          bridgeStatus := .whiteBoxCheckable,
          distanceMetric := "exact",
          sampleQueryComplexity := "O(|O|*|Y|) deterministic finite-domain loss check",
          regionAlignment := "specialized-fiber",
          domainSpecialization := "Finite output/label spaces with decidable [0,1] loss bounds",
          requiredHeadSubstrs := ["Objective.Bounded01", "Objective.ZeroOne"] },
        { ruleId := "rule_wb_subadditive_cost",
          leanDecl := "OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable",
          accessModel := .whiteBox,
          bridgeStatus := .whiteBoxCheckable,
          distanceMetric := "exact-nat-budget",
          sampleQueryComplexity := "O(1) deterministic budget check",
          regionAlignment := "exact-context-model",
          domainSpecialization := "SubadditiveCost with decidable Nat budgets",
          requiredHeadSubstrs := ["SubadditiveCost"] },
        { ruleId := "rule_bb_lipschitz_queries",
          leanDecl := "OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable",
          accessModel := .queries,
          bridgeStatus := .blackBoxTestable,
          distanceMetric := "taskDist_uniformOn",
          sampleQueryComplexity := "exp(-2 * m * t^2) at radius |X|*(tau + t)",
          regionAlignment := "specialized-fiber",
          domainSpecialization := "Finite pseudometric space with uniform pair queries",
          requiredHeadSubstrs := ["LipschitzWith"] },
        { ruleId := "rule_bb_junta_queries",
          leanDecl := "OpenTheory.Bridge.locate_junta",
          accessModel := .queries,
          bridgeStatus := .blackBoxTestable,
          distanceMetric := "taskDist",
          sampleQueryComplexity := "exp(-2 * m * t^2) at radius (|J^c|/2)*(tau + t)",
          regionAlignment := "specialized-fiber",
          domainSpecialization := "Boolean hypercube with hybrid flip queries",
          requiredHeadSubstrs := ["Task.Junta"] },
        { ruleId := "rule_untestable_iid_mixture",
          leanDecl := "OpenTheory.Bridge.Generative.bridge_iid_vs_mixture_untestable",
          accessModel := .samples,
          bridgeStatus := .provablyUntestable,
          distanceMetric := "TV",
          sampleQueryComplexity := "impossible at any finite n from single-dataset samples",
          regionAlignment := "exact-context-model",
          domainSpecialization := "Single-dataset sample access: IID vs MixtureOfIID",
          requiredHeadSubstrs := ["Sampling.IID"] },
        { ruleId := "rule_untestable_continuous_iid",
          leanDecl := "OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable",
          accessModel := .samples,
          bridgeStatus := .provablyUntestable,
          distanceMetric := "ae_eq_NullSingletonClass",
          sampleQueryComplexity := "impossible at any finite n under atomless IID samples",
          regionAlignment := "specialized-fiber",
          domainSpecialization := "Atomless population [NullSingletonClass P] on ℝ",
          requiredHeadSubstrs := ["Continuous"] },
        { ruleId := "rule_untestable_lipschitz_iid",
          leanDecl := "OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable",
          accessModel := .samples,
          bridgeStatus := .provablyUntestable,
          distanceMetric := "ae_eq_NullSingletonClass",
          sampleQueryComplexity := "impossible at any finite n under atomless IID samples",
          regionAlignment := "specialized-fiber",
          domainSpecialization := "Atomless population [NullSingletonClass P] on ℝ",
          requiredHeadSubstrs := ["LipschitzWith"] } ]
    bridgeTransfers :=
      [ { transferId := "transfer-fixedparam-risk",
          bridgeModule := "Bridge.Transfer",
          cardId := some "bridge-risk-transfer",
          axis := "task",
          scope := .fixedParam,
          distanceMetric := "taskDist",
          degradationRate := "B * ε (2 * B * ε for comparisons)",
          residualAssumptions :=
            [ "Fixed parameter θ (NOT trained on task-dependent sample)",
              "Loss in [0, B]",
              "Finite population and measurable pointLoss",
              "Finite ε ≠ ⊤" ],
          leanDecls :=
            [ "OpenTheory.Bridge.Holds.near",
              "OpenTheory.Bridge.Holds.near_compare",
              "OpenTheory.Bridge.Generative.rule_near_transfer_fixedParam",
              "OpenTheory.Bridge.Generative.bridge_near_lipschitz_transfer" ],
          targetSettingClass := "Assumptions.Setting (Near ε T ∩ RiskRegular B θ ∩ RetaskBound T θ b)" },
        { transferId := "transfer-erm-near-chain",
          bridgeModule := "Bridge.Demo.Chain",
          axis := "task",
          scope := .trainedStability,
          distanceMetric := "taskDist",
          degradationRate := "c * (τ + t) + 2 * sqrt (log (2 |Θ| / δ) / (2 n))",
          residualAssumptions :=
            [ "Sampling.IID on independent training sample",
              "Objective.ZeroOne",
              "Finite Θ realizing finite target set R",
              "Fixed threshold τ before queries" ],
          leanDecls :=
            [ "OpenTheory.Bridge.Chain.erm_risk_le_of_near",
              "OpenTheory.Bridge.Chain.erm_risk_le_of_near_delta",
              "OpenTheory.Bridge.Chain.chain" ],
          targetSettingClass := "Finite-class ERM on independent localized task" },
        { transferId := "transfer-coupled-union-and-conjunction",
          bridgeModule := "Bridge.Generative.CoreBridgeManifest",
          axis := "sampling",
          scope := .trainedStability,
          distanceMetric := "product-measure",
          degradationRate := "δ_loc + δ_train (conjunction lands in Near ε₁ T₁ ∩ Near ε₂ T₂)",
          residualAssumptions :=
            [ "Independent localization and training samples on explicit product probability space",
              "Intersection of balls is NOT upgraded to ball of intersection without metric regularity" ],
          leanDecls :=
            [ "OpenTheory.Bridge.Generative.bridge_coupled_union_bound",
              "OpenTheory.Bridge.Generative.bridge_coupled_conjunction_bound",
              "OpenTheory.Bridge.Generative.bridge_near_lattice_inheritance" ],
          targetSettingClass := "Coupled product measure μ_loc.prod μ_train" },
        { transferId := "transfer-dataset-tv-ipm",
          bridgeModule := "Bridge.Generative.CoreBridgeManifest",
          cardId := some "bridge-sampling-distance",
          axis := "sampling",
          scope := .datasetDist,
          distanceMetric := "TV / ipmDist",
          degradationRate := "δ + ε (or δ + ipmDist 𝒯 S₁ S₂)",
          residualAssumptions :=
            [ "Finite dataset measures S₁, S₂",
              "For IPM form: measurable bad-event indicator belongs to TestClass 𝒯" ],
          leanDecls :=
            [ "OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer",
              "OpenTheory.Bridge.Generative.bridge_dataset_ipm_event_transfer",
              "OpenTheory.Bridge.Generative.bridge_setting_sampling_transfer",
              "OpenTheory.Bridge.Sampling.risk_transfer" ],
          targetSettingClass := "Finite dataset measures S₁, S₂ with bounded TV/IPM shift" },
        { transferId := "transfer-attention-ablation",
          bridgeModule := "Theory.Function.AttentionAblation",
          cardId := some "bridge-attention-ablation",
          axis := "architecture",
          scope := .fixedParam,
          distanceMetric := "opNorm * valueBound",
          degradationRate := "2 * R(full) + 2 * (∑_{h ∉ keep} ‖W_O,h‖ B_V,h)^2",
          residualAssumptions :=
            [ "Hard-masked multi-head attention with unmasked key per ablated head",
              "Almost-sure value norm bounds B_V,h",
              "Squared loss" ],
          leanDecls :=
            [ "OpenTheory.AttentionAblation.ablation_population_mse_le",
              "OpenTheory.AttentionAblation.single_head_ablation_population_mse_le",
              "OpenTheory.AttentionAblation.multilayer_residual_perturbation" ],
          targetSettingClass := "Multi-head attention head-ablation intervention" },
        { transferId := "transfer-heldout-posttrain",
          bridgeModule := "Bridge.Demo.RealWorld",
          axis := "sampling",
          scope := .heldoutPosttrain,
          distanceMetric := "exact-binomial",
          degradationRate := "Clopper-Pearson / exact binomial tail δ",
          residualAssumptions :=
            [ "Post-training fixed parameter θ independent of held-out set",
              "Sampling.IID superpopulation assumption (untestable against MixtureOfIID)" ],
          leanDecls :=
            [ "OpenTheory.Bridge.Demo.heldout_certificate",
              "OpenTheory.Bridge.Demo.heldout_clopperPearson" ],
          targetSettingClass := "Post-training fixed-parameter IID held-out set" } ]
    recipes :=
      [ { id := "recipe_subadditive_cost_whitebox",
          contextId := "ctx_cost",
          compositionAxis := "computational-cost",
          combinatorExpr := "Function.comp + Arch.numParams",
          combinators := ["seq", "cost"],
          inputAtoms := ["SubadditiveCost(f)", "SubadditiveCost(g)", "Models.Grammar.Arch"],
          composedOutput := "Resource-bounded composed pipeline with white-box parameter count",
          preservedProperty := "SubadditiveCost(g ∘ f) ∧ WhiteBoxCheckable(Arch.numParams)",
          leanDecls :=
            [ "OpenTheory.Generative.ruleCostComp_sound",
              "OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable",
              "OpenTheory.Bridge.Generative.bridge_arch_numParams_whitebox_checkable" ],
          notes := "Subadditive evaluation cost composes across pipelines and is deterministically white-box checkable alongside Arch.numParams" },
        { id := "recipe_bridge_coupled_transfer",
          contextId := "ctx_setting_bridge_near",
          compositionAxis := "bridge-transfer",
          combinatorExpr := "Product coupling (mu_loc × mu_train) + TV shift",
          combinators := ["par", "bridge_coupling"],
          inputAtoms := ["Bridge.Holds.near", "Coupled product measure", "Probability.tvDist"],
          composedOutput := "End-to-end localization + training + dataset-shift transfer",
          preservedProperty := "Coupled union/conjunction failure bound & dataset TV risk transfer",
          leanDecls :=
            [ "OpenTheory.Bridge.Generative.bridge_coupled_union_bound",
              "OpenTheory.Bridge.Generative.bridge_coupled_conjunction_bound",
              "OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer" ],
          notes := "Combines localization tests, training guarantees, and dataset total-variation shifts honestly on a coupled product space" } ] }

end OpenTheory.Bridge.Generative
