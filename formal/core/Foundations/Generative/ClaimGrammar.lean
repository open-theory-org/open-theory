/-! # Closed Algebraic Claim Grammar for Theory Space (`Foundations/Generative/ClaimGrammar.lean`)

Pure Lean (`Init`-only) algebraic grammar of mathematical claim forms in OpenTheory's
Theorem & Open-Claim Atlas, mirroring the closed `Observable × Domain × Aggregate` grammar
of `formal/core/Specs/Basic.lean` + `formal/core/Specs/Cells.lean`.

Design invariants:
1. Imports ONLY Lean `Init` (zero Mathlib, zero `MetaM`, zero `unsafe`, zero `partial`,
   zero `native_decide`, zero `sorry`, parser-safe for `lean_source.py` and `lake comparator`).
2. **Closed algebraic product:** `ClaimForm = SettingKind × ObservableKind × ClaimModality`
   (`6 × 13 × 6 = 468` cells), partitioned explicitly into `admissibleClaimForms` and
   `inadmissibleClaimForms` (`n/a` with mathematical justification), proved exhaustive in Lean.
3. **Claims vs. proof plumbing:** `SequentRole` separates `canonicalClaim` (entering the
   Theorem Grid, Open-Claim Grid, and `[L_R, U_R]` Sharp Brackets) from `supportingLemma` and
   `logicalHelper` (still compiled, axiom-audited, and visible under Audit Toggle ON, never
   polluting `risk_upper` or `sharp_brackets`).
4. **100% task-agnostic:** `canonicalRegionSpine` enumerates general learning-problem regions
   spanning all 6 `SettingKind`s and canonical 6+1 / `Models.Grammar` / `Extensions` axes.
-/

namespace OpenTheory.Generative

/-- The 6 mathematical setting kinds covering `Assumptions.Setting`, `Assumptions.Extensions`,
and the literature-identified needs (`atlas/literature/needs.toml`). -/
inductive SettingKind where
  | fixedSample
  | twoLawShift
  | multiDistribution
  | stream
  | adaptive
  | minimaxGame
  deriving DecidableEq, Repr

/-- The 13 canonical mathematical observables (never raw Lean algebraic plumbing heads). -/
inductive ObservableKind where
  | identifiability
  | approximation
  | optimization
  | representation
  | generalization
  | populationRisk
  | sampleOrQueryComplexity
  | stabilityOrPrivacy
  | perturbationRobustness
  | distributionDiscrepancy
  | regret
  | resourceTradeoff
  | bridgeTestability
  deriving DecidableEq, Repr

/-- The 6 claim modalities, each with explicit monotone transfer behavior across regions. -/
inductive ClaimModality where
  | upper
  | lower
  | exact
  | universal
  | separation
  | nogo
  deriving DecidableEq, Repr

/-- Separation between canonical Atlas claims and internal proof-engineering plumbing. -/
inductive SequentRole where
  | canonicalClaim
  | supportingLemma
  | logicalHelper
  deriving DecidableEq, Repr

/-- A single cell of the closed algebraic Claim Grammar (`SettingKind × ObservableKind × Modality`). -/
structure ClaimForm where
  setting : SettingKind
  observable : ObservableKind
  modality : ClaimModality
  deriving DecidableEq, Repr

/-- A canonical region row for the *a priori* `(Canonical Region × ClaimForm)` Open-Claim Grid.
`contextIds` holds non-overlapping fallback contexts, while `structuralTokens` matches formal Lean
`Assumptions` / `Models.Grammar` / `Contexts` / module declarations directly so coarse shared
contexts never leak unrelated theorems across regions. -/
structure CanonicalRegionSpec where
  id : String
  label : String
  settingKind : SettingKind
  axesPrimitives : List String
  contextIds : List String
  structuralTokens : List String
  description : String
  deriving DecidableEq, Repr

def SettingKind.toKey : SettingKind → String
  | .fixedSample => "fixed-sample"
  | .twoLawShift => "two-law-shift"
  | .multiDistribution => "multi-distribution"
  | .stream => "stream"
  | .adaptive => "adaptive"
  | .minimaxGame => "minimax-game"

def ObservableKind.toKey : ObservableKind → String
  | .identifiability => "identifiability"
  | .approximation => "approximation"
  | .optimization => "optimization"
  | .representation => "representation"
  | .generalization => "generalization"
  | .populationRisk => "population-risk"
  | .sampleOrQueryComplexity => "sample-query-complexity"
  | .stabilityOrPrivacy => "stability-privacy"
  | .perturbationRobustness => "perturbation-robustness"
  | .distributionDiscrepancy => "distribution-discrepancy"
  | .regret => "regret"
  | .resourceTradeoff => "resource-tradeoff"
  | .bridgeTestability => "bridge-testability"

def ClaimModality.toKey : ClaimModality → String
  | .upper => "upper"
  | .lower => "lower"
  | .exact => "exact"
  | .universal => "universal"
  | .separation => "separation"
  | .nogo => "nogo"

def SequentRole.toKey : SequentRole → String
  | .canonicalClaim => "canonical-claim"
  | .supportingLemma => "supporting-lemma"
  | .logicalHelper => "logical-helper"

def ClaimForm.id (f : ClaimForm) : String :=
  s!"{f.setting.toKey}:{f.observable.toKey}:{f.modality.toKey}"

/-- Transfer direction of a modality across region inclusion `R₁ ⊆ R₂`. -/
def ClaimModality.transferDirection : ClaimModality → String
  | .upper => "downward"
  | .lower => "upward"
  | .exact => "downward"
  | .universal => "downward"
  | .separation => "paired"
  | .nogo => "access-dependent"

/-- Whether an `ObservableKind` is a quantitative scalar metric eligible for `[L_R, U_R]` brackets. -/
def ObservableKind.isQuantitative : ObservableKind → Bool
  | .identifiability => false
  | .bridgeTestability => false
  | _ => true

/-- Complete list of all 6 `SettingKind`s. -/
def allSettingKinds : List SettingKind :=
  [.fixedSample, .twoLawShift, .multiDistribution, .stream, .adaptive, .minimaxGame]

/-- Complete list of all 13 `ObservableKind`s. -/
def allObservableKinds : List ObservableKind :=
  [ .identifiability, .approximation, .optimization, .representation, .generalization,
    .populationRisk, .sampleOrQueryComplexity, .stabilityOrPrivacy, .perturbationRobustness,
    .distributionDiscrepancy, .regret, .resourceTradeoff, .bridgeTestability ]

/-- Complete list of all 6 `ClaimModality`s. -/
def allClaimModalities : List ClaimModality :=
  [.upper, .lower, .exact, .universal, .separation, .nogo]

/-- Explicit mathematical exclusion relation (`n/a` reason, or `none` when admissible).
Every `n/a` cell in the *a priori* open-claim grid cites this exact justification. -/
def ClaimForm.naReason (s : SettingKind) (o : ObservableKind) (m : ClaimModality) : Option String :=
  match s, o, m with
  -- Regret requires sequential stream or interactive adaptive feedback
  | .fixedSample, .regret, _ => some "regret requires sequential stream or adaptive feedback"
  | .twoLawShift, .regret, _ => some "regret requires sequential stream or adaptive feedback"
  | .multiDistribution, .regret, _ => some "regret requires sequential stream or adaptive feedback"
  | .minimaxGame, .regret, _ => some "minimax saddle settings measure duality gap, not online regret"
  -- Minimax games do not carry world-axis structure testing or generative discrepancy
  | .minimaxGame, .bridgeTestability, _ => some "bridge testability applies to world-axis assumptions"
  | .minimaxGame, .distributionDiscrepancy, _ => some "minimax saddle settings target Nash/duality gaps"
  -- Adaptive protocols measure interactive feedback rather than passive generative discrepancy
  | .adaptive, .distributionDiscrepancy, _ => some "generative discrepancy is defined on non-adaptive data laws"
  -- Identifiability is structural/boolean, not a scalar upper/lower bound or class separation
  | _, .identifiability, .upper => some "identifiability is structural (exact/universal/nogo), not an upper rate"
  | _, .identifiability, .lower => some "identifiability is structural (exact/universal/nogo), not a lower rate"
  | _, .identifiability, .separation => some "identifiability is per-setting rather than a class separation"
  -- Bridge testability is upper (tester), lower (sample/query lower bound), or nogo (untestable)
  | _, .bridgeTestability, .exact => some "bridge testability classifies tester upper/lower bounds and no-go limits"
  | _, .bridgeTestability, .universal => some "bridge testability depends on the access model and alternative"
  | _, .bridgeTestability, .separation => some "bridge testability separates hypothesis from alternative via upper/lower/nogo"
  -- Modality-observable structural exclusions
  | _, .regret, .universal => some "regret bounds depend on the comparator class and feedback horizon"
  | _, .regret, .exact => some "regret is characterized by upper/lower bounds and minimax limits"
  | _, .representation, .nogo => some "representation motion is quantitative (upper/lower/exact/separation)"
  | _, .representation, .universal => some "representation displacement depends on parameterization and init scale"
  | _, .resourceTradeoff, .universal => some "resource frontiers depend explicitly on the budget model"
  | _, .resourceTradeoff, .nogo => some "resource impossibilities are expressed as lower bounds or separations"
  | _, .stabilityOrPrivacy, .separation => some "stability/privacy are per-procedure bounds rather than class separations"
  | _, .perturbationRobustness, .separation => some "perturbation robustness is per-model/architecture rather than a class separation"
  | _, .distributionDiscrepancy, .universal => some "distribution discrepancy depends on the reference and generator laws"
  | _, .distributionDiscrepancy, .separation => some "generative discrepancy is measured by upper/lower/exact bounds"
  | _, .sampleOrQueryComplexity, .universal => some "sample/query complexity depends on target family complexity"
  | _, .sampleOrQueryComplexity, .exact => some "tight sample complexity is a matched [L_R, U_R] upper/lower bracket"
  | _, .generalization, .exact => some "generalization gaps are upper/lower/universal/separation bounds"
  | _, .generalization, .nogo => some "generalization limits are minimax lower bounds"
  | _, .approximation, .universal => some "approximation error depends on both target regularity and predictor class"
  | _, _, _ => none

/-- Decidable admissibility predicate for a `ClaimForm`. -/
def ClaimForm.admissible (f : ClaimForm) : Bool :=
  (ClaimForm.naReason f.setting f.observable f.modality).isNone

/-- Complete cartesian product of all `6 × 13 × 6 = 468` `ClaimForm` cells. -/
def allClaimForms : List ClaimForm :=
  allSettingKinds.flatMap fun s =>
    allObservableKinds.flatMap fun o =>
      allClaimModalities.map fun m => { setting := s, observable := o, modality := m }

/-- All admissible `ClaimForm` cells. -/
def admissibleClaimForms : List ClaimForm :=
  allClaimForms.filter ClaimForm.admissible

/-- All inadmissible (`n/a`) `ClaimForm` cells with explicit mathematical justifications. -/
def inadmissibleClaimForms : List ClaimForm :=
  allClaimForms.filter fun f => !ClaimForm.admissible f

private theorem list_filter_partition {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun x => !p x).length = l.length
  | [] => rfl
  | x :: xs => by
      cases h : p x with
      | true =>
          simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          have ih := list_filter_partition p xs
          omega
      | false =>
          simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          have ih := list_filter_partition p xs
          omega

private theorem list_length_flatMap_const {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) : ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, hf x,
        list_length_flatMap_const f k hf xs]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Exact size of the closed `SettingKind × ObservableKind × ClaimModality` product space. -/
theorem allClaimForms_length : allClaimForms.length = 468 := by
  have h1 : ∀ s : SettingKind,
      (allObservableKinds.flatMap fun o =>
        allClaimModalities.map fun m => ({ setting := s, observable := o, modality := m } : ClaimForm)).length =
      78 := fun s => by
    have hm : ∀ o : ObservableKind,
        (allClaimModalities.map fun m => ({ setting := s, observable := o, modality := m } : ClaimForm)).length = 6 :=
      fun _ => by simp [allClaimModalities]
    rw [list_length_flatMap_const _ 6 hm]
    rfl
  unfold allClaimForms
  rw [list_length_flatMap_const _ 78 h1]
  rfl

/-- Exact exhaustive partition: every cell in `allClaimForms` is either admissible or `n/a`. -/
theorem claimForms_partition :
    admissibleClaimForms.length + inadmissibleClaimForms.length = allClaimForms.length := by
  unfold admissibleClaimForms inadmissibleClaimForms
  exact list_filter_partition ClaimForm.admissible allClaimForms

/-- Every inadmissible cell carries an explicit non-empty `naReason`. -/
theorem inadmissible_has_reason :
    inadmissibleClaimForms.all (fun f => (ClaimForm.naReason f.setting f.observable f.modality).isSome) = true := by
  rw [List.all_eq_true]
  intro f hf
  simp only [inadmissibleClaimForms, List.mem_filter, ClaimForm.admissible] at hf
  cases h : ClaimForm.naReason f.setting f.observable f.modality with
  | none => simp [h] at hf
  | some _ => rfl

/-- Task-agnostic canonical region spine spanning all 6 `SettingKind`s and canonical 6+1 axes.
Every `(region, observable, modality)` cell is enumerated *a priori* in `systematic_open_grid[]`.
`contextIds` are strictly pairwise-disjoint fallback contexts, and `structuralTokens` match
explicit formal Lean assumption/model/context signatures before any context fallback applies. -/
def canonicalRegionSpine : List CanonicalRegionSpec :=
  [ { id := "reg_iid_general",
      label := "IID Bounded Supervised Learning",
      settingKind := .fixedSample,
      axesPrimitives := ["iid", "bounded01"],
      contextIds := ["ctx_setting_wellposed"],
      structuralTokens := [
        "Assumptions.Setting", "WellPosedSetting", "HeldOut", "DesignSampling",
        "OpenTheory.Regions.", "OpenTheory.Spec."
      ],
      description := "General fixed-sample IID learning with bounded loss on WellPosedSetting" },
    { id := "reg_iid_finite_class",
      label := "IID Finite-Class / Metric-Entropy Learning",
      settingKind := .fixedSample,
      axesPrimitives := ["iid", "bounded01", "finite-class"],
      contextIds := ["ctx_setting_iid"],
      structuralTokens := [
        "FiniteLearning", "FiniteClass", "Covering", "entropyIntegral", "dudley",
        "rademacher", "BinomialTail", "PACBayes", "pacBayes", "occam", "finiteClass",
        "OpenTheory.Probability.leCam"
      ],
      description := "IID learning over finite or covering-number-controlled hypothesis classes" },
    { id := "reg_arch_depth_hierarchy",
      label := "Piecewise-Affine & Deep Architecture Hierarchy",
      settingKind := .fixedSample,
      axesPrimitives := ["piecewise-affine", "deep-mlp", "depth-le", "width-le"],
      contextIds := ["ctx_depth_hierarchy"],
      structuralTokens := [
        "DepthSeparation", "Grammar.Properties", "Grammar.Arch", "ConvolutionalGeneralization",
        "IsPiecewiseAffine", "IsPositivelyHomogeneous", "sawtoothArch", "sawtooth_L1",
        "dyadicMisclass", "hierTree", "grammar_mlp", "exponential_depth_separation",
        "cnn_vs_mlp", "cnn_covering"
      ],
      description := "Models.Grammar compositional architectures, depth separation, and expressivity" },
    { id := "reg_feature_learning",
      label := "Nonlinear Two-Layer Feature Learning (muP / SGD)",
      settingKind := .fixedSample,
      axesPrimitives := ["iid", "two-layer", "sgd", "squared"],
      contextIds := ["ctx_feature_learning"],
      structuralTokens := [
        "FeatureLearning", "FeatureStep", "MultiStepSpectral", "ContinuousFeatureLearning",
        "FeatureLearningAdvantage", "MultiIndex", "MuPScaling", "mup_preactivation",
        "preactivation_shift", "staircase_", "alignment_lower_bound"
      ],
      description := "Beyond-NTK feature learning, representation displacement, and staircase/multi-index recovery" },
    { id := "reg_singular_slt",
      label := "Singular Learning & Deep Linear Plateaus",
      settingKind := .fixedSample,
      axesPrimitives := ["fixed-design", "deep-linear", "gradient-flow", "small-init", "squared"],
      contextIds := ["ctx_singular_slt"],
      structuralTokens := [
        "OpenTheory.Singular.", "OpenTheory.Plateau.", "IsRLCT", "balanced_plateau"
      ],
      description := "Singular learning theory (RLCT, resolution of singularities) and saddle-to-saddle plateaus" },
    { id := "reg_training_dynamics",
      label := "Smooth / Preconditioned Gradient Dynamics",
      settingKind := .fixedSample,
      axesPrimitives := ["gradient-descent", "smooth-in-params", "pl-condition"],
      contextIds := ["ctx_training_dynamics"],
      structuralTokens := [
        "EmpiricalRidgeAndSpectralGD", "MLPContractive", "RidgeRisk", "TrainedRidge",
        "adamW", "spectral_gd", "coupled_matrix_factor", "DescentPath", "Preconditioned"
      ],
      description := "First-order optimization, local sharpness, preconditioned descent, and edge of stability" },
    { id := "reg_sequence_icl",
      label := "Causal Attention & Sequence In-Context Learning",
      settingKind := .fixedSample,
      axesPrimitives := ["uses-attention", "causal-attention", "recurrent"],
      contextIds := ["ctx_sequence_icl"],
      structuralTokens := [
        "SeqContext", "ICLContext", "UsesAttention", "CausalAttention",
        "AttentionAblation", "AttentionLogitStability", "ICLLinearAttention",
        "SequenceArchSeparation", "attentionRisk", "IsRecurrent", "IsStatefulScan",
        "finiteState_ssm", "transformerStackLip"
      ],
      description := "Autoregressive attention, recurrent/SSM horizons, and in-context retrieval/GD" },
    { id := "reg_generative_models",
      label := "Generative & Latent-Variable Modeling",
      settingKind := .fixedSample,
      axesPrimitives := ["iid", "kl-divergence", "tv-distance"],
      contextIds := ["ctx_generative_dro"],
      structuralTokens := [
        "GenLatent", "GenDiff", "GenMetric", "GenMeas", "elbo_", "genDiff_",
        "genLatent_", "genMeas_", "genMetric_", "scoreError", "posterior_kl"
      ],
      description := "Latent-variable identifiability, ELBO/KL identities, and score/diffusion sampling error" },
    { id := "reg_two_law_shift",
      label := "Distribution Shift, Coupled Stability & Bridge Transfer",
      settingKind := .twoLawShift,
      axesPrimitives := ["shifted", "tv-distance", "lipschitz"],
      contextIds := ["ctx_setting_bridge_near", "ctx_coupled_stability_robustness"],
      structuralTokens := [
        "MeasureStabilityTransfer", "CoupledStability", "CoupledContext", "AdaptContext",
        "UniformLossStable", "PureDP", "Assumptions.Near", "Bridge.Holds.near",
        "Bridge.Sampling.", "Bridge.Transfer", "Bridge.Limits", "Bridge.Generative."
      ],
      description := "Near-region risk transfer, covariate/joint shift, algorithmic stability, and DP channels" },
    { id := "reg_multi_dist_dro",
      label := "Multi-Distribution & Group-Robust (DRO) Learning",
      settingKind := .multiDistribution,
      axesPrimitives := ["iid", "bounded01"],
      contextIds := [],
      structuralTokens := [
        "MultiDistContext", "multiDist_", "worstGroup", "groupRisk", "groupEnnRisk"
      ],
      description := "Worst-group and multi-distribution risk minimization over finite population families" },
    { id := "reg_stream_online",
      label := "Online Stream & Sequential Learning",
      settingKind := .stream,
      axesPrimitives := ["stream-prefix", "markov-chain"],
      contextIds := [],
      structuralTokens := [
        "StreamContext", "AdvOnlineContext", "Assumptions.Stream",
        "adversarial_online", "minimaxRegret", "seqRegret"
      ],
      description := "StreamSampling sequential prediction, adversarial online regret, and stopping rules" },
    { id := "reg_adaptive_interactive",
      label := "Adaptive / Interactive Protocol Learning",
      settingKind := .adaptive,
      axesPrimitives := ["protocol-prefix", "adaptive"],
      contextIds := [],
      structuralTokens := [
        "AdaptiveProtocol", "AdaptiveFactoredContext", "InteractiveFeedback",
        "Bandit", "ActiveLearning"
      ],
      description := "AdaptiveProtocol active learning, contextual bandits, and interactive feedback" },
    { id := "reg_minimax_game",
      label := "Minimax Saddle & Adversarial Training Objectives",
      settingKind := .minimaxGame,
      axesPrimitives := ["smooth-in-params", "gradient-descent"],
      contextIds := [],
      structuralTokens := [
        "SaddleContext", "maximin_le_minimax", "MinimaxGame", "dualityGap", "Nash"
      ],
      description := "Two-player saddle problems, adversarial training, and Nash/duality gap dynamics" } ]

end OpenTheory.Generative
