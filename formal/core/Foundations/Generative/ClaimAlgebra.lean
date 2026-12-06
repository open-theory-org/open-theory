import Foundations.Generative.ClaimGrammar

/-! # 4-Stage × 5-Operator Lifecycle Claim Algebra (`Foundations/Generative/ClaimAlgebra.lean`)

Pure `Init`-only extension (v2) of `Foundations/Generative/ClaimGrammar.lean` (keeping v1 100%
statement-locked and backward compatible).

Decomposes **every mathematical claim that can be made about a deep learning system** along two
orthogonal axes derived from the 6+1 learning-problem objects (`docs/architecture/mathematical-approach.md`):

1. **4 Lifecycle Stages (`LifecycleStage`)**:
   - `worldData`: World & Data (before training) — 2 observables
   - `networkLandscape`: Static Network & Loss Landscape — 3 observables
   - `trainingRepresentation`: Training Dynamics & Inner Representations — 6 observables
   - `inferenceDeployment`: Inference, Generalization & Deployment — 10 observables
   Total: **21 lifecycle-complete observables (`ObservableV2`)**.
2. **5 Claim Operators (`ClaimOperator`)**:
   - `valueBound`, `limitEndpoint`, `sensitivityShift`, `pairedSeparation`, `testabilityNoGo`.

Forms the closed algebraic product `ClaimFormV2 = SettingKind × ObservableV2 × ClaimModality`
(`6 × 21 × 6 = 756` cells) with kernel-proved exhaustive partition (`claimFormsV2_partition`),
explicit `naReason` justifications (`inadmissibleV2_has_reason`), and proved coverage of all
4 lifecycle stages and all 5 claim operators.
-/

namespace OpenTheory.Generative

/-- The 4 lifecycle stages of a deep learning problem. -/
inductive LifecycleStage where
  | worldData
  | networkLandscape
  | trainingRepresentation
  | inferenceDeployment
  deriving DecidableEq, Repr

/-- The 5 orthogonal claim operators acting on derived objects of a learning problem `s`. -/
inductive ClaimOperator where
  | valueBound
  | limitEndpoint
  | sensitivityShift
  | pairedSeparation
  | testabilityNoGo
  deriving DecidableEq, Repr

/-- Complete 21-observable decomposition across all 4 lifecycle stages. -/
inductive ObservableV2 where
  -- Stage 1: World & Data (2)
  | identifiability
  | bridgeTestability
  -- Stage 2: Static Network & Landscape (3)
  | approximation
  | landscapeGeometry
  | resourceTradeoff
  -- Stage 3: Training Dynamics & Inner Representation (6)
  | optimization
  | implicitBias
  | trajectorySharpness
  | representation
  | circuitStructure
  | adaptationForgetting
  -- Stage 4: Inference & Deployment (10)
  | generalization
  | populationRisk
  | sampleOrQueryComplexity
  | calibration
  | inferenceHorizon
  | stabilityOrPrivacy
  | memorizationLeakage
  | perturbationRobustness
  | distributionDiscrepancy
  | regret
  deriving DecidableEq, Repr

/-- A single cell of the closed v2 Claim Algebra (`SettingKind × ObservableV2 × ClaimModality`). -/
structure ClaimFormV2 where
  setting : SettingKind
  observable : ObservableV2
  modality : ClaimModality
  deriving DecidableEq, Repr

def LifecycleStage.toKey : LifecycleStage → String
  | .worldData => "world-data"
  | .networkLandscape => "network-landscape"
  | .trainingRepresentation => "training-representation"
  | .inferenceDeployment => "inference-deployment"

def LifecycleStage.label : LifecycleStage → String
  | .worldData => "1. World & Data"
  | .networkLandscape => "2. Static Network & Landscape"
  | .trainingRepresentation => "3. Training & Inner Representation"
  | .inferenceDeployment => "4. Inference & Deployment"

def ClaimOperator.toKey : ClaimOperator → String
  | .valueBound => "value-bound"
  | .limitEndpoint => "limit-endpoint"
  | .sensitivityShift => "sensitivity-shift"
  | .pairedSeparation => "paired-separation"
  | .testabilityNoGo => "testability-nogo"

def ObservableV2.toKey : ObservableV2 → String
  | .identifiability => "identifiability"
  | .bridgeTestability => "bridge-testability"
  | .approximation => "approximation"
  | .landscapeGeometry => "landscape-geometry"
  | .resourceTradeoff => "resource-tradeoff"
  | .optimization => "optimization"
  | .implicitBias => "implicit-bias"
  | .trajectorySharpness => "trajectory-sharpness"
  | .representation => "representation"
  | .circuitStructure => "circuit-structure"
  | .adaptationForgetting => "adaptation-forgetting"
  | .generalization => "generalization"
  | .populationRisk => "population-risk"
  | .sampleOrQueryComplexity => "sample-query-complexity"
  | .calibration => "calibration"
  | .inferenceHorizon => "inference-horizon"
  | .stabilityOrPrivacy => "stability-privacy"
  | .memorizationLeakage => "memorization-leakage"
  | .perturbationRobustness => "perturbation-robustness"
  | .distributionDiscrepancy => "distribution-discrepancy"
  | .regret => "regret"

/-- Exact lifecycle stage of each `ObservableV2`. -/
def ObservableV2.stage : ObservableV2 → LifecycleStage
  | .identifiability => .worldData
  | .bridgeTestability => .worldData
  | .approximation => .networkLandscape
  | .landscapeGeometry => .networkLandscape
  | .resourceTradeoff => .networkLandscape
  | .optimization => .trainingRepresentation
  | .implicitBias => .trainingRepresentation
  | .trajectorySharpness => .trainingRepresentation
  | .representation => .trainingRepresentation
  | .circuitStructure => .trainingRepresentation
  | .adaptationForgetting => .trainingRepresentation
  | .generalization => .inferenceDeployment
  | .populationRisk => .inferenceDeployment
  | .sampleOrQueryComplexity => .inferenceDeployment
  | .calibration => .inferenceDeployment
  | .inferenceHorizon => .inferenceDeployment
  | .stabilityOrPrivacy => .inferenceDeployment
  | .memorizationLeakage => .inferenceDeployment
  | .perturbationRobustness => .inferenceDeployment
  | .distributionDiscrepancy => .inferenceDeployment
  | .regret => .inferenceDeployment

/-- Primary claim operator of each `ObservableV2`. -/
def ObservableV2.primaryOperator : ObservableV2 → ClaimOperator
  | .identifiability => .testabilityNoGo
  | .bridgeTestability => .testabilityNoGo
  | .approximation => .valueBound
  | .landscapeGeometry => .valueBound
  | .resourceTradeoff => .pairedSeparation
  | .optimization => .valueBound
  | .implicitBias => .limitEndpoint
  | .trajectorySharpness => .sensitivityShift
  | .representation => .sensitivityShift
  | .circuitStructure => .valueBound
  | .adaptationForgetting => .sensitivityShift
  | .generalization => .valueBound
  | .populationRisk => .valueBound
  | .sampleOrQueryComplexity => .valueBound
  | .calibration => .valueBound
  | .inferenceHorizon => .limitEndpoint
  | .stabilityOrPrivacy => .sensitivityShift
  | .memorizationLeakage => .sensitivityShift
  | .perturbationRobustness => .sensitivityShift
  | .distributionDiscrepancy => .valueBound
  | .regret => .valueBound

/-- Canonical projection onto the v1 `ObservableKind` summary vocabulary. -/
def ObservableV2.toV1 : ObservableV2 → ObservableKind
  | .identifiability => .identifiability
  | .bridgeTestability => .bridgeTestability
  | .approximation => .approximation
  | .landscapeGeometry => .approximation
  | .resourceTradeoff => .resourceTradeoff
  | .optimization => .optimization
  | .implicitBias => .optimization
  | .trajectorySharpness => .optimization
  | .representation => .representation
  | .circuitStructure => .representation
  | .adaptationForgetting => .populationRisk
  | .generalization => .generalization
  | .populationRisk => .populationRisk
  | .sampleOrQueryComplexity => .sampleOrQueryComplexity
  | .calibration => .generalization
  | .inferenceHorizon => .populationRisk
  | .stabilityOrPrivacy => .stabilityOrPrivacy
  | .memorizationLeakage => .stabilityOrPrivacy
  | .perturbationRobustness => .perturbationRobustness
  | .distributionDiscrepancy => .distributionDiscrepancy
  | .regret => .regret

/-- Whether an `ObservableV2` is a Tier-1 end-to-end learning observable vs. a Tier-2
derived landscape/trajectory/circuit observable (both live on the exact same 6+1 lattice). -/
def ObservableV2.isTier1Core : ObservableV2 → Bool
  | .landscapeGeometry => false
  | .implicitBias => false
  | .trajectorySharpness => false
  | .circuitStructure => false
  | .adaptationForgetting => false
  | .calibration => false
  | .inferenceHorizon => false
  | .memorizationLeakage => false
  | _ => true

def ClaimFormV2.id (f : ClaimFormV2) : String :=
  s!"{f.setting.toKey}:{f.observable.toKey}:{f.modality.toKey}"

def allLifecycleStages : List LifecycleStage :=
  [.worldData, .networkLandscape, .trainingRepresentation, .inferenceDeployment]

def allClaimOperators : List ClaimOperator :=
  [.valueBound, .limitEndpoint, .sensitivityShift, .pairedSeparation, .testabilityNoGo]

def allObservableV2 : List ObservableV2 :=
  [ .identifiability, .bridgeTestability,
    .approximation, .landscapeGeometry, .resourceTradeoff,
    .optimization, .implicitBias, .trajectorySharpness,
    .representation, .circuitStructure, .adaptationForgetting,
    .generalization, .populationRisk, .sampleOrQueryComplexity,
    .calibration, .inferenceHorizon, .stabilityOrPrivacy,
    .memorizationLeakage, .perturbationRobustness, .distributionDiscrepancy, .regret ]

/-- Explicit mathematical exclusion relation (`n/a` justification, or `none` when admissible)
for the v2 4-stage Claim Algebra. -/
def ClaimFormV2.naReason (s : SettingKind) (o : ObservableV2) (m : ClaimModality) : Option String :=
  match s, o, m with
  -- Setting-level exclusions
  | .fixedSample, .regret, _ => some "regret requires sequential stream or adaptive feedback"
  | .twoLawShift, .regret, _ => some "regret requires sequential stream or adaptive feedback"
  | .multiDistribution, .regret, _ => some "regret requires sequential stream or adaptive feedback"
  | .minimaxGame, .regret, _ => some "minimax saddle settings measure duality gap, not online regret"
  | .minimaxGame, .bridgeTestability, _ => some "bridge testability applies to world-axis assumptions"
  | .minimaxGame, .distributionDiscrepancy, _ => some "minimax saddle settings target Nash/duality gaps"
  | .minimaxGame, .calibration, _ => some "calibration applies to probabilistic predictors, not saddle equilibria"
  | .minimaxGame, .memorizationLeakage, _ => some "memorization/extraction applies to data-trained predictors"
  | .adaptive, .distributionDiscrepancy, _ => some "generative discrepancy is defined on non-adaptive data laws"
  -- Observable × Modality structural exclusions
  | _, .identifiability, .upper => some "identifiability is structural (exact/universal/nogo), not an upper rate"
  | _, .identifiability, .lower => some "identifiability is structural (exact/universal/nogo), not a lower rate"
  | _, .identifiability, .separation => some "identifiability is per-setting rather than a class separation"
  | _, .bridgeTestability, .exact => some "bridge testability classifies tester upper/lower bounds and no-go limits"
  | _, .bridgeTestability, .universal => some "bridge testability depends on the access model and alternative"
  | _, .bridgeTestability, .separation => some "bridge testability separates hypothesis from alternative via upper/lower/nogo"
  | _, .regret, .universal => some "regret bounds depend on the comparator class and feedback horizon"
  | _, .regret, .exact => some "regret is characterized by upper/lower bounds and minimax limits"
  | _, .representation, .nogo => some "representation motion is quantitative (upper/lower/exact/separation)"
  | _, .representation, .universal => some "representation displacement depends on parameterization and init scale"
  | _, .circuitStructure, .universal => some "circuit/subnetwork specialization depends on architecture and task"
  | _, .trajectorySharpness, .separation => some "trajectory sharpness is a per-optimizer-step stability property"
  | _, .implicitBias, .upper => some "implicit bias characterizes an exact limit/endpoint, separation, or no-go"
  | _, .implicitBias, .lower => some "implicit bias characterizes an exact limit/endpoint, separation, or no-go"
  | _, .landscapeGeometry, .universal => some "loss-landscape geometry depends explicitly on architecture and data"
  | _, .resourceTradeoff, .universal => some "resource frontiers depend explicitly on the budget model"
  | _, .resourceTradeoff, .nogo => some "resource impossibilities are expressed as lower bounds or separations"
  | _, .adaptationForgetting, .universal => some "adaptation/forgetting depends on source-target shift and adapter rank"
  | _, .calibration, .separation => some "calibration is evaluated per predictor via upper/lower/exact/universal bounds"
  | _, .calibration, .nogo => some "calibration limits are expressed as lower bounds"
  | _, .inferenceHorizon, .universal => some "rollout/length horizon behavior depends on architecture and context budget"
  | _, .stabilityOrPrivacy, .separation => some "stability/privacy are per-procedure bounds rather than class separations"
  | _, .memorizationLeakage, .universal => some "memorization/extraction depends on sample size and model capacity"
  | _, .perturbationRobustness, .separation => some "perturbation robustness is per-model/architecture rather than a class separation"
  | _, .distributionDiscrepancy, .universal => some "distribution discrepancy depends on the reference and generator laws"
  | _, .distributionDiscrepancy, .separation => some "generative discrepancy is measured by upper/lower/exact bounds"
  | _, .sampleOrQueryComplexity, .universal => some "sample/query complexity depends on target family complexity"
  | _, .sampleOrQueryComplexity, .exact => some "tight sample complexity is a matched [L_R, U_R] upper/lower bracket"
  | _, .generalization, .exact => some "generalization gaps are upper/lower/universal/separation bounds"
  | _, .generalization, .nogo => some "generalization limits are minimax lower bounds"
  | _, .approximation, .universal => some "approximation error depends on both target regularity and predictor class"
  | _, _, _ => none

/-- Decidable admissibility predicate for a v2 `ClaimFormV2`. -/
def ClaimFormV2.admissible (f : ClaimFormV2) : Bool :=
  (ClaimFormV2.naReason f.setting f.observable f.modality).isNone

/-- Complete cartesian product of all `6 × 21 × 6 = 756` `ClaimFormV2` cells. -/
def allClaimFormsV2 : List ClaimFormV2 :=
  allSettingKinds.flatMap fun s =>
    allObservableV2.flatMap fun o =>
      allClaimModalities.map fun m => { setting := s, observable := o, modality := m }

/-- All admissible v2 `ClaimFormV2` cells. -/
def admissibleClaimFormsV2 : List ClaimFormV2 :=
  allClaimFormsV2.filter ClaimFormV2.admissible

/-- All inadmissible (`n/a`) v2 `ClaimFormV2` cells. -/
def inadmissibleClaimFormsV2 : List ClaimFormV2 :=
  allClaimFormsV2.filter fun f => !ClaimFormV2.admissible f

private theorem list_filter_partition_v2 {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun x => !p x).length = l.length
  | [] => rfl
  | x :: xs => by
      cases h : p x with
      | true =>
          simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          have ih := list_filter_partition_v2 p xs
          omega
      | false =>
          simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          have ih := list_filter_partition_v2 p xs
          omega

private theorem list_length_flatMap_const_v2 {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) : ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, hf x,
        list_length_flatMap_const_v2 f k hf xs]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Exact cardinality of the 4-stage observable taxonomy. -/
theorem allObservableV2_length : allObservableV2.length = 21 := rfl

/-- Exact size of the closed `SettingKind × ObservableV2 × ClaimModality` v2 product space (`756`). -/
theorem allClaimFormsV2_length : allClaimFormsV2.length = 756 := by
  have h1 : ∀ s : SettingKind,
      (allObservableV2.flatMap fun o =>
        allClaimModalities.map fun m => ({ setting := s, observable := o, modality := m } : ClaimFormV2)).length =
      126 := fun s => by
    have hm : ∀ o : ObservableV2,
        (allClaimModalities.map fun m => ({ setting := s, observable := o, modality := m } : ClaimFormV2)).length = 6 :=
      fun _ => by simp [allClaimModalities]
    rw [list_length_flatMap_const_v2 _ 6 hm]
    rfl
  unfold allClaimFormsV2
  rw [list_length_flatMap_const_v2 _ 126 h1]
  rfl

/-- Exact exhaustive partition: every cell in `allClaimFormsV2` is either admissible or `n/a`. -/
theorem claimFormsV2_partition :
    admissibleClaimFormsV2.length + inadmissibleClaimFormsV2.length = allClaimFormsV2.length := by
  unfold admissibleClaimFormsV2 inadmissibleClaimFormsV2
  exact list_filter_partition_v2 ClaimFormV2.admissible allClaimFormsV2

/-- Every inadmissible v2 cell carries an explicit mathematical justification (`naReason`). -/
theorem inadmissibleV2_has_reason :
    inadmissibleClaimFormsV2.all (fun f => (ClaimFormV2.naReason f.setting f.observable f.modality).isSome) = true := by
  rw [List.all_eq_true]
  intro f hf
  simp only [inadmissibleClaimFormsV2, List.mem_filter, ClaimFormV2.admissible] at hf
  cases h : ClaimFormV2.naReason f.setting f.observable f.modality with
  | none => simp [h] at hf
  | some _ => rfl

/-- Every one of the 4 lifecycle stages is inhabited by an admissible claim form. -/
theorem every_stage_has_admissible_form (st : LifecycleStage) :
    ∃ f : ClaimFormV2, f.observable.stage = st ∧ f.admissible = true := by
  cases st with
  | worldData =>
      exact ⟨{ setting := .fixedSample, observable := .identifiability, modality := .exact }, rfl, rfl⟩
  | networkLandscape =>
      exact ⟨{ setting := .fixedSample, observable := .approximation, modality := .upper }, rfl, rfl⟩
  | trainingRepresentation =>
      exact ⟨{ setting := .fixedSample, observable := .optimization, modality := .upper }, rfl, rfl⟩
  | inferenceDeployment =>
      exact ⟨{ setting := .fixedSample, observable := .populationRisk, modality := .upper }, rfl, rfl⟩

/-- Every one of the 5 claim operators is realized by at least one `ObservableV2`. -/
theorem every_operator_has_observable (op : ClaimOperator) :
    ∃ o : ObservableV2, o.primaryOperator = op := by
  cases op with
  | valueBound => exact ⟨.populationRisk, rfl⟩
  | limitEndpoint => exact ⟨.implicitBias, rfl⟩
  | sensitivityShift => exact ⟨.representation, rfl⟩
  | pairedSeparation => exact ⟨.resourceTradeoff, rfl⟩
  | testabilityNoGo => exact ⟨.identifiability, rfl⟩

end OpenTheory.Generative

