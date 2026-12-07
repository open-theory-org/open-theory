/-!
# Problem-Family, Lifecycle & Claim-Form Taxonomy (`Problems/Taxonomy.lean`)

Pure `Init`-only algebraic taxonomy for Layer 4 (`formal/core/Problems/`) organizing OpenTheory's
problem space and theorem families along orthogonal axes:

1. **9 Problem Families (`ProblemFamily`)**: `identifiability`, `approximation`, `landscape`,
   `optimization`, `representation`, `generalization`, `robustness`, `limits`, `bridge`.
2. **4 Lifecycle Stages (`LifecycleStage`)**: `worldData`, `networkLandscape`,
   `trainingRepresentation`, `inferenceDeployment`.
3. **21 Observables (`Observable`)**: total surjective projections onto both `ProblemFamily` and
   `LifecycleStage`, plus primary `ClaimOperator`.
4. **7 Setting Kinds (`SettingKind`)**: `batch`, `stream`, `randomSize`, `adaptiveInteractive`,
   `adversarialOnline`, `generative`, `oracleQuery` (`S2-GAP-7`).
5. **5 Claim Operators (`ClaimOperator`)**, **6 Quantifiers (`Quantifier`)**, and
   **6 Modalities (`Modality`)**.
6. **Closed Claim-Form Space (`ClaimForm = SettingKind × Observable × Modality`)**:
   `7 × 21 × 6 = 882` cells with a kernel-proved exhaustive partition into
   `admissibleClaimForms` and `inadmissibleClaimForms`, where every `n/a` cell carries an
   explicit mathematical justification (`ClaimForm.naReason`).

Design invariants:
- Imports ONLY Lean `Init` (zero Mathlib, zero `MetaM`, zero `unsafe`/`partial`/`native_decide`,
  zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`).
- Descriptive taxonomy only: never constrains or restricts the formal Lean theorem space.
-/

namespace OpenTheory.Problems

/-- The 9 Problem Families organizing `formal/core/Theorems/`. -/
inductive ProblemFamily where
  | identifiability
  | approximation
  | landscape
  | optimization
  | representation
  | generalization
  | robustness
  | limits
  | bridge
  deriving DecidableEq, Repr

/-- The 4 lifecycle stages of a deep-learning system. -/
inductive LifecycleStage where
  | worldData
  | networkLandscape
  | trainingRepresentation
  | inferenceDeployment
  deriving DecidableEq, Repr

/-- The 21 lifecycle-complete observables across all 4 lifecycle stages. -/
inductive Observable where
  -- Stage 1: World & Data (2)
  | identifiability
  | bridgeTestability
  -- Stage 2: Static Network & Landscape (3)
  | approximation
  | landscapeGeometry
  | resourceTradeoff
  -- Stage 3: Training & Inner Representation (6)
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

/-- The 7 interaction / data-access setting kinds (`S2-GAP-7`: includes `oracleQuery`). -/
inductive SettingKind where
  | batch
  | stream
  | randomSize
  | adaptiveInteractive
  | adversarialOnline
  | generative
  | oracleQuery
  deriving DecidableEq, Repr

/-- The 5 orthogonal claim operators acting on derived observables. -/
inductive ClaimOperator where
  | valueBound
  | limitEndpoint
  | sensitivityShift
  | pairedSeparation
  | testabilityNoGo
  deriving DecidableEq, Repr

/-- The 6 semantic quantifiers governing guarantee strength (`∀ ⪰ ℙ ⪰ 𝔼`, limits, minimax, `∃`). -/
inductive Quantifier where
  | deterministic
  | highProb
  | expectation
  | asymptotic
  | minimax
  | existential
  deriving DecidableEq, Repr

/-- The 6 claim modalities, each with monotone transfer semantics across assumption regions. -/
inductive Modality where
  | upper
  | lower
  | exact
  | universal
  | separation
  | nogo
  deriving DecidableEq, Repr

/-- A single cell of the closed algebraic claim-form space `SettingKind × Observable × Modality`. -/
structure ClaimForm where
  setting : SettingKind
  observable : Observable
  modality : Modality
  deriving DecidableEq, Repr

/-- Typed signature classifying a formal guarantee along observable, operator, quantifier, and
modality (shared with `Problems.Guarantees` and `Problems.Dominance`). -/
structure GuaranteeSignature where
  observable : Observable
  operator : ClaimOperator
  quantifier : Quantifier
  modality : Modality
  deriving DecidableEq, Repr

/-! ### Canonical Keys, Labels & Projections -/

def ProblemFamily.toKey : ProblemFamily → String
  | .identifiability => "identifiability"
  | .approximation => "approximation"
  | .landscape => "landscape"
  | .optimization => "optimization"
  | .representation => "representation"
  | .generalization => "generalization"
  | .robustness => "robustness"
  | .limits => "limits"
  | .bridge => "bridge"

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

def Observable.toKey : Observable → String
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

def SettingKind.toKey : SettingKind → String
  | .batch => "batch"
  | .stream => "stream"
  | .randomSize => "random-size"
  | .adaptiveInteractive => "adaptive-interactive"
  | .adversarialOnline => "adversarial-online"
  | .generative => "generative"
  | .oracleQuery => "oracle-query"

def ClaimOperator.toKey : ClaimOperator → String
  | .valueBound => "value-bound"
  | .limitEndpoint => "limit-endpoint"
  | .sensitivityShift => "sensitivity-shift"
  | .pairedSeparation => "paired-separation"
  | .testabilityNoGo => "testability-nogo"

def Quantifier.toKey : Quantifier → String
  | .deterministic => "deterministic"
  | .highProb => "high-prob"
  | .expectation => "expectation"
  | .asymptotic => "asymptotic"
  | .minimax => "minimax"
  | .existential => "existential"

def Modality.toKey : Modality → String
  | .upper => "upper"
  | .lower => "lower"
  | .exact => "exact"
  | .universal => "universal"
  | .separation => "separation"
  | .nogo => "nogo"

def ClaimForm.id (f : ClaimForm) : String :=
  s!"{f.setting.toKey}:{f.observable.toKey}:{f.modality.toKey}"

/-- Canonical total surjective map from the 21 observables to the 9 Problem Families. -/
def Observable.family : Observable → ProblemFamily
  | .identifiability => .identifiability
  | .approximation | .resourceTradeoff => .approximation
  | .landscapeGeometry => .landscape
  | .optimization | .implicitBias | .trajectorySharpness => .optimization
  | .representation | .circuitStructure | .adaptationForgetting => .representation
  | .generalization | .populationRisk | .calibration
  | .inferenceHorizon | .distributionDiscrepancy | .regret => .generalization
  | .stabilityOrPrivacy | .memorizationLeakage | .perturbationRobustness => .robustness
  | .sampleOrQueryComplexity => .limits
  | .bridgeTestability => .bridge

/-- Canonical total surjective map from the 21 observables to the 4 lifecycle stages. -/
def Observable.stage : Observable → LifecycleStage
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

/-- Canonical primary claim operator of each observable. -/
def Observable.primaryOperator : Observable → ClaimOperator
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

/-- Whether an `Observable` is a quantitative scalar metric eligible for `[L_R, U_R]` brackets. -/
def Observable.isQuantitative : Observable → Bool
  | .identifiability => false
  | .bridgeTestability => false
  | _ => true

/-! ### Complete Enumerations -/

def allProblemFamilies : List ProblemFamily :=
  [ .identifiability, .approximation, .landscape, .optimization, .representation,
    .generalization, .robustness, .limits, .bridge ]

def allLifecycleStages : List LifecycleStage :=
  [ .worldData, .networkLandscape, .trainingRepresentation, .inferenceDeployment ]

def allObservables : List Observable :=
  [ .identifiability, .bridgeTestability,
    .approximation, .landscapeGeometry, .resourceTradeoff,
    .optimization, .implicitBias, .trajectorySharpness,
    .representation, .circuitStructure, .adaptationForgetting,
    .generalization, .populationRisk, .sampleOrQueryComplexity,
    .calibration, .inferenceHorizon, .stabilityOrPrivacy,
    .memorizationLeakage, .perturbationRobustness, .distributionDiscrepancy, .regret ]

def allSettingKinds : List SettingKind :=
  [ .batch, .stream, .randomSize, .adaptiveInteractive,
    .adversarialOnline, .generative, .oracleQuery ]

def allClaimOperators : List ClaimOperator :=
  [ .valueBound, .limitEndpoint, .sensitivityShift, .pairedSeparation, .testabilityNoGo ]

def allQuantifiers : List Quantifier :=
  [ .deterministic, .highProb, .expectation, .asymptotic, .minimax, .existential ]

def allModalities : List Modality :=
  [ .upper, .lower, .exact, .universal, .separation, .nogo ]

/-! ### Explicit Admissibility vs. `n/a` Partition -/

/-- Explicit mathematical exclusion relation (`some reason` when `n/a`, `none` when admissible).
Every `n/a` cell in the closed `7 × 21 × 6 = 882` grid carries a non-empty justification here. -/
def ClaimForm.naReason (s : SettingKind) (o : Observable) (m : Modality) : Option String :=
  match s, o, m with
  -- Setting-level exclusions
  | .batch, .regret, _ =>
      some "regret requires sequential stream, adaptive interactive, or adversarial online feedback"
  | .randomSize, .regret, _ =>
      some "regret requires sequential stream, adaptive interactive, or adversarial online feedback"
  | .generative, .regret, _ =>
      some "generative distribution modeling measures discrepancy or likelihood, not online regret"
  | .oracleQuery, .regret, _ =>
      some "statistical query oracles measure query complexity rather than online prediction regret"
  | .adaptiveInteractive, .distributionDiscrepancy, _ =>
      some "generative distribution discrepancy is defined on non-adaptive data laws"
  | .adversarialOnline, .distributionDiscrepancy, _ =>
      some "adversarial online settings are distribution-free without a reference data law"
  | .oracleQuery, .distributionDiscrepancy, _ =>
      some "statistical query oracles expose tolerance-bounded expectations rather than sample laws"
  | .adversarialOnline, .bridgeTestability, _ =>
      some "bridge testability tests stochastic world-axis assumptions absent in adversarial online settings"
  | .adversarialOnline, .memorizationLeakage, _ =>
      some "memorization/extraction applies to stochastic training datasets, not distribution-free adversarial sequences"
  | .oracleQuery, .memorizationLeakage, _ =>
      some "statistical query oracles expose only population expectations, not individual training records"
  | .oracleQuery, .calibration, _ =>
      some "calibration evaluates probabilistic input-output predictors rather than SQ/CSQ query protocols"
  | .oracleQuery, .perturbationRobustness, _ =>
      some "input perturbation robustness evaluates predictors on perturbed inputs rather than SQ/CSQ query protocols"
  -- Observable × Modality structural exclusions
  | _, .identifiability, .upper =>
      some "identifiability is structural (exact/universal/nogo), not an upper rate"
  | _, .identifiability, .lower =>
      some "identifiability is structural (exact/universal/nogo), not a lower rate"
  | _, .identifiability, .separation =>
      some "identifiability is per-setting rather than a class separation"
  | _, .bridgeTestability, .exact =>
      some "bridge testability classifies tester upper/lower bounds and no-go limits"
  | _, .bridgeTestability, .universal =>
      some "bridge testability depends on the access model and alternative"
  | _, .bridgeTestability, .separation =>
      some "bridge testability separates hypothesis from alternative via upper/lower/nogo"
  | _, .regret, .universal =>
      some "regret bounds depend on the comparator class and feedback horizon"
  | _, .regret, .exact =>
      some "regret is characterized by upper/lower bounds and minimax limits"
  | _, .representation, .nogo =>
      some "representation motion is quantitative (upper/lower/exact/separation)"
  | _, .representation, .universal =>
      some "representation displacement depends on parameterization and init scale"
  | _, .circuitStructure, .universal =>
      some "circuit/subnetwork specialization depends on architecture and task"
  | _, .trajectorySharpness, .separation =>
      some "trajectory sharpness is a per-optimizer-step stability property"
  | _, .implicitBias, .upper =>
      some "implicit bias characterizes an exact limit/endpoint, separation, or no-go"
  | _, .implicitBias, .lower =>
      some "implicit bias characterizes an exact limit/endpoint, separation, or no-go"
  | _, .landscapeGeometry, .universal =>
      some "loss-landscape geometry depends explicitly on architecture and data"
  | _, .resourceTradeoff, .universal =>
      some "resource frontiers depend explicitly on the budget model"
  | _, .resourceTradeoff, .nogo =>
      some "resource impossibilities are expressed as lower bounds or separations"
  | _, .adaptationForgetting, .universal =>
      some "adaptation/forgetting depends on source-target shift and adapter rank"
  | _, .calibration, .separation =>
      some "calibration is evaluated per predictor via upper/lower/exact/universal bounds"
  | _, .calibration, .nogo =>
      some "calibration limits are expressed as lower bounds"
  | _, .inferenceHorizon, .universal =>
      some "rollout/length horizon behavior depends on architecture and context budget"
  | _, .stabilityOrPrivacy, .separation =>
      some "stability/privacy are per-procedure bounds rather than class separations"
  | _, .memorizationLeakage, .universal =>
      some "memorization/extraction depends on sample size and model capacity"
  | _, .perturbationRobustness, .separation =>
      some "perturbation robustness is per-model/architecture rather than a class separation"
  | _, .distributionDiscrepancy, .universal =>
      some "distribution discrepancy depends on the reference and generator laws"
  | _, .distributionDiscrepancy, .separation =>
      some "generative discrepancy is measured by upper/lower/exact bounds"
  | _, .sampleOrQueryComplexity, .universal =>
      some "sample/query complexity depends on target family complexity"
  | _, .sampleOrQueryComplexity, .exact =>
      some "tight sample/query complexity is a matched [L_R, U_R] upper/lower bracket"
  | _, .generalization, .exact =>
      some "generalization gaps are upper/lower/universal/separation bounds"
  | _, .generalization, .nogo =>
      some "generalization limits are minimax lower bounds"
  | _, .approximation, .universal =>
      some "approximation error depends on both target regularity and predictor class"
  | _, _, _ => none

/-- Decidable admissibility predicate for a `ClaimForm`. -/
def ClaimForm.admissible (f : ClaimForm) : Bool :=
  (ClaimForm.naReason f.setting f.observable f.modality).isNone

/-- Complete cartesian product of all `7 × 21 × 6 = 882` `ClaimForm` cells. -/
def allClaimForms : List ClaimForm :=
  allSettingKinds.flatMap fun s =>
    allObservables.flatMap fun o =>
      allModalities.map fun m => { setting := s, observable := o, modality := m }

/-- All admissible `ClaimForm` cells. -/
def admissibleClaimForms : List ClaimForm :=
  allClaimForms.filter ClaimForm.admissible

/-- All inadmissible (`n/a`) `ClaimForm` cells with explicit mathematical justifications. -/
def inadmissibleClaimForms : List ClaimForm :=
  allClaimForms.filter fun f => !ClaimForm.admissible f

/-! ### Kernel-Proved Cardinality, Surjectivity & Partition Theorems -/

theorem allProblemFamilies_length : allProblemFamilies.length = 9 := rfl
theorem allLifecycleStages_length : allLifecycleStages.length = 4 := rfl
theorem allObservables_length : allObservables.length = 21 := rfl
theorem allSettingKinds_length : allSettingKinds.length = 7 := rfl
theorem allClaimOperators_length : allClaimOperators.length = 5 := rfl
theorem allQuantifiers_length : allQuantifiers.length = 6 := rfl
theorem allModalities_length : allModalities.length = 6 := rfl

theorem mem_allProblemFamilies (f : ProblemFamily) : f ∈ allProblemFamilies := by
  cases f <;> decide

theorem mem_allLifecycleStages (st : LifecycleStage) : st ∈ allLifecycleStages := by
  cases st <;> decide

theorem mem_allObservables (o : Observable) : o ∈ allObservables := by
  cases o <;> decide

theorem mem_allSettingKinds (s : SettingKind) : s ∈ allSettingKinds := by
  cases s <;> decide

theorem mem_allClaimOperators (op : ClaimOperator) : op ∈ allClaimOperators := by
  cases op <;> decide

theorem mem_allQuantifiers (q : Quantifier) : q ∈ allQuantifiers := by
  cases q <;> decide

theorem mem_allModalities (m : Modality) : m ∈ allModalities := by
  cases m <;> decide

/-- Every `ClaimForm` appears in `allClaimForms`. -/
theorem mem_allClaimForms (f : ClaimForm) : f ∈ allClaimForms := by
  cases f with
  | mk s o m =>
    unfold allClaimForms
    rw [List.mem_flatMap]
    refine ⟨s, mem_allSettingKinds s, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨o, mem_allObservables o, ?_⟩
    rw [List.mem_map]
    exact ⟨m, mem_allModalities m, rfl⟩

/-- `Observable.family` is surjective onto all 9 `ProblemFamily` values. -/
theorem Observable.family_surjective :
    ∀ f : ProblemFamily, ∃ o : Observable, o.family = f := by
  intro f
  cases f with
  | identifiability => exact ⟨.identifiability, rfl⟩
  | approximation => exact ⟨.approximation, rfl⟩
  | landscape => exact ⟨.landscapeGeometry, rfl⟩
  | optimization => exact ⟨.optimization, rfl⟩
  | representation => exact ⟨.representation, rfl⟩
  | generalization => exact ⟨.generalization, rfl⟩
  | robustness => exact ⟨.stabilityOrPrivacy, rfl⟩
  | limits => exact ⟨.sampleOrQueryComplexity, rfl⟩
  | bridge => exact ⟨.bridgeTestability, rfl⟩

/-- `Observable.stage` is surjective onto all 4 `LifecycleStage` values. -/
theorem Observable.stage_surjective :
    ∀ st : LifecycleStage, ∃ o : Observable, o.stage = st := by
  intro st
  cases st with
  | worldData => exact ⟨.identifiability, rfl⟩
  | networkLandscape => exact ⟨.approximation, rfl⟩
  | trainingRepresentation => exact ⟨.optimization, rfl⟩
  | inferenceDeployment => exact ⟨.generalization, rfl⟩

/-- `Observable.primaryOperator` is surjective onto all 5 `ClaimOperator` values. -/
theorem Observable.primaryOperator_surjective :
    ∀ op : ClaimOperator, ∃ o : Observable, o.primaryOperator = op := by
  intro op
  cases op with
  | valueBound => exact ⟨.populationRisk, rfl⟩
  | limitEndpoint => exact ⟨.implicitBias, rfl⟩
  | sensitivityShift => exact ⟨.representation, rfl⟩
  | pairedSeparation => exact ⟨.resourceTradeoff, rfl⟩
  | testabilityNoGo => exact ⟨.identifiability, rfl⟩

private theorem list_filter_partition {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x with
    | true =>
      simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega
    | false =>
      simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega

private theorem list_length_flatMap_const {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) (l : List α) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hf x, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Exact size of the closed `SettingKind × Observable × Modality` product space (`7 × 21 × 6 = 882`). -/
theorem allClaimForms_length : allClaimForms.length = 882 := by
  have h1 : ∀ s : SettingKind,
      (allObservables.flatMap fun o =>
        allModalities.map fun m => ({ setting := s, observable := o, modality := m } : ClaimForm)).length =
      126 := fun s => by
    have hm : ∀ o : Observable,
        (allModalities.map fun m => ({ setting := s, observable := o, modality := m } : ClaimForm)).length = 6 :=
      fun _ => by simp [allModalities]
    rw [list_length_flatMap_const _ 6 hm]
    rfl
  unfold allClaimForms
  rw [list_length_flatMap_const _ 126 h1]
  rfl

/-- Exact exhaustive partition: every cell in `allClaimForms` is either admissible or `n/a`. -/
theorem claimForms_partition_total :
    admissibleClaimForms.length + inadmissibleClaimForms.length = allClaimForms.length := by
  unfold admissibleClaimForms inadmissibleClaimForms
  exact list_filter_partition ClaimForm.admissible allClaimForms

/-- Exact numeric partition identity (`admissible + inadmissible = 882`). -/
theorem claimForms_partition :
    admissibleClaimForms.length + inadmissibleClaimForms.length = 882 := by
  rw [claimForms_partition_total, allClaimForms_length]

/-- Every `ClaimForm` lies in exactly one of `admissibleClaimForms` or `inadmissibleClaimForms`. -/
theorem mem_admissible_or_inadmissible (f : ClaimForm) :
    (f ∈ admissibleClaimForms ∧ f ∉ inadmissibleClaimForms) ∨
    (f ∉ admissibleClaimForms ∧ f ∈ inadmissibleClaimForms) := by
  have hmem : f ∈ allClaimForms := mem_allClaimForms f
  cases hadm : f.admissible with
  | true =>
    left
    refine ⟨?_, ?_⟩
    · exact List.mem_filter.mpr ⟨hmem, hadm⟩
    · intro hbad
      have := (List.mem_filter.mp hbad).2
      simp [hadm] at this
  | false =>
    right
    refine ⟨?_, ?_⟩
    · intro hbad
      have := (List.mem_filter.mp hbad).2
      simp [hadm] at this
    · exact List.mem_filter.mpr ⟨hmem, by simp [hadm]⟩

/-- Every inadmissible cell carries an explicit mathematical justification (`naReason`). -/
theorem inadmissible_has_reason :
    inadmissibleClaimForms.all
      (fun f => (ClaimForm.naReason f.setting f.observable f.modality).isSome) = true := by
  rw [List.all_eq_true]
  intro f hf
  simp only [inadmissibleClaimForms, List.mem_filter, ClaimForm.admissible] at hf
  cases h : ClaimForm.naReason f.setting f.observable f.modality with
  | none => simp [h] at hf
  | some _ => rfl

/-- Every `n/a` reason returned by `ClaimForm.naReason` is a non-empty explanation string. -/
theorem naReason_nonempty (s : SettingKind) (o : Observable) (m : Modality) (r : String)
    (h : ClaimForm.naReason s o m = some r) : r ≠ "" := by
  unfold ClaimForm.naReason at h
  split at h <;> first | contradiction | (injection h with hr; subst hr; decide)

/-- Every inadmissible `ClaimForm` carries a non-empty explicit justification string. -/
theorem inadmissible_reason_nonempty (f : ClaimForm) (hf : f ∈ inadmissibleClaimForms) :
    ∃ r : String, ClaimForm.naReason f.setting f.observable f.modality = some r ∧ r ≠ "" := by
  simp only [inadmissibleClaimForms, List.mem_filter, ClaimForm.admissible] at hf
  cases h : ClaimForm.naReason f.setting f.observable f.modality with
  | none => simp [h] at hf
  | some r => exact ⟨r, rfl, naReason_nonempty f.setting f.observable f.modality r h⟩

/-- Every one of the 9 `ProblemFamily` values is inhabited by an admissible claim form. -/
theorem every_family_has_admissible_form (pf : ProblemFamily) :
    ∃ f : ClaimForm, f.observable.family = pf ∧ f.admissible = true := by
  cases pf with
  | identifiability =>
      exact ⟨{ setting := .batch, observable := .identifiability, modality := .exact }, rfl, rfl⟩
  | approximation =>
      exact ⟨{ setting := .batch, observable := .approximation, modality := .upper }, rfl, rfl⟩
  | landscape =>
      exact ⟨{ setting := .batch, observable := .landscapeGeometry, modality := .upper }, rfl, rfl⟩
  | optimization =>
      exact ⟨{ setting := .batch, observable := .optimization, modality := .upper }, rfl, rfl⟩
  | representation =>
      exact ⟨{ setting := .batch, observable := .representation, modality := .upper }, rfl, rfl⟩
  | generalization =>
      exact ⟨{ setting := .batch, observable := .populationRisk, modality := .upper }, rfl, rfl⟩
  | robustness =>
      exact ⟨{ setting := .batch, observable := .stabilityOrPrivacy, modality := .upper }, rfl, rfl⟩
  | limits =>
      exact ⟨{ setting := .batch, observable := .sampleOrQueryComplexity, modality := .lower }, rfl, rfl⟩
  | bridge =>
      exact ⟨{ setting := .batch, observable := .bridgeTestability, modality := .upper }, rfl, rfl⟩

/-- Every one of the 4 `LifecycleStage` values is inhabited by an admissible claim form. -/
theorem every_stage_has_admissible_form (st : LifecycleStage) :
    ∃ f : ClaimForm, f.observable.stage = st ∧ f.admissible = true := by
  cases st with
  | worldData =>
      exact ⟨{ setting := .batch, observable := .identifiability, modality := .exact }, rfl, rfl⟩
  | networkLandscape =>
      exact ⟨{ setting := .batch, observable := .approximation, modality := .upper }, rfl, rfl⟩
  | trainingRepresentation =>
      exact ⟨{ setting := .batch, observable := .optimization, modality := .upper }, rfl, rfl⟩
  | inferenceDeployment =>
      exact ⟨{ setting := .batch, observable := .populationRisk, modality := .upper }, rfl, rfl⟩

/-- Every one of the 7 `SettingKind` values is inhabited by an admissible claim form. -/
theorem every_setting_has_admissible_form (sk : SettingKind) :
    ∃ f : ClaimForm, f.setting = sk ∧ f.admissible = true := by
  cases sk with
  | batch =>
      exact ⟨{ setting := .batch, observable := .populationRisk, modality := .upper }, rfl, rfl⟩
  | stream =>
      exact ⟨{ setting := .stream, observable := .regret, modality := .upper }, rfl, rfl⟩
  | randomSize =>
      exact ⟨{ setting := .randomSize, observable := .populationRisk, modality := .upper }, rfl, rfl⟩
  | adaptiveInteractive =>
      exact ⟨{ setting := .adaptiveInteractive, observable := .regret, modality := .upper }, rfl, rfl⟩
  | adversarialOnline =>
      exact ⟨{ setting := .adversarialOnline, observable := .regret, modality := .upper }, rfl, rfl⟩
  | generative =>
      exact ⟨{ setting := .generative, observable := .distributionDiscrepancy, modality := .upper }, rfl, rfl⟩
  | oracleQuery =>
      exact ⟨{ setting := .oracleQuery, observable := .sampleOrQueryComplexity, modality := .lower }, rfl, rfl⟩

/-- Every one of the 6 `Modality` values is inhabited by an admissible claim form. -/
theorem every_modality_has_admissible_form (m : Modality) :
    ∃ f : ClaimForm, f.modality = m ∧ f.admissible = true := by
  cases m with
  | upper =>
      exact ⟨{ setting := .batch, observable := .populationRisk, modality := .upper }, rfl, rfl⟩
  | lower =>
      exact ⟨{ setting := .batch, observable := .sampleOrQueryComplexity, modality := .lower }, rfl, rfl⟩
  | exact =>
      exact ⟨{ setting := .batch, observable := .identifiability, modality := .exact }, rfl, rfl⟩
  | universal =>
      exact ⟨{ setting := .batch, observable := .generalization, modality := .universal }, rfl, rfl⟩
  | separation =>
      exact ⟨{ setting := .batch, observable := .approximation, modality := .separation }, rfl, rfl⟩
  | nogo =>
      exact ⟨{ setting := .batch, observable := .bridgeTestability, modality := .nogo }, rfl, rfl⟩

end OpenTheory.Problems
