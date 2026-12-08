# Mathematical Approach & Ground-Up Architecture

This document defines the **from-first-principles mathematical architecture** of OpenTheory: how learning problems, compositional grammars, the 4-tier derived observable tower, the semantic claim algebra, kernel-checked dominance, and the four open-problem frontiers fit together strictly from the ground up, and the invariants that prevent structural drift.

For the full system architecture see [../ARCHITECTURE.md](../ARCHITECTURE.md). For repository layout see [repository.md](repository.md). For the Atlas / Specs / Catalog governance boundary see [../proposals/systematic-atlas-and-specs.md](../proposals/systematic-atlas-and-specs.md).

---

## 1. The Pure 6-Layer Ground-Up Stack

Every directory in `formal/core/` owns **exactly one** mathematical layer, respecting the strict 6-layer bottom-up Lean import DAG (`Foundations → Objects → Assumptions → Problems → Theorems → Atlas`, enforced by `tests/regression/check_layers.py` together with 100% transitive reachability from `formal/OpenTheory.lean`):

```text
Layer 1 · Foundations   [formal/core/Foundations/]   Pure math: probability, linear algebra, ODE, optimization, analysis, geometry, measure theory
    ↓
Layer 2 · Objects       [formal/core/Objects/]       6 canonical objects + compositional grammars + 4-tier Derived tower + [0,1]-normalized Metrics
    ↓
Layer 3 · Assumptions   [formal/core/Assumptions/]   Assumption Lattice (Region, Holds, Witnessed, Near, MetricRegularity), world/learner/joint & instances
    ↓
Layer 4 · Problems      [formal/core/Problems/]      Semantic claim algebra (Taxonomy), Guarantees, kernel Dominance & zero-sorry OpenClaim, BridgeContract
    ↓
Layer 5 · Theorems      [formal/core/Theorems/]      9 Problem Families, Witnesses, Pluggable Task Instances, and unified Pareto Frontiers
    ↓
Layer 6 · Atlas         [formal/core/Atlas/]         Pure computable Schema + compile-time Registry → `lake exe certify_atlas` → 3-zoom `atlas/`
```

Certificate verification runtime (`Checks`, `Exact`, `QuantizedMLP`, `Properties`, `Scopes`, `Specs`), `specs/`, and `catalog/` live in the companion repository `open-theory-verifier`.

---

## 2. Explicit Structure & Zero Junk-Value Hiding

OpenTheory formalizes learning theory directly in **Lean 4 + Mathlib** (`v4.35.0`) using **strictly the three standard axioms** (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, zero `native_decide`, and zero `unsafe`/`partial`/`@[implemented_by]`/`@[extern]` inside `formal/core/`.

- **Zero silent structure injection:** Base types (`X`, `Y`, `O`, `Θ`, `U`) carry no topology, metric, $\sigma$-algebra, Borel compatibility, `Nonempty`, differentiability, or computational cost semantics unless explicitly introduced as hypotheses or typeclass instances.
- **Zero junk-value hiding:** Because Mathlib assigns `0` to Bochner integrals of non-measurable or unintegrable functions, `Objects.Setup.WellPosed` and extended-real `Objects.Derived.ennRisk` (in $[0, \infty]$) keep joint measurability and probability-measure assumptions explicit.
- **Normalized metrics only:** `Objects.Metrics.tvDist` reuses `[0, 1]`-normalized total variation (never raw `[0, 2]` `etvDist`), and `Objects.Metrics.kernelTaskDist` generalizes deterministic `taskDist` unconditionally to noisy Markov kernels.

---

## 3. The Six Axes: Two Distinct Mathematical Forms

A concrete learning problem is a point `s : Objects.Setup X Y O Θ U T D` across six orthogonal axes (plus cross-axis predicates in `Assumptions/Joint.lean`). Crucially, **constructed neural components** use **closed compositional grammars**, whereas **ambient world laws and target tasks** use **open Mathlib types with parametric generators**.

### 3.1 Constructed Axes — Closed Compositional Grammars (`Atom + Combinator ──eval──▶ Semantics`)

An opaque function `model : Θ → X → O` or opaque transition kernel hides depth, attention, skip connections, weight decay, and initialization scaling inside a black box. For the three engineered learner axes, OpenTheory uses closed compositional grammars in `formal/core/Objects/`:

| Axis | Lean Grammar | Atoms | Combinators / Structure | Structural Induction Payoff |
| --- | --- | --- | --- | --- |
| **Architecture** (`θ ↦ f_θ`) | `Objects/Architecture/` (`Syntax`, `Ops`, `Atom`, `Sequence`, `Recurrent`, `StateSpace`, `Attention`, `Transformer`, `Graph`, `Cut`, `EuclideanPack`) | TorchLean ops (`linear`, `conv`, `selfAttention`, `crossAttention`, `ssmStep`, `gruCell`, `lstmCell`, `layerNorm`, activations, pooling) | Cartesian monoidal combinators (`seq`, `par`, `id`, `copy`, `drop`, `swap`) + parameter reindexing (`reparam` → weight tying) + unrolled recurrence (`scan`) → derived `residual`, `stack`, `tie`, plus `ArchCut` for circuit/head ablations | Prove continuity, `PiecewiseAffine`, `PositivelyHomogeneous`, `InputLipschitz`, `DepthLE`, `CostVector` (`activeFlops`), and smooth/Clarke calculus *once per atom and combinator*. |
| **Optimizer** ($\mathcal{A}$) | `Objects/Optimizer/Algorithm.lean`, `Objects/Optimizer/Spec.lean` | Unified time-domain `Algorithm T D U Θ` (discrete `T = ℕ`, deterministic flow `T = ℝ≥0`, stochastic Markov flow) + TorchLean updates (`GD`, `SGD`, `Momentum`, `Adam`, `AdamW`, `RMSProp`, `AdaGrad`, `Muon`, `GaLore`, `GradientFlow`) | `OptimizerSpec`, `ABCParam` (NTK / μP / mean-field scaling), `PackMask` (frozen/LoRA masks), operational `StoppingRule` / `hitTime` / `stoppedParamLaw` | Connects concrete NN training recipes directly to both discrete and continuous-time dynamics and stopping-time theorems. |
| **Objective** ($\mathcal{L}$) | `Objects/Objective/LossAtom.lean`, `Objects/Objective/Combinators.lean` | TorchLean NN losses (`MSE`, `MAE`, `Huber`, `CrossEntropy`, `CrossEntropyLogits`, `BinaryCrossEntropy`, `Hinge`, `CosineSimilarity`, `Poisson`, `LogCosh`) + `ZeroOne`, `LogLoss` | `ObjectiveExpr` combinators (`expected`/`empirical`, `addReg`, `variationalELBO`, `scoreMatch`, `contrastiveInfoNCE`, `worstGroup` DRO, `saddle` minimax) and `DecoupledObjective` | Proves nonnegativity, boundedness, convexity, smoothness, and calibration structurally. |

### 3.2 Ambient World Axes — Open Mathlib Types + Parametric Generators

- **Population ($P_X$) & Task ($\kappa : X \rightsquigarrow Y$):** Open Mathlib `Measure`s and `Kernel`s. By disintegration (`Assumptions/World/Canonical.lean`), any finite joint law on $X \times Y$ (with $Y$ standard Borel) factors cleanly as $P_X \otimes_m \kappa$, covering supervised learning, conditional generation, and unconditional generation ($X = \mathrm{Unit}$). Task assumptions in `Assumptions/World/Task.lean` build on **4 Mathlib-parametric generators**: morphisms `IsHom F f`, quotients `Respects s f`, sparse dictionaries `Sparse R D k f`, and hierarchical composition `ComposedOf P Q f`, plus regularity and noise kernels.
- **Protocol / Sampling ($\mathcal{P}$):** `Objects/Protocol.lean` and `Objects/Setup.lean` unify `BatchSampling`, `StreamSampling` (Ionescu–Tulcea), `StoppedStream` / `RandomSizeSetup`, `InteractiveProtocol` / `InteractiveSetup`, `AdvOnlineSetup`, `GaussianMatrixProtocol`, `SQOracle` / `CSQOracle`, generative worlds (`Latent`, `SeqChain`, `MetaICL`, `MetricGen`, `DiffGen`, `FewShotQKV`), index-dependent `FamilySetup`, and universal combinators (`CoupledSetup`, `PairedSetup`, `AdaptSetup`).

### 3.3 Regions, Nesting vs. Composition, and Hereditary Non-Vacuity

- **Region (`Assumptions/Lattice.lean`):** Any predicate set `R : Set S`.
- **Logical Nesting vs. Structural Composition:** Logical nesting ($R_2 \subseteq R_1$) shrinks the set of setups via assumption conjunction and transfers upper/exact/universal guarantees downward (`Holds.mono`) and lower/no-go bounds upward; structural composition (`seq`, `par`, `scan`, `ComposedOf`, `addReg`, `CoupledSetup`) constructs new objects from parts and propagates properties across the construction.
- **Hereditary Non-Vacuity:** Regions carry explicit kernel-proved consistency via `Witnessed R`, `WellPosedWitnessed R`, `Inconsistent R`, and `HoldsNonvacuous R G`. Every `Problems.OpenClaim` mandates a Tier-A kernel witness `nonvacuous : Witnessed region`.

---

## 4. The 4-Tier Derived Observable Tower (`Objects/Derived.lean` & `Objects/Metrics.lean`)

We **never** add "SGD trajectory", "loss landscape", "zero-loss manifold", "Hessian", or "NTK" as extra independent axes. Once a setup `s` is fixed, every dynamical, geometric, statistical, and metric observable is computed deterministically from `s`:

```text
s : Objects.Setup X Y O Θ U T D
 │
 ├── Tier 1 · Static Landscape & Singular Geometry
 │     • ennRisk, realRisk, empirical risk, inSampleDenoisingMSE, gibbsEnnRisk, bayesPredictiveMean
 │     • Zero-loss variety, clarkeSubdiff, ntkGram, IsRLCT, freeEnergy
 │
 ├── Tier 2 · Optimizer Trajectory & Internal Representation
 │     • Discrete/continuous state & parameter laws, StoppingRule / hitTime
 │     • tangentLinearizedPredictor, feature displacement across ArchCut, sharpness trajectories
 │
 ├── Tier 3 · Inference, Statistical & Deployment Observables
 │     • Generalization gap, excess risk, empRademacher, dudleyIntegral, cumRegret
 │     • advRisk, certifiedRadius, SafetyProbe, calibration
 │
 └── Tier 4 · Normalized Probability & Shift Metrics (Objects/Metrics.lean)
       • [0, 1]-normalized tvDist, taskDist, noisy kernelTaskDist, ipmDist,
         wasserstein1, wasserstein2, klDiv (with tensorization), datasetTV
```

Supporting geometric/algebraic invariants (such as layer balancedness or Hironaka charts) live cleanly as `supporting-lemma`s in Zoom 3 (`atlas/formal-index.json`), while headline results wrap directly into `Problems.TheoremFamily` on the same Assumption Lattice.

---

## 5. Semantic Claim Algebra, Kernel Dominance & Four Open Frontiers

### 5.1 Claim Algebra (`formal/core/Problems/Taxonomy.lean`)

Every formal claim is typed by `GuaranteeSignature`:

$$\text{GuaranteeSignature} \;=\; \underbrace{\text{Observable}}_{21\text{ across }4\text{ stages}} \;\times\; \underbrace{\text{ClaimOperator}}_{5\text{ operators}} \;\times\; \underbrace{\text{Quantifier}}_{6\text{ quantifiers}} \;\times\; \underbrace{\text{Modality}}_{6\text{ modalities}}$$

The **5 Claim Operators** are `valueBound`, `limitEndpoint`, `sensitivityShift`, `pairedSeparation`, and `testabilityNoGo`. The **21 Observables** project surjectively onto both the **4 Lifecycle Stages** (`worldData`, `networkLandscape`, `trainingRepresentation`, `inferenceDeployment`) and the **9 Problem Families** (`identifiability`, `approximation`, `landscape`, `optimization`, `representation`, `generalization`, `robustness`, `limits`, `bridge`). Across `7 SettingKind × 21 Observable × 6 Modality = 882` `ClaimForm` cells, `Taxonomy.lean` kernel-proves an exhaustive partition (`claimForms_partition`) into admissible forms and explicitly justified `n/a` exclusions (`inadmissible_reason_nonempty`).

| Lifecycle Stage | Observables (`Problems.Observable`) | Problem Families |
| --- | --- | --- |
| **1. World & Data** | `identifiability`, `bridgeTestability` | `identifiability`, `bridge` |
| **2. Static Network & Landscape** | `approximation`, `landscapeGeometry`, `resourceTradeoff` | `approximation`, `landscape` |
| **3. Training & Inner Representation** | `optimization`, `implicitBias`, `trajectorySharpness`, `representation`, `circuitStructure`, `adaptationForgetting` | `optimization`, `representation` |
| **4. Inference & Deployment** | `generalization`, `populationRisk`, `sampleOrQueryComplexity`, `calibration`, `inferenceHorizon`, `stabilityOrPrivacy`, `memorizationLeakage`, `perturbationRobustness`, `distributionDiscrepancy`, `regret` | `generalization`, `robustness`, `limits` |

### 5.2 Kernel-Checked Dominance & Finite Pareto Completeness (`Problems/Dominance.lean`)

- **Dominance (`Dominates T₁ T₂`)**: weaker assumptions (`T₂.region ⊆ T₁.region`) AND stronger conclusion on `T₂.region`.
- **Strict Dominance (`StrictlyDominates T₁ T₂`)**: `Dominates T₁ T₂ ∧ ¬ Dominates T₂ T₁`.
- **Cross-Type Pullback (`DominatesVia φ T₁ T₂`)**: lifts dominance across embeddings `φ : S₂ → S₁` (general DL → task instance).
- **Pareto Frontier**: `paretoFrontier_antichain` and `exists_pareto_dominating_of_finite` prove that every theorem in a finite registry is entailed by a Pareto-maximal representative.

### 5.3 Four Structured Open-Problem Frontiers

Because syntax is infinite and semantic truth is undecidable ($\mathcal{T}^{\mathrm{Lean}} \subsetneq \mathcal{T}^{\mathrm{sem}}$), the Lean-certified 3-zoom Atlas projects open work onto four concrete mathematical frontiers in every Zoom 2 file (`atlas/families/<family>.json`):

1. **`open_conjectures`**: First-class zero-`sorry` `Problems.OpenClaim` records with mandatory Tier-A `Witnessed region` proofs (currently 11 in `Theorems/Frontiers/OpenClaims.lean`: 5 core general DL, 5 ModArith, 1 SparseParity).
2. **`quantifier_gaps`**: Witnessed regions with a proved weaker quantifier (e.g., expectation/asymptotic) lacking a stronger deterministic or finite-sample high-probability guarantee.
3. **`rate_bracket_gaps`**: `[L_R, U_R]` brackets pairing tightest downward-inherited upper bounds $U_R$ against tightest upward-inherited lower bounds $L_R$ where a side is missing or rates do not match.
4. **`bridge_gaps`**: Regions carrying theorems whose world-axis assumptions remain `openGap` under a relevant `AccessModel`, or lack a trained-learner `NearTransferContract` with explicit `ResidualAssumptions`.

**Top-down meets bottom-up:** The four frontiers systematically expose structural gaps within the canonical vocabulary, while external literature stress-test corpora (`atlas/literature/{colt-open-problems,telgarsky-dlt,needs}.toml`) reveal any missing primitives or combinators to add cleanly in Layers 2–3.

---

## 6. Mathematical Solidity Standards & Anti-Drift Guardrails

1. **Zero-Python TCB:** Only Lean's kernel (`tools/atlas_engine/CertifyAtlas.lean` via `lake exe certify_atlas`, `tools/audit_axioms.lean`, and `lake comparator --paranoid`) certifies mathematical statuses, Pareto frontiers, Bridge matrices, and axioms.
2. **Statement Lock & Anti-Hollowness:** Existing theorem statements are locked (`tests/regression/check_statement_lock.py`), stubs/`True`-fillers are rejected (`tests/regression/statement_gate.py --fail formal/core/Theorems formal/core/Atlas`), and every public theorem is judged by `lake comparator`.
3. **100% Spine Grounding & Zero Task Hardcoding:** `CertifyAtlas` verifies canonical spine grounding across `formal/core/Theorems/`, separates `core_general_dl` from pluggable task instances (`Instances/<Task>/`), and discovers every `AtlasManifest` dynamically with zero hardcoded task lists in `tools/atlas_engine/`.
4. **Bridge Honesty:** Every trained-learner `NearTransferContract` (`trainedStability`, `trainedPureDP`, `heldoutPosttrain`) MUST declare non-empty `ResidualAssumptions` (enforced by `CertifyAtlas`), and conjunctions of `Near` neighborhoods require an explicit `MetricRegularity` proof.
5. **Mandatory Bottom-Up Workflow:** Before writing any new theorem in `formal/core/Theorems/`:
   - *(a) Spine first:* Express hypotheses via `Objects/*` and `Assumptions/*` (extending Layers 2–3 first if a primitive is missing).
   - *(b) Problem & Dominance second:* Package headline results as `Problems.TheoremFamily` (or zero-`sorry` `Problems.OpenClaim`), prove dominance edges (`Dominates`/`StrictlyDominates`/`DominatesVia`) against existing results, and keep helper lemmas cleanly separated.
   - *(c) Witness, Minimality & Bridge third:* Pair with a Tier-A non-vacuity witness (`Witnessed`/`WellPosedWitnessed`), check drop-one minimality, classify Bridge testability across `AccessModel`, register in `Atlas/Registry.lean` (or `Atlas/Instances/<Task>.lean`), and certify with `lake exe certify_atlas --check`.
