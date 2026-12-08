# OpenTheory Architecture

OpenTheory is a **Lean 4 + Mathlib** (`v4.35.0`) formal theory-exploration and verifiable-AI repository built from first principles as a **pure 6-layer bottom-up DAG**, paired with a **zero-Python-TCB Lean-kernel Atlas certifier** (`lake exe certify_atlas`) that emits a compact **3-zoom** machine-readable Atlas (`atlas/`).

For repository directory layout see [architecture/repository.md](architecture/repository.md). For the ground-up mathematical philosophy see [architecture/mathematical-approach.md](architecture/mathematical-approach.md). For the Atlas guide see [atlas.md](atlas.md). For the verification standard see [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier/blob/main/specs/protocols/verification.md).

---

## 1. The Pure 6-Layer Lean DAG

Every module in `formal/core/` belongs to exactly one of six layers and may import **only its own layer and earlier layers** (enforced mechanically by `tests/regression/check_layers.py`, which also verifies 100% transitive reachability from `formal/OpenTheory.lean`):

```text
Layer 1 · Foundations   (formal/core/Foundations/)   Pure mathematics: probability, linear algebra, ODE, optimization, analysis, geometry, measure theory
    ↓
Layer 2 · Objects       (formal/core/Objects/)       Canonical 6 objects + compositional grammars + 4-tier derived tower + normalized probability metrics
    ↓
Layer 3 · Assumptions   (formal/core/Assumptions/)   Assumption Lattice (Region, Holds, Witnessed, Near, MetricRegularity), world/learner/joint & instances
    ↓
Layer 4 · Problems      (formal/core/Problems/)      Claim algebra (Taxonomy), Guarantees, kernel-checked Dominance & zero-sorry OpenClaim, BridgeContract
    ↓
Layer 5 · Theorems      (formal/core/Theorems/)      9 Problem Families, Witnesses, Pluggable Task Instances, and unified Pareto Frontiers
    ↓
Layer 6 · Atlas         (formal/core/Atlas/)         Pure computable Atlas schema (Init + Taxonomy only) and compile-time-resolved Atlas Registry
```

| Layer | Directory | Responsibility |
| --- | --- | --- |
| **1. Foundations** | `formal/core/Foundations/` | Domain-agnostic mathematical machinery: probability (`TotalVariation`, `Pinsker`, `McDiarmid`, `Coupling`, `BinomialTail`, `Hypergeometric`, `SteinIdentity`, `Wasserstein`, `ProductCodes`, `MomentEnvelopes`), linear algebra (`Frobenius`, `HilbertSchmidt`, `Perturbation`, `ProjectionAlignment`, `RankTruncation`, `SpectralCount`), ODE (`Gronwall`, `LogisticPlateau`, `MatrixRiccati`, `RiccatiLimit`, `Uniqueness`), optimization (`Ridge`, `FiniteRidge`, `Optimizers`, `SharpnessDescent`), analysis (`BooleanFourier`), geometry (`BallCover`), measure theory (`BoxProduct`, `MonomialBox`), real-analytic resolution (`Resolution`), exact arithmetic (`Kronecker`), and data utilities. |
| **2. Objects** | `formal/core/Objects/` | The canonical learning-problem vocabulary: compositional `Architecture` grammar (`Arch`, `SeqArch`, `RecurrentArch`, `SSM`, `EuclideanPack`, `ArchCut`, SOTA atoms over TorchLean), compositional `Objective` (`LossAtom`, `ObjectiveExpr`, `DecoupledObjective`), unified time-domain `Optimizer` (`Algorithm T D U Θ` unifying discrete `ℕ` and continuous `ℝ≥0` flows + `StoppingRule`/`hitTime`, `OptimizerSpec`, `ABCParam`, `PackMask`), `Protocol` (`World`, `Latent`, `SeqChain`, `MetaICL`, `MetricGen`, `DiffGen`, `FewShotQKV`, `BatchSampling`, `StreamSampling`, `StoppedStream`, `InteractiveProtocol`, `GaussianMatrixProtocol`, `SQOracle`, `CSQOracle`), unified `Setup` (`Setup`, `BatchSetup`, `StreamSetup`, `RandomSizeSetup`, `FlowSetup`, `Setup.WellPosed`, `FamilySetup`, `CoupledSetup`, `PairedSetup`, `AdaptSetup`, `AdvOnlineSetup`, `InteractiveSetup`), 4-tier `Derived` observables, and `[0, 1]`-normalized `Metrics` (`tvDist`, `taskDist`, noisy `kernelTaskDist`, `ipmDist`, `wasserstein1`, `wasserstein2`, `klDiv`, `datasetTV`). |
| **3. Assumptions** | `formal/core/Assumptions/` | The Assumption Lattice (`Lattice.lean`: `Region`, `Holds`, `Witnessed`, `WellPosedWitnessed`, `Inconsistent`, `HoldsNonvacuous`, `Near`, `NearDetTask`, `NearTask`, `MetricRegularity`), world-axis predicates (`World/{Population,Task,Sampling,Canonical}.lean`), learner-axis predicates (`Learner/{Architecture,Objective,Optimizer}.lean`), cross-axis predicates (`Joint.lean`), base witnesses (`Witnesses.lean`), and pluggable task instances (`Instances/{ModArith,SparseParity}.lean`). |
| **4. Problems** | `formal/core/Problems/` | Pure `Init`-only `Taxonomy.lean` (`9 ProblemFamily`, `4 LifecycleStage`, `21 Observable`, `7 SettingKind`, `5 ClaimOperator`, `6 Quantifier`, `6 Modality`, `882` `ClaimForm` cells with kernel-proved exhaustive partition), `Guarantees.lean` (semantic guarantee hierarchy), `Dominance.lean` (`ClaimSpec`, `TheoremFamily`, kernel-checked `Dominates`/`StrictlyDominates`/`DomEquiv`/`DominatesVia`, `ParetoFrontier` + finite Pareto completeness, first-class zero-`sorry` `OpenClaim`), and `BridgeContract.lean` (6-element `AccessModel` poset, all 6 Bridge certificate/contract types, and end-to-end composition theorems). |
| **5. Theorems** | `formal/core/Theorems/` | Formal theorems organized into the 9 Problem Families (`Identifiability/`, `Approximation/`, `Landscape/`, `Optimization/`, `Representation/`, `Generalization/`, `Robustness/`, `Limits/`, `Bridge/`), `Witnesses/` (`CoreSetting`, `Countermodels`, `Expanded`, `CoreDL`, `Minimality`), pluggable task-instance labs (`Instances/ModArith/`, `Instances/SparseParity/`), and unified synthesis (`Frontiers.lean` + `Frontiers/{Core,Bridge,OpenClaims}.lean`). |
| **6. Atlas** | `formal/core/Atlas/` | Pure computable `Atlas/Schema.lean` (imports ONLY `Init` + `Problems.Taxonomy`, zero Mathlib/`MetaM`/`unsafe`/`partial`, 0 axioms) and `Atlas/Registry.lean` (plus future pluggable `Atlas/Instances/<Task>.lean`), binding Lean declaration names directly to their kernel-verified types for `lake exe certify_atlas`. |

---

## 2. Canonical Objects, Derived Tower & Assumption Lattice

### 2.1 One Unified `Setup` and Six Orthogonal Axes

Every learning problem is represented as a point `s : Objects.Setup X Y O Θ U T D` spanning six orthogonal axes:

1. **Population** ($P_X$): input measure on $X$ (`Measure X`).
2. **Task** ($\kappa$): target Markov kernel $X \rightsquigarrow Y$ (`Kernel X Y`; unconditional generation sets $X = \mathrm{Unit}$, deterministic tasks use `Kernel.deterministic`). By disintegration (`Assumptions/World/Canonical.lean`), any joint law on $X \times Y$ (with $Y$ standard Borel) factors cleanly as $P_X \otimes_m \kappa$.
3. **Protocol / Sampling** ($\mathcal{P}$): data-generation and interaction protocol (`BatchSampling`, `StreamSampling`, `StoppedStream`, `InteractiveProtocol`, `GaussianMatrixProtocol`, `SQOracle`, `CSQOracle`), lifted to unified setup combinators (`BatchSetup`, `StreamSetup`, `RandomSizeSetup`, `FlowSetup`, `FamilySetup`, `CoupledSetup`, `PairedSetup`, `AdaptSetup`, `AdvOnlineSetup`, `InteractiveSetup`).
4. **Architecture** ($f_\theta$): closed compositional grammar (`Objects/Architecture/Syntax.lean` + TorchLean atoms) with Cartesian monoidal combinators (`seq`, `par`, `residual`, `stack`, `scan`, `reparam`/weight tying), sequence/recurrent/SSM/transformer/graph builders, `ArchCut` for circuit/head ablations, and `EuclideanPack` smooth + Clarke subdifferential calculus.
5. **Optimizer** ($\mathcal{A}$): unified time-domain `Algorithm T D U Θ` covering discrete iterations (`T = ℕ`), deterministic flows (`T = ℝ≥0`), and stochastic Markov flows, paired with operational `StoppingRule`/`hitTime` and compositional `OptimizerSpec` + `ABCParam` + `PackMask`.
6. **Objective** ($\mathcal{L}$): compositional `LossAtom` + `ObjectiveExpr` combinators (`expected`/`empirical`, regularization, ELBO, score matching, contrastive InfoNCE, worst-group DRO, saddle/minimax) and `DecoupledObjective`.

### 2.2 The 4-Tier Derived Observable Tower (`Objects/Derived.lean`)

Landscapes, trajectories, Hessians, NTKs, feature drift, calibration, adversarial margins, and RLCTs are **never** added as ad-hoc extra axes. Once a setup `s` is fixed, `Objects/Derived.lean` computes all observables deterministically from `s`:

- **Tier 1 (Landscape & Geometry):** extended-real `ennRisk` (avoiding Bochner `0`-junk on non-measurable/unintegrable functions), `realRisk`, empirical risk, zero-loss variety, `clarkeSubdiff`, `ntkGram`, `IsRLCT`, `freeEnergy`, `inSampleDenoisingMSE`, `gibbsEnnRisk`, `bayesPredictiveMean`.
- **Tier 2 (Dynamics & Internal Representation):** optimizer state/parameter laws along discrete or continuous time, `tangentLinearizedPredictor`, feature displacement across `ArchCut`, sharpness trajectories, plateau stopping times.
- **Tier 3 (Statistical & Deployment):** generalization gap, excess risk, `empRademacher`, `dudleyIntegral`, `cumRegret`, `advRisk`, `certifiedRadius`, `SafetyProbe`.
- **Tier 4 (Metrics & Shift, `Objects/Metrics.lean`):** `[0, 1]`-normalized `tvDist` (never raw `[0, 2]` `etvDist`), `taskDist`, noisy `kernelTaskDist P κ κ' := ∫⁻ x, tvDist (κ x) (κ' x) ∂P` (proved to reduce exactly to `taskDist` on deterministic kernels and bound dataset TV unconditionally), `ipmDist`, `wasserstein1`, `wasserstein2`, `klDiv`, and `datasetTV`.

### 2.3 Assumption Lattice & Hereditary Non-Vacuity (`Assumptions/Lattice.lean`)

- A **region** is any set `R : Set S` formed by conjoining single-axis or joint predicates.
- **Non-vacuity is hereditary and strictly kernel-witnessed:** `Witnessed R := R.Nonempty`, `WellPosedWitnessed R` (inhabited by a jointly-measurable well-posed setup), `Inconsistent R := R = ∅`, and `HoldsNonvacuous R G := Witnessed R ∧ Holds R G`.
- **Metric neighborhoods are explicit:** `Near`, `NearDetTask`, and `NearTask` define $\mathrm{Near}_\varepsilon(R)$ under a declared metric. Conjunctions $\mathrm{Near}_{\varepsilon_1}(A) \cap \mathrm{Near}_{\varepsilon_2}(B)$ are **never** equated with $\mathrm{Near}_\varepsilon(A \cap B)$ without a proved `MetricRegularity` witness.

---

## 3. Claim Algebra, Kernel Dominance & Zero-`sorry` Open Frontiers

### 3.1 Semantic Claim Algebra (`Problems/Taxonomy.lean`)

Every formal claim is classified along four orthogonal semantic axes:

$$\text{GuaranteeSignature} \;=\; \underbrace{\text{Observable}}_{21\text{ observables}} \;\times\; \underbrace{\text{ClaimOperator}}_{5\text{ operators}} \;\times\; \underbrace{\text{Quantifier}}_{6\text{ quantifiers}} \;\times\; \underbrace{\text{Modality}}_{6\text{ modalities}}$$

The 21 observables project surjectively onto both the **9 Problem Families** (`identifiability`, `approximation`, `landscape`, `optimization`, `representation`, `generalization`, `robustness`, `limits`, `bridge`) and the **4 Lifecycle Stages** (`worldData`, `networkLandscape`, `trainingRepresentation`, `inferenceDeployment`). Across the **7 Setting Kinds** (`batch`, `stream`, `randomSize`, `adaptiveInteractive`, `adversarialOnline`, `generative`, `oracleQuery`), the closed product space of `7 × 21 × 6 = 882` `ClaimForm` cells has a **kernel-proved exhaustive partition** (`claimForms_partition`) into admissible cells and explicitly justified `n/a` cells (`inadmissible_reason_nonempty`).

### 3.2 Kernel-Checked Dominance & Pareto Frontiers (`Problems/Dominance.lean`)

Rather than ranking theorems heuristically, OpenTheory orders `ClaimSpec S` records **inside Lean's kernel**:

- **Dominance (`Dominates T₁ T₂`, written $T_1 \succeq T_2$):** `T₂.region ⊆ T₁.region` (weaker or equal assumptions) AND `∀ s ∈ T₂.region, T₁.conclusion s → T₂.conclusion s` (stronger or equal conclusion).
- **Strict Dominance (`StrictlyDominates T₁ T₂`, written $T_1 \succ T_2$):** `Dominates T₁ T₂ ∧ ¬ Dominates T₂ T₁`, proved by exhibiting a separating witness or countermodel.
- **Cross-Type Pullback Dominance (`DominatesVia φ T₁ T₂`):** connects a general theorem over `S₁` (e.g. `BatchSetup`) to a specialized theorem over `S₂` (e.g. `ModArith` or a concrete network family) via an explicit embedding `φ : S₂ → S₁`.
- **Automatic Proof Derivation:** `TheoremFamily.derive` and `TheoremFamily.deriveVia` turn dominance proofs directly into proved `TheoremFamily`s.
- **Pareto Frontier (`ParetoFrontier ℱ`) & Finite Pareto Completeness:** `paretoFrontier_antichain` proves maximal elements form an antichain up to `DomEquiv`, and `exists_pareto_dominating_of_finite` proves that every theorem in a finite registry is dominated by at least one Pareto-maximal theorem.

### 3.3 First-Class Zero-`sorry` Open Claims (`Problems.OpenClaim`)

Open problems are **never** encoded with `sorryAx`. An `OpenClaim S` extends `ClaimSpec S` with a canonical `id`, a human `description`, and a **mandatory Tier-A non-vacuity witness** (`nonvacuous : Witnessed region`) — with **no `proved` field**:

- Resolving an `OpenClaim` with a proof (`OpenClaim.resolve`) or showing it is subsumed by a dominating proved theorem (`OpenClaim.resolveOfSubsumed`, `OpenClaim.resolveVia`) promotes it directly to a `TheoremFamily` and transfers non-vacuity (`OpenClaim.witnessed_of_subsumed`).
- `Theorems/Frontiers/OpenClaims.lean` currently tracks **11** zero-`sorry` `OpenClaim`s (5 core general DL, 5 ModArith, 1 SparseParity), all certified non-vacuous by `all_11_openClaims_nonvacuous`.

---

## 4. Systematic Quantitative Bridge (`Problems/BridgeContract.lean`)

The Quantitative Bridge answers how a real-world task (whose true world-axis assumptions are unknown) acquires a formal guarantee from finite observations, and precisely where no test can exist:

1. **6-Element `AccessModel` Poset:**
   ```text
              whiteBox
             /   |    \
        adaptive |  twoSamples
           |     |      |
        queries  |   samples
         /   \   |   /
   fixedDesign  samples
   ```
   Formally: `fixedDesign ≤ queries ≤ adaptive ≤ whiteBox`, `samples ≤ queries ≤ adaptive ≤ whiteBox`, `samples ≤ twoSamples ≤ whiteBox`, with kernel-proved incomparability witnesses (`not_fixedDesign_le_samples`, `not_twoSamples_le_queries`, etc.).
2. **Six Semantic Bridge Certificates/Contracts:**
   - `WhiteBoxCert`: computable `Bool` checker + kernel soundness (`ε = 0, δ = 0` under `whiteBox`).
   - `LocalToGlobalCert`: local violation rate $\le \tau \implies s \in \mathrm{Near}_{\mathrm{modulus}(\tau)}(R)$.
   - `BlackBoxTesterCert`: finite-sample/query soundness & completeness, monotone **upward** along `AccessModel` (`testable_of_le`).
   - `UntestableCert`: information-theoretic no-go with TV slack $\delta$, monotone **downward** via Markov data-processing (`UntestableCert.of_simulation`, `untestable_of_le`), implying the Le Cam testing-error lower bound (`UntestableCert.testing_error_ge`).
   - `NearTransferContract`: fibered quantitative transfer across explicit `TransferChannel` (`fixedParam`, `trainedStability`, `trainedPureDP`, `datasetDistribution`, `surrogateCalibration`, `heldoutPosttrain`) with mandatory `ResidualAssumptions` (never silently conflating fixed-$\theta$ transfer with trained-learner transfer), composed end-to-end with any tester via `tester_compose_nearTransfer`.
   - `CoupledEmpiricalBridgeContract`: product-space `μ₁.prod μ₂` composition uniting localization + training concentration or held-out evaluation + two-sample shift testing via `joint_failure_le`.

---

## 5. Compact Lean-Certified 3-Zoom Atlas & Zero-Python TCB

### 5.1 Trust Architecture

Python scripts are **strictly outside the Trusted Computing Base (TCB)**. The sole certifier of `atlas/` is the native Lean executable **`lake exe certify_atlas`** (`tools/atlas_engine/{KernelAudit,CertifyAtlas}.lean`):

```text
formal/core/Theorems/**/*.lean + formal/core/Atlas/{Schema,Registry}.lean (+ Atlas/Instances/*.lean)
        │  lake build (Lean 4 kernel compiles & typechecks all proofs)
        ▼
tools/atlas_engine/CertifyAtlas.lean  (`lake exe certify_atlas`)
  1. Pre-evalConstCheck manifest audit (strictly 3 axioms, zero unsafe/partial/sorryAx)
  2. 100% formal/core/Theorems/**/*.lean reachability & coverage check
  3. Cycle-safe Tarjan SCC axiom audit across every Theorems.* & Atlas.* declaration
  4. 100% canonical spine grounding check (zero legacy roots)
  5. Kernel env.addDeclCore replay + head-constant Expr verification on every registered entry
  6. Metadata cross-check against kernel Expr (family, observable, quantifier, modality, access, channel)
  7. StrictlyDominates acyclicity & Pareto frontier antichain verification
  8. Bridge 6-element poset consistency + mandatory residualAssumptions on trained transfers
  9. Deterministic sorted JSON emission + SHA-256 integrity digests
 10. --check CI byte-for-byte determinism gate
        │
        ▼
atlas/ (compact ~1–2 MB 3-zoom artifacts, validated by tests/regression/check_atlas.py)
```

### 5.2 The Three Zoom Levels

| Zoom | Files | Audience & Purpose |
| --- | --- | --- |
| **Zoom 1 · Strategic** | `atlas/strategic.json`, `atlas/summary.md` | High-level research dashboard: 9 family cards, core-general-DL vs. pluggable instance counts, all first-class `OpenClaim`s, 6-element Bridge poset summary, and SHA-256 integrity digests of Zoom 2 & Zoom 3 files. |
| **Zoom 2 · Scientific** | `atlas/families/<family>.json` (9 files) | Per-family Assumption Lattice, quantifier-stratified Pareto Frontier, kernel-checked Dominance DAG, `[L_R, U_R]` sharp/open rate brackets, 4 Open-Problem Frontiers (`open_conjectures`, `quantifier_gaps`, `rate_bracket_gaps`, `bridge_gaps`), plus the Systematic Bridge Matrix (`Axis × Primitive × Access × Metric`) in `atlas/families/bridge.json`. |
| **Zoom 3 · Formal** | `atlas/formal-index.json` | Compact (`Json.compress`) exhaustive index of 100% of `formal/core/Theorems/**/*.lean` declarations, their formal roles, modules, and kernel-audited axioms. |

External literature stress-test corpora (`atlas/literature/`) and research-programme planning files (`atlas/programme/`) remain strictly descriptive navigational overlays and never constrain the formal theorem space.

### 5.3 Pluggable Task Instances (Zero Engine Edits)

Task-specific research laboratories (such as `Instances/ModArith/` and `Instances/SparseParity/`) plug into the canonical 6-layer architecture with **zero edits to `tools/atlas_engine/`**:

1. Define task regions & instances in `formal/core/Assumptions/Instances/<Task>.lean` (Layer 3).
2. Prove task theorems, bridges, witnesses, and open claims in `formal/core/Theorems/Instances/<Task>/` (Layer 5).
3. Export an `AtlasManifest` constant in `formal/core/Atlas/Instances/<Task>.lean` (Layer 6, imported by `formal/OpenTheory.lean`).
4. Run `lake build && lake exe certify_atlas`: `CertifyAtlas` discovers the manifest dynamically from compiled `.olean`s, audits it through all 10 kernel invariants, and reports it cleanly separated from `core_general_dl` metrics.

### 5.3 Systematic Open-Theorem Generation (`tools/frontier_queue.py`)

To systematically expand the frontier without polluting the Lean TCB or generating combinatorial spam, `tools/frontier_queue.py` reads the certified 3-zoom `atlas/` through two complementary lenses — **Inside-Out** (4 assumption-agnostic boundary operators on Pareto frontiers: drop-one relaxation, quantifier lift, rate-bracket completion, Bridge closure) and **Outside-In** (assumption-free projection onto the kernel-proved 882-cell `ClaimForm` partition) — and emits a self-draining ranked queue plus zero-`sorry` `OpenClaim` stubs. See [frontier-generation.md](frontier-generation.md).

---

## 6. Verification Guarantees & Companion Repository Boundaries

### 6.1 Lean Integrity Invariants

- **Strict 3-axiom discipline:** Every declaration in `formal/core/` uses only `{propext, Classical.choice, Quot.sound}` (`lake env lean --run tools/audit_axioms.lean`), with zero `sorry`, zero `native_decide`, zero `unsafe`/`partial`/`@[implemented_by]`/`@[extern]`.
- **Anti-hollowness gate:** `tests/regression/statement_gate.py --fail formal/core/Theorems formal/core/Atlas` rejects `True` fillers, trivial existential stubs, and vacuous statements.
- **Statement lock & Comparator:** Existing theorem statements are immutable (`tests/regression/check_statement_lock.py`), and every public theorem in `formal/core/` is judged by sandboxed `lake comparator` (`--paranoid` 6-checker replay on `main`; see [proposals/comparator.md](proposals/comparator.md)).

### 6.2 Four-Repository Boundary

| Repository | Owns |
| --- | --- |
| **`open-theory`** (this repo) | Pure 6-layer Lean 4 + Mathlib mathematical theory library (`formal/core/`), Lean-kernel Atlas certifier (`tools/atlas_engine/`), compact 3-zoom `atlas/`, Comparator harness (`tools/comparator/`), and local stdio Lean MCP server (`tools/mcp/`). |
| **`open-theory-verifier`** | Verification standard (`specs/`), assurance catalog (`catalog/`), standalone certificate verifier (`Checks`, `Exact`, `QuantizedMLP`, `Properties`, `Scopes`, `Specs`, `ot_kernel`/`ot_check`), `ot verify` CLI, and Python SDK. |
| **`open-theory-certifier`** | Reference Bridge, statistical, and ML certification implementations (`methods/`), `ot-certify` CLI, and runnable worked examples (`examples/`). |
| **`open-theory-research`** | Empirical experiments and research hypotheses (`experimental` assurance level by definition). |
