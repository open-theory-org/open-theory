# The Lean-Certified 3-Zoom Atlas

OpenTheory organizes the formal mathematics of deep learning into a **compact, Lean-kernel-certified 3-zoom Atlas** (`atlas/`), produced directly from compiled Lean `.olean`s by `lake exe certify_atlas` (`tools/atlas_engine/`) with **zero Python in the Trusted Computing Base (TCB)**.

For the complete 6-layer system architecture see [ARCHITECTURE.md](ARCHITECTURE.md). For the first-principles mathematical foundations (compositional grammars, 4-tier derived tower, semantic claim algebra, and open-problem frontiers) see [architecture/mathematical-approach.md](architecture/mathematical-approach.md).

---

## 1. Three Linked Mathematical Perspectives

| Perspective | What It Captures | Canonical Lean Layer |
| --- | --- | --- |
| **Assumption Space** | Learning setups (`Objects.Setup`) and regions (`Assumptions.Lattice.Region`) across six orthogonal axes (population, task, protocol/sampling, architecture, optimizer, objective) plus cross-axis joint predicates and metric neighborhoods (`Near`, `MetricRegularity`). | `Objects/` (Layer 2) & `Assumptions/` (Layer 3) |
| **Theorem & Frontier Space** | Proved `Problems.TheoremFamily`s across **9 Problem Families**, ordered inside Lean's kernel by `Problems.Dominates` / `StrictlyDominates` / `DominatesVia`, distilled to quantifier-stratified `ParetoFrontier`s, `[L_R, U_R]` rate brackets, and first-class zero-`sorry` `Problems.OpenClaim`s. | `Problems/` (Layer 4) & `Theorems/` (Layer 5) |
| **Systematic Quantitative Bridge** | How a real task with unknown world-axis structure acquires a formal guarantee across the **6-element `AccessModel` poset** (`fixedDesign`, `samples`, `twoSamples`, `queries`, `adaptive`, `whiteBox`), what survives under `NearTransferContract` / `CoupledEmpiricalBridgeContract` with explicit `ResidualAssumptions`, and what `UntestableCert` proves no test can detect. | `Problems/BridgeContract.lean` & `Theorems/Bridge/` |

---

## 2. The Three Zoom Levels (`atlas/`)

The Lean certifier `lake exe certify_atlas` emits compact (~1–2 MB total), deterministic, SHA-256-linked JSON and Markdown artifacts under `atlas/`:

| Zoom | Artifacts | Contents |
| --- | --- | --- |
| **Zoom 1 · Strategic** | [atlas/strategic.json](../atlas/strategic.json), [atlas/summary.md](../atlas/summary.md) | Global research dashboard: 9 Problem Family summary cards, strict separation of `core_general_dl` vs. pluggable task instances (`ModArith`, `SparseParity`), all first-class zero-`sorry` `OpenClaim`s, 6-element Bridge poset totals, axiom/grounding health, and SHA-256 digests of every Zoom 2 and Zoom 3 file. |
| **Zoom 2 · Scientific** | `atlas/families/<family>.json` (9 files: `identifiability`, `approximation`, `landscape`, `optimization`, `representation`, `generalization`, `robustness`, `limits`, `bridge`) | Per-family Assumption Lattice summary, quantifier-stratified Pareto Frontier (`pareto_maximal = true`), kernel-checked Dominance DAG (`Dominates`, `StrictlyDominates`, `DominatesVia`, `DomEquiv`), `[L_R, U_R]` sharp/open rate brackets, and **4 Open-Problem Frontiers** (`open_conjectures`, `quantifier_gaps`, `rate_bracket_gaps`, `bridge_gaps`). `atlas/families/bridge.json` additionally carries the **Systematic Bridge Matrix** (`Axis × Primitive × Access × Metric`). |
| **Zoom 3 · Formal** | [atlas/formal-index.json](../atlas/formal-index.json) | Compact (`Json.compress`) exhaustive index of **100%** of declarations in `formal/core/Theorems/**/*.lean` (fully qualified Lean name, module, role, kernel-audited axioms), PLUS the kernel-evaluated 882-cell `taxonomy_claim_forms` partition and full `.olean` auto-discovered `TheoremFamily` (`region_conjuncts`, `auto_pareto`) and dominance-edge graphs. |

Descriptive external stress-test corpora live in [atlas/literature/](../atlas/literature/) (COLT open problems, Telgarsky lecture notes, frame needs) and [atlas/programme/](../atlas/programme/). They test expressiveness of the canonical vocabulary and never constrain or redefine the formal theorem space.

---

## 3. Assumption Space: Six Orthogonal Axes & Canonical Spine

Every concrete learning problem is a point `s : Objects.Setup X Y O Θ U T D` across six axes:

| Axis | Lean Representation | Key Primitives & Generators |
| --- | --- | --- |
| **Population** ($P_X$) | `Measure X` (`Objects/Protocol.lean`, `Assumptions/World/Population.lean`) | Named distributions (Dirac, uniform, Bernoulli, binomial, Gaussian, etc.), sub-Gaussian / bounded / finite-moment / invariant / low-dimensional laws, pushforward & mixture constructors. |
| **Task** ($\kappa : X \rightsquigarrow Y$) | `Kernel X Y` (`Assumptions/World/Task.lean`, `Canonical.lean`) | Four Mathlib-parametric generators — morphisms `IsHom F f`, quotients `Respects s f`, sparse dictionaries `Sparse R D k f`, hierarchical composition `ComposedOf P Q f` — plus regularity (Lipschitz, smooth, analytic) and noise kernels. By disintegration (`Assumptions/World/Canonical.lean`), any joint law on $X \times Y$ ($Y$ standard Borel) factors as $P_X \otimes_m \kappa$. |
| **Protocol / Sampling** ($\mathcal{P}$) | `Objects/Protocol.lean`, `Objects/Setup.lean`, `Assumptions/World/Sampling.lean` | `BatchSampling` (IID, exchangeable, without replacement, fixed design, shifted, contaminated), `StreamSampling` (Ionescu–Tulcea), `StoppedStream` / `RandomSizeSetup`, `InteractiveProtocol` / `AdaptiveSetup`, `AdvOnlineSetup`, `GaussianMatrixProtocol`, `SQOracle` / `CSQOracle`, and generative worlds (`Latent`, `SeqChain`, `MetaICL`, `MetricGen`, `DiffGen`, `FewShotQKV`). |
| **Architecture** ($f_\theta$) | `Objects/Architecture/` (`Syntax`, `Ops`, `Atom`, `Sequence`, `Recurrent`, `StateSpace`, `Attention`, `Transformer`, `Graph`, `Cut`, `EuclideanPack`) | Closed compositional grammar over TorchLean primitives (`seq`, `par`, `residual`, `stack`, `scan`, `reparam`/weight tying) proving structural properties once per atom/combinator; `ArchCut` for circuit/head ablations; ReLU piecewise-affine & Lipschitz bounds (`Properties.lean`). |
| **Optimizer** ($\mathcal{A}$) | `Objects/Optimizer/{Algorithm,Spec}.lean`, `Assumptions/Learner/Optimizer.lean` | Unified time-domain `Algorithm T D U Θ` covering discrete `T = ℕ`, deterministic continuous flows `T = ℝ≥0`, and Markov flows + operational `StoppingRule`/`hitTime`; compositional `OptimizerSpec`, `ABCParam`, `PackMask`, `AlgoEquivariant`, `LayerBalanced`. |
| **Objective** ($\mathcal{L}$) | `Objects/Objective/{LossAtom,Combinators}.lean`, `Assumptions/Learner/Objective.lean` | TorchLean `LossAtom`s + `ObjectiveExpr` combinators (`expected`, `empirical`, regularization, ELBO, score matching, InfoNCE, worst-group DRO, saddle/minimax) and `DecoupledObjective`. |

Cross-axis hypotheses (smoothness, Polyak–Łojasiewicz, NTK conditioning, normal-crossing geometry) live in `Assumptions/Joint.lean`. Regions combine predicates via `Assumptions.Lattice.Region`, with explicit hereditary non-vacuity (`Witnessed`, `WellPosedWitnessed`, `Inconsistent`, `HoldsNonvacuous`) and metric neighborhoods (`Near`, `NearDetTask`, `NearTask`, `MetricRegularity`).

---

## 4. Theorem Space: 9 Problem Families, Kernel Dominance & 4 Open Frontiers

### 4.1 The 9 Problem Families & Claim Algebra (`Problems/Taxonomy.lean`)

Every formal claim is typed by `GuaranteeSignature = Observable × ClaimOperator × Quantifier × Modality`. The **21 observables** partition surjectively into **9 Problem Families** (matching the folders of `formal/core/Theorems/`):

1. **`identifiability`** — recoverability of target/latent structure up to equivalence (`Theorems/Identifiability/`).
2. **`approximation`** — approximation error $R(\mathcal{F}) - R^*$ and resource/architecture separations (`Theorems/Approximation/`).
3. **`landscape`** — zero-loss manifolds, RLCT $\lambda$, normal-crossing geometry, batch landscape bounds (`Theorems/Landscape/`).
4. **`optimization`** — convergence, implicit bias, balanced/plateau flows, sharpness descent, stopping rules, ICL GD (`Theorems/Optimization/`).
5. **`representation`** — feature learning, multi-step spectral bias, attention head ablation, adaptation (`Theorems/Representation/`).
6. **`generalization`** — excess risk, PAC-Bayes, covering/Rademacher, stability transfer, without-replacement, surrogate calibration, generative modeling, trajectory/transformer/CNN/MLP generalization (`Theorems/Generalization/`).
7. **`robustness`** — input Lipschitz stability, attention logit stability, deep residual scaling, stability/privacy (`Theorems/Robustness/`).
8. **`limits`** — minimax lower bounds, CSQ/SQ/fixed-feature lower bounds, symmetric label-noise limits (`Theorems/Limits/`).
9. **`bridge`** — white-box checkers, local-to-global reductions, finite-sample/query testers, near-transfer & coupled empirical contracts, and untestability no-go limits (`Theorems/Bridge/`).

Across `7 SettingKind × 21 Observable × 6 Modality = 882` `ClaimForm` cells, `Problems/Taxonomy.lean` kernel-proves an exhaustive partition (`claimForms_partition`) into admissible forms and explicitly justified `n/a` forms (`inadmissible_reason_nonempty`).

### 4.2 Kernel-Checked Dominance & Pareto Frontiers (`Problems/Dominance.lean`)

The Atlas never ranks theorems by heuristics. Dominance is a Lean proposition proved inside the kernel:

- **$T_1 \succeq T_2$ (`Dominates T₁ T₂`)**: `T₂.region ⊆ T₁.region` and `∀ s ∈ T₂.region, T₁.conclusion s → T₂.conclusion s`.
- **$T_1 \succ T_2$ (`StrictlyDominates T₁ T₂`)**: `Dominates T₁ T₂ ∧ ¬ Dominates T₂ T₁`.
- **Cross-type pullback (`DominatesVia φ T₁ T₂`)**: connects general theorems to specialized settings or task instances along `φ : S₂ → S₁`.
- **Quantifier-stratified Pareto Frontier**: `ParetoFrontier` retains every maximal theorem (zero incoming `StrictlyDominates` edges, verified acyclic by `CertifyAtlas`); `exists_pareto_dominating_of_finite` guarantees every dominated theorem in a finite registry is entailed by a Pareto-maximal one.

### 4.3 Four Mechanical Open-Problem Frontiers

Every Zoom 2 family file reports four structured open frontiers:

1. **`open_conjectures`**: First-class zero-`sorry` `Problems.OpenClaim` records (e.g., all **11** non-vacuous open claims in `Theorems/Frontiers/OpenClaims.lean`, certified by `all_11_openClaims_nonvacuous`).
2. **`quantifier_gaps`**: Witnessed regions with a proved weaker quantifier (e.g., expectation or asymptotic) lacking a stronger deterministic or finite-sample high-probability guarantee (`∀ ⪰ ℙ ⪰ 𝔼`).
3. **`rate_bracket_gaps`**: `[L_R, U_R]` brackets pairing the tightest upper bound $U_R$ against the tightest minimax/information-theoretic lower bound $L_R$ on witnessed regions where a side is missing or rates do not yet match.
4. **`bridge_gaps`**: Regions carrying theorems whose world-axis assumptions are still `openGap` under a relevant `AccessModel`, or lack a trained-learner `NearTransferContract`.

For the systematic two-lens method that turns this certified 3-zoom Atlas into a ranked, self-draining queue of concrete Inside-Out boundary targets and assumption-free Outside-In blank slots (`tools/frontier_queue.py`), see [frontier-generation.md](frontier-generation.md).

---

## 5. The Systematic Quantitative Bridge (`Problems/BridgeContract.lean`)

Real-world tasks have unknown world-axis structure. The Bridge closes the gap from finite observations to formal guarantees across the **6-element `AccessModel` poset**:

- `fixedDesign ≤ queries ≤ adaptive ≤ whiteBox`
- `samples ≤ queries ≤ adaptive ≤ whiteBox`
- `samples ≤ twoSamples ≤ whiteBox`

Upward simulation monotonicity (`testable_of_le`) propagates `BlackBoxTesterCert` upward along `≤`; downward simulation monotonicity (`UntestableCert.of_simulation` via TV data-processing + `testing_error_ge` Le Cam bound) propagates `UntestableCert` downward along `≤`.

Key certified Bridge primitives in `Theorems/Bridge/`:

- **White-box checkers (`WhiteBoxCert`)**: deterministic checks (`ε = 0, δ = 0`) on learner architecture/objective/optimizer specs (`Theorems/Bridge/WhiteBox.lean`).
- **Local-to-global & black-box testers (`LocalToGlobalCert`, `BlackBoxTesterCert`)**: BLR linearity over $\mathbb{F}_2^d$ (`Testers/Linearity.lean`), modular additivity over finite abelian groups (`Testers/LinearityZMod.lean`), group invariance & permutation symmetry (`Testers/Invariance.lean`), $J$-juntas (`Testers/Junta.lean`), finite-space Lipschitz (`Testers/Lipschitz.lean`), two-sample IPM shift testing (`Sampling.lean`), and adaptive threshold grids (`AdaptiveThresholds.lean`).
- **Impossibility limits (`UntestableCert`)**: de Finetti mixture-of-IID undetectability against IID under single-dataset `samples`, a.e.-equivalent continuity/Lipschitz untestability under atomless populations, and off-support `fixedDesign` untestability (`Impossibility.lean`).
- **Near-transfer & coupled empirical chains (`NearTransferContract`, `CoupledEmpiricalBridgeContract`)**: explicit `TransferChannel` separation (`fixedParam`, `trainedStability`, `trainedPureDP`, `datasetDistribution`, `surrogateCalibration`, `heldoutPosttrain`), mandatory `ResidualAssumptions` (audited by `CertifyAtlas`), noisy kernel task-distance transfer (`Transfer.lean`), trained-learner stability/DP transfer (`TrainedTransfer.lean`), product-space empirical chains (`EndToEndChain.lean`, `EmpiricalCert.lean`), and runnable conformance tests in [tests/conformance/bridge/](../tests/conformance/bridge/).

**Connection to Verification Specs:** Claim templates and concrete certificate verification (`ot verify`) live in [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier) (see [docs/specs.md](specs.md)), anchored to these Bridge & generalization theorems.

---

## 6. How `certify_atlas` Works & How to Contribute

### 6.1 Regenerating & Auditing the Atlas

```bash
lake build
lake build audit_axioms certify_atlas
lake env lean --run tools/audit_axioms.lean
lake exe certify_atlas              # emit 3-zoom atlas/
lake exe certify_atlas --check      # verify determinism & all 10 kernel invariants
python3 tests/regression/check_atlas.py
```

`CertifyAtlas` dynamically discovers every `AtlasManifest` constant in compiled `OpenTheory` `.olean`s, audits every manifest prior to `evalConstCheck`, verifies 100% coverage of `formal/core/Theorems/**/*.lean`, checks Tarjan SCC axioms (strictly `{propext, Classical.choice, Quot.sound}`, zero `sorryAx`), verifies spine grounding, replays every registered proof through `env.addDeclCore`, checks `StrictlyDominates` acyclicity and Bridge poset/residual invariants, and stamps SHA-256 digests into `atlas/strategic.json`.

### 6.2 Contributing New Mathematics or Task Instances

- **New general theorem:** Ground hypotheses on `Objects/` + `Assumptions/`, wrap headline results as `Problems.TheoremFamily` (and dominance proofs as `Dominates`/`StrictlyDominates`/`DominatesVia`) in `formal/core/Theorems/<Family>/`, register them in `Theorems/Frontiers/` and `Atlas/Registry.lean`, and re-run `lake exe certify_atlas`.
- **New open problem:** Declare a zero-`sorry` `Problems.OpenClaim` with a kernel-proved `Witnessed region` in `Theorems/Frontiers/OpenClaims.lean` (or your instance module) and register it in the manifest.
- **New pluggable task instance:** Add `Assumptions/Instances/<Task>.lean`, `Theorems/Instances/<Task>/`, and `Atlas/Instances/<Task>.lean` exporting an `AtlasManifest` (imported by `formal/OpenTheory.lean`). **Zero edits to `tools/atlas_engine/` are required.**
- **New Bridge result:** Prove a `WhiteBoxCert`, `LocalToGlobalCert`, `BlackBoxTesterCert`, `UntestableCert`, `NearTransferContract`, or `CoupledEmpiricalBridgeContract` in `Theorems/Bridge/` (or `Theorems/Instances/<Task>/Bridge/`), register it, and add a conformance test under `tests/conformance/bridge/` if it introduces a runnable tester.
