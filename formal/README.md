# formal/: the mathematics (Lean 4 + Mathlib)

Library `OpenTheory`, root module [`OpenTheory.lean`](OpenTheory.lean). All formal modules live under `formal/core/<Layer>/` (`Foundations.*`, `Objects.*`, `Assumptions.*`, `Problems.*`, `Theorems.*`, `Atlas.*`) in `namespace OpenTheory`.

The certificate-verifier Lean runtime (`Checks`, `Exact`, `QuantizedMLP`, `Properties`, `Scopes`, `Specs`) and `ot_kernel`/`ot_check` executables live in [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier).

## Strict 6-Layer Bottom-Up DAG

`formal/core/` is built strictly bottom-up. Each layer may import only its own layer and earlier layers, and every `.lean` file in `formal/core/` must be transitively imported by `formal/OpenTheory.lean` (enforced by `tests/regression/check_layers.py`). Tensors, neural layers, and operators come from [TorchLean](https://github.com/lean-dojo/TorchLean). See [docs/ARCHITECTURE.md](../docs/ARCHITECTURE.md) for the full design.

| Layer | Directory | Contents |
| --- | --- | --- |
| **1. Foundations** | [Foundations](core/Foundations/) | Pure mathematics not specific to ML: probability (TV, Pinsker, McDiarmid, coupling, binomial/hypergeometric tails, Stein, Wasserstein, product codes, moment envelopes), linear algebra (Frobenius, Hilbert–Schmidt, perturbation, projection alignment, rank truncation, spectral counts), ODEs (Gronwall, logistic plateau, matrix Riccati), optimization (ridge, sharpness descent), Boolean Fourier analysis, geometry (`BallCover`), measure theory (`BoxProduct`, `MonomialBox`), real-analytic resolution, Kronecker arithmetic, data utilities. |
| **2. Objects** | [Objects](core/Objects/) | Canonical deep-learning vocabulary: TorchLean-backed `Architecture/` grammar (`Arch`, `SeqArch`, `RecurrentArch`, `SSM`, `EuclideanPack`, `ArchCut`, attention/transformer/graph/feedforward/properties), `Objective/` (`LossAtom`, `ObjectiveExpr`, `DecoupledObjective`), unified time-domain `Optimizer/` (`Algorithm T D U Θ` for discrete `ℕ` and continuous `ℝ≥0` flows + `StoppingRule`/`hitTime`, `OptimizerSpec`, `ABCParam`, `PackMask`), `Protocol.lean` (`World`, `BatchSampling`, `StreamSampling`, `StoppedStream`, `InteractiveProtocol`, `GaussianMatrixProtocol`, `SQOracle`/`CSQOracle`), unified `Setup.lean`, 4-tier `Derived.lean`, and `[0, 1]`-normalized `Metrics.lean`. |
| **3. Assumptions** | [Assumptions](core/Assumptions/) | The Assumption Lattice (`Lattice.lean`: `Region`, `Holds`, `Witnessed`, `WellPosedWitnessed`, `Inconsistent`, `HoldsNonvacuous`, `Near`, `NearDetTask`, `NearTask`, `MetricRegularity`), `World/` (`Population`, `Task`, `Sampling`, `Canonical`), `Learner/` (`Architecture`, `Objective`, `Optimizer`), `Joint.lean`, `Witnesses.lean`, and pluggable `Instances/{ModArith,SparseParity}.lean`. |
| **4. Problems** | [Problems](core/Problems/) | Pure `Init`-only `Taxonomy.lean` (`9 ProblemFamily`, `4 LifecycleStage`, `21 Observable`, `7 SettingKind`, `5 ClaimOperator`, `6 Quantifier`, `6 Modality`, kernel-proved 882-cell `ClaimForm` partition), `Guarantees.lean`, `Dominance.lean` (`ClaimSpec`, `TheoremFamily`, `Dominates`/`StrictlyDominates`/`DomEquiv`/`DominatesVia`, `ParetoFrontier` + finite Pareto completeness, zero-`sorry` `OpenClaim`), and `BridgeContract.lean` (6-element `AccessModel` poset, all 6 Bridge certificates/contracts, end-to-end composition). |
| **5. Theorems** | [Theorems](core/Theorems/) | All formal theorems across the 9 Problem Families, `Witnesses/`, pluggable `Instances/`, and unified Pareto synthesis `Frontiers.lean` + `Frontiers/{Core,Bridge,OpenClaims}.lean` (see below). |
| **6. Atlas** | [Atlas](core/Atlas/) | Pure computable `Atlas/Schema.lean` (`Init` + `Problems.Taxonomy` only, 0 axioms) and compile-time-resolved `Atlas/Registry.lean` (plus pluggable `Atlas/Instances/<Task>.lean`) feeding `lake exe certify_atlas`. |
| *(vendored)* | [vendors](vendors/) | Narrow, provenance-recorded ports (`StatLean`, `SLT`, `StatsMLlib`, Hironaka bridges). |

## Organization of `formal/core/Theorems/`

| Folder | Family / Role | Highlights |
| --- | --- | --- |
| [Identifiability](core/Theorems/Identifiability/) | Problem Family 1 | Structural identifiability and uniqueness up to equivalence. |
| [Approximation](core/Theorems/Approximation/) | Problem Family 2 | Expressivity, depth separation, linear readout rank, sequence-architecture separations. |
| [Landscape](core/Theorems/Landscape/) | Problem Family 3 | Analytic RLCT, normal-crossing singularities, MLP batch landscape bounds. |
| [Optimization](core/Theorems/Optimization/) | Problem Family 4 | Balanced & plateau gradient flows, joint PL convergence, sharpness descent, preconditioned/spectral GD, ICL linear attention GD, stopping rules. |
| [Representation](core/Theorems/Representation/) | Problem Family 5 | Feature learning advantage, continuous feature learning, multi-step spectral bias, attention ablation. |
| [Generalization](core/Theorems/Generalization/) | Problem Family 6 | Excess risk, PAC-Bayes, covering/complexity, stability transfer, without-replacement, surrogate calibration, generative modeling, ridge/kernel/MLP/CNN/transformer & trajectory generalization. |
| [Robustness](core/Theorems/Robustness/) | Problem Family 7 | MLP Lipschitz bounds, attention logit stability, deep residual scaling. |
| [Limits](core/Theorems/Limits/) | Problem Family 8 | Minimax lower bounds, CSQ/SQ/fixed-feature limits, symmetric label-noise lower bounds. |
| [Bridge](core/Theorems/Bridge/) | Problem Family 9 | White-box checkers, local-to-global & black-box testers (`Testers/`), sampling shift testing, adaptive thresholds, fixed-$\theta$ & trained-learner near transfer, coupled empirical certificates, impossibility limits. |
| [Witnesses](core/Theorems/Witnesses/) | Non-vacuity & Minimality | Tier-A `Witnessed`/`WellPosedWitnessed` region proofs (`CoreSetting`, `Expanded`, `CoreDL`) and drop-one minimality countermodels (`Countermodels`, `Minimality`). |
| [Instances](core/Theorems/Instances/) | Pluggable Task Labs | Research task instances (`ModArith/`, `SparseParity/`) explicitly separated from general DL counts in the Atlas. |
| [Frontiers.lean](core/Theorems/Frontiers.lean) | Unified Frontier | Re-exports `Frontiers/{Core,Bridge,OpenClaims}.lean`: Pareto-maximal `TheoremFamily`s, kernel-checked Dominance DAG, Bridge frontier, and all 11 zero-`sorry` `OpenClaim`s. |

## Honesty Rules

- Strictly zero `sorry` and strictly `{propext, Classical.choice, Quot.sound}` (`lake env lean --run tools/audit_axioms.lean`).
- Zero `native_decide`, `unsafe`, `partial`, `@[implemented_by]`, or `@[extern]` inside `formal/core/`.
- Existing statements are locked (`tests/regression/check_statement_lock.py`), anti-hollowness is gated (`tests/regression/statement_gate.py --fail formal/core/Theorems formal/core/Atlas`), and every public theorem is judged by `lake comparator`. See [docs/contributing/README.md](../docs/contributing/README.md).
