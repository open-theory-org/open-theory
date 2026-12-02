# OpenTheory Repository Audit & Gap Analysis (`AUDIT.md`)

**Status:** Specification v1.0 (Approved & Active — incorporating all 4 independent reviews) · **Date:** 2026-12-02 · **Audited commit:** `bd30030` (`main`)  
**Scope:** Full read-only audit of `/Users/matthieu/OpenTheory/open_theory` against the consolidated handover specification (*Mathematical foundations and Codex handover*, 2 December 2026), recovered conversation transcript (exchanges 1–50, controlling correction from exchange 46), and four independent adversarial reviews (`docs/design/reviews/`).

> **Executive Summary.** The existing repository is far more advanced than the handover document assumed. It already contains **311 `.lean` files (68,688 lines), 4,682 proved `theorem`/`lemma` declarations, 2,539 `def`/`abbrev` declarations, 0 `sorry`s, 0 custom axioms**, a six-axis `Assumptions.Setting` schema with proved standard-Borel canonical noise forms, a closed typed neural-architecture grammar (`Models.Grammar.Arch`), a Lean metaprogramming enumerator (`tools/atlas/Enumerate.lean`) generating 1,454 Mathlib/TorchLean assumption primitives and 2,651 kernel-checked inclusions, a property-testing `Bridge`, a kernel-verified certificate pipeline (`ot_kernel`, `CertifiedDigits`), and a sandboxed 6-checker `lake comparator` CI gate.
>
> However, the repository currently **lacks systematic generative foundations for propositions, contexts, conjectures, and compositional deduction**, suffers from **three fragmented schemas** (`Assumptions.Setting` vs. hard-coded `T1`–`T4` atlas vs. untyped prose `atlas/programme/`), leaves **92% of `Theory/` and 100% of `Assumptions/Generated/` disconnected from `Setting`**, and contains **verified integrity bugs, junk-value traps, and parser/gate holes (`B1`–`B7`)** documented below. Rework must **preserve and unify** this existing formal base rather than rewriting from scratch.

---

## 1. Inventory of Existing Assets to Preserve

### 1.1 Lean Formalization (`formal/`)

Toolchain pinned in `lean-toolchain:1`: `leanprover/lean4:v4.35.0`.  
Layer DAG enforced by `tests/regression/check_layers.py:18` and `lakefile.lean:17`:  
`Checks → Foundations → Models → Assumptions → Properties → Theory → Bridge → Scopes → Specs` (`Checks` imports only `Init`, `Std`, `Checks.*`).

| Segment | Files | Lines | Theorems/Lemmas | Defs/Abbrevs | Types | `sorry` | Uses `Setting` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `formal/OpenTheory.lean` | 1 | 163 | 0 | 0 | 0 | 0 | 0 |
| `formal/core/Checks/` | 5 | 356 | 0 | 35 | 3 | 0 | 0 |
| `formal/core/Foundations/` | 17 | 2,423 | 148 | 49 | 5 | 0 | 0 |
| `formal/core/Models/` | 26 | 5,345 | 262 | 268 | 18 | 0 | 0 |
| `formal/core/Assumptions/` (handwritten) | 13 | 3,554 | 192 | 239 | 4 | 0 | 4 |
| `formal/core/Assumptions/Generated/` | 120 | 23,402 | 2,651 | 1,454 | 0 | 0 | 0 |
| `formal/core/Properties/` | 2 | 62 | 0 | 5 | 1 | 0 | 0 |
| `formal/core/Theory/Pillars.lean` | 1 | 172 | 6 | 12 | 1 | 0 | 1 |
| `formal/core/Theory/Regions/` | 5 | 550 | 25 | 0 | 0 | 0 | 5 |
| `formal/core/Theory/Function/` | 3 | 1,446 | 47 | 14 | 0 | 0 | 0 |
| `formal/core/Theory/Representation/` | 4 | 599 | 27 | 10 | 0 | 0 | 0 |
| `formal/core/Theory/Learning/` | 23 | 5,235 | 219 | 74 | 3 | 0 | 0 |
| `formal/core/Theory/Training/` | 42 | 12,229 | 535 | 151 | 4 | 0 | 0 |
| `formal/core/Bridge/` | 17 | 3,893 | 173 | 49 | 0 | 0 | 8 |
| `formal/core/Scopes/` | 2 | 144 | 5 | 5 | 2 | 0 | 0 |
| `formal/core/Specs/` | 10 | 1,329 | 83 | 19 | 6 | 0 | 1 |
| `formal/vendors/{FoML,StatLean,SLT}` | 16 | 5,230 | 192 | 56 | 0 | 0 | 0 |
| `formal/certificates/CertifiedDigits/` | 4 | 2,556 | 117 | 99 | 0 | 0 | 0 |
| **Total** | **311** | **68,688** | **4,682** | **2,539** | **47** | **0** | **19** |

**Reusable crown jewels (must not be lost or broken):**
1. **Six-axis learning-system core (`formal/core/Assumptions/`):**
   - `Basic.lean:46–138`: Universe-polymorphic `Algorithm D U Θ`, `Setting X Y O Θ U n`, `dataLaw`, proved disintegration `exists_population_task`, `Region`, `Holds`, `Holds.mono`, `Holds.inter`, and StatLean-backed `risk`, `empRisk`, `classRisk`, `bayesRisk`.
   - `Canonical.lean:48–335`: Proved standard-Borel noise representations (`population_canonical`, `task_canonical`, `example_canonical`, `sampling_canonical` requiring `[IsProbabilityMeasure S]`, `sampling_noise_canonical`, `exists_iid_iff_exists_chain`).
   - `Logic.lean:38–238`: `OpenTheory.Assumptions.Region.satisfies`, 6 axis projections, `Region.pullback`, `Task.ViaNoise`, and 15 `OpenTheory.Assumptions.Holds.*` logical composition lemmas.
   - `Extensions.lean:127–654`: `StreamSampling` (Ionescu–Tulcea), `RandomSizeSampling` (`Σ n, Fin n → X × Y` + stopping times), and `AdaptiveProtocol` — all proved in Lean.
   - `Near.lean` + `Bridge/` (17 files, 173 thms): Local-to-global testers (`Linearity`, `LinearityZMod`, `Junta`, `Invariance`, `Lipschitz`), Hoeffding `Tester.locate`, two-sample IPM `Bridge.Sampling`, `OpenTheory.Bridge.Holds.near` (fixed-parameter deterministic-task transfer, with non-vacuity witness `exampleSetting_mem`), no-go limits (`mixtureOfIID_undetectable'`, `untestable_of_ae_eq`), and end-to-end chains (`Bridge/Demo/`).
2. **Closed typed architecture grammar (`formal/core/Models/Grammar/`, 14 files, 224 thms) & Optimizer wrappers (`Foundations/Optimization/Optimizers.lean`):**
   - `Syntax.lean:129–196`: Point-free inductive `OpenTheory.Grammar.Arch : List Shape → List Shape → List Shape → Type 1` over closed `Grammar.Atom`, `DAG.Var`, cartesian monoidal combinators, `ParamMap`, `scan`, 17 TorchLean architectures proved equal to TorchLean specs, and proved `PiecewiseAffine`/`PositivelyHomogeneous` theorems (`Properties.lean`).
   - `Foundations/Optimization/Optimizers.lean`: Already wraps TorchLean SGD, Momentum, Adam, and AdamW — should be lifted directly into `Assumptions/Generative/` in M2.2 rather than rebuilt from scratch (`DL-11`).
3. **Substantive proved learning & training theory (`formal/core/Theory/`):**
   - `Theory/Training/Singular/*` (19 files, 249 thms): Real-analytic resolution of singularities via `hironaka` → Watanabe's rational RLCT theorem (`AnalyticRLCT.lean`) + full reduced-rank regression gradient-flow plateau vs. Bayes tower (`PlateauEndToEnd.lean`, `BalancedPlateau.lean`, `StoppingRule.lean`).
   - `Theory/Training/Dynamics/*` (18 files, 281 thms): Nonlinear 2-layer MLP GD single/batch trajectories, linearization gaps, contractive envelopes, local sharpness, PL convergence, deep residual scaling, attention stability/ablation. *(Note `DL-11`: several files carry narrow 1-step/1D/frozen hypotheses, e.g., `MuPScaling.standard` is an $O(1/m)$ kernel step, `FeatureLearningAdvantage` is 1-step/1-input/1D-ridge, `GradientFlow` assumes `derivL ≤ 0`, `InContextRetrieval` assumes per-step logit separation — M2.3 MUST expose these exact premises mechanically in `SeedTheory`!)*
   - `Theory/Learning/*` (23 files, 219 thms): Finite-class Hoeffding, covering/ball-cover, Catoni PAC-Bayes, Occam binomial, ridge/kernel-ridge risk, `TrajectoryGeneralization`, `ConvolutionalGeneralization`, `TransformerGeneralization`.
4. **Verification, Comparator, Blueprint & Certificate Infrastructure:**
   - `verifier/backends/formal/audit_axioms.lean` (`openTargets = []`: zero `sorryAx` permitted on `OpenTheory.*`).
   - `verifier/backends/formal/kernel_check.lean` (`ot_kernel`: core-only kernel reduction via `env.addDeclCore` + `Checks.Budget` 512 MiB guard) and `ot_check.lean` (compiled lane, never labelled `verified`).
   - `verifier/backends/formal/comparator/` + `.github/workflows/comparator.yml`: Sandboxed (`bubblewrap`) `lake comparator` replay against `base` (`--paranoid` 6-checker replay on `main`), metadata locks, and two-PR rule (D5).
   - `blueprint/src/content.tex` (7,835L, 646 nodes, 587 verified, 5,610 `\lean{}` refs, 1,302 `\uses{}` edges, 0 cycles), `specs/` (84-cell matrix with 46 proved `n/a` cells in `Specs/Cells.lean`, 9 claims), `catalog/` (11 methods, 5 guarantees), `interfaces/mcp/` (6 stdio tools).
   - `tools/atlas/Enumerate.lean` (1,143L) + `tools/atlas/generate.py` (492L): Legacy unary-predicate extractor for Mathlib + 23 TorchLean modules (kept strictly for legacy generated-atlas maintenance; replaced for generative signature/rule extraction by context-directed `SpecializeSig.lean`, `LT-7`).

### 1.2 Live Local Verification Results (2026-12-02)

Executed in workspace during this audit:
- `check_layers.py`: **PASS** (9 layers verified).
- `check_lean_decls.py`: **PASS** (all 5,610 `\lean` names exist).
- `check_catalog.py`: **PASS** (11 methods: 8 verified, 1 specified, 2 experimental; 5 guarantees).
- `check_atlas.py`: **PASS** (199 hand primitives, 71 relations, 4 instances, 41 theorems, 16 bridge cards; 1,454 generated primitives, 2,651 generated inclusions; 13 Mathlib laws covered).
- `check_specs.py`: **PASS** (3 models, 4 properties, 3 domains, 9 claims).
- `check_references.py`: **PASS** (57 citations → 61 `references.bib` entries).
- `check_statement_lock.py`: **PASS** (statements unchanged since `origin/main`).
- `unittest` (`tests/regression` + `tests/unit`): **PASS** (67 + 16 = 83 tests).
- **Local Lean build / `audit_axioms.lean`:** **BLOCKED locally** — `lean-toolchain` requires `leanprover/lean4:v4.35.0`, whereas the local machine currently has `v4.11.0` and `v4.34.0` installed (`elan toolchain list`) and downloading `v4.35.0` failed with `curl [60] SSL certificate problem: unable to get local issuer certificate`. Local `.lake/build` artifacts date from Nov 1 (`v4.34.0`). Lean compilation of `v4.35.0` must therefore run after fixing local elan CA certs / installing `v4.35.0`, on GitHub Actions CI, or on a remote `gcloud` build VM.

---

## 2. Library Compatibility & Dependency Audit

| Library | Source / Pinned Revision | License | Compatibility on `v4.35.0` | Actual Usage & Issues |
| --- | --- | --- | --- | --- |
| **Mathlib** | `leanprover-community/mathlib4` @ `56a00585` | Apache-2.0 | Pinned & CI-verified | Primary foundation. **Verified reusable asset (`MS-8`):** pinned Mathlib **already provides `InformationTheory.klDiv`** (`Mathlib/InformationTheory/KullbackLeibler/{Basic,ChainRule,DataProcessing,KLFun}.lean` — `ℝ≥0∞`-valued KL divergence, Gibbs' inequality, chain rule, and data-processing inequality!) AND `SignedMeasure.totalVariation` (`Jordan.lean:460`). Only Pinsker + `tvDist` probability wrapper + Wasserstein $W_2$ need additive lemmas in `Foundations/`. |
| **TorchLean** | `lean-dojo/TorchLean` @ `1c08e752` | Upstream | Pinned & CI-verified | Used in 16 handwritten + 6 generated files (`Models/Grammar`, `Models/Torch`, `Attention`, `Foundations/Optimization/Optimizers.lean`). **Constraint:** pins `Type 0` scalars (`ℝ`); `Enumerate.lean` only loads 23 explicitly listed `NN.*` modules. |
| **Hironaka** | `resolutionorg/hironaka` @ `044d89c9` (`v4.35.0`) | Upstream | Pinned & CI-verified | Narrow import (`Hironaka.Resolution.Standard.Analytic`) in `Theory/Training/Singular/Resolution.lean`. |
| **StatLean** | Vendored `formal/vendors/StatLean` (`d41b0bb4`, 8 files) | Apache-2.0 | Ported & CI-verified | Core risk/sample definitions (`sampleLaw`, `risk`, `empRisk`, `bestRisk`, `finiteClass_measure_uniformDeviation_le`). **Gap:** 0 declarations extracted by `Enumerate.lean` (and `Enumerate.lean`'s unary `Prop` filter cannot handle `StatLean`'s value-returning or dependent defs — requires `SpecializeSig.lean`, `LT-7`). |
| **SLT** | Vendored `formal/vendors/SLT` (`d0f506f0`, 4 files) | Apache-2.0 | Ported & CI-verified | Matrix perturbation (`davisKahan_spectralProjection_hdp`, Weyl). **Gap:** 0 declarations extracted by `Enumerate.lean` (requires `SpecializeSig.lean`, `LT-7`). |
| **FoML** | Vendored `formal/vendors/FoML` (`db9f1871`, 4 files) | MIT | Ported & CI-verified | **Redundant / dead weight:** imported by only 1 file (`Theory/Learning/StatisticalBridge.lean`) solely for 6 symbols and one 5-line `linarith` lemma already in `StatLean` and `Theory/Pillars.lean:123`. |
| **Historical handover leads not pinned** | `StatsMLlib`, `Optlib`, `NTK-Lean`, `DLN Dynamics`, `AI4SLT`, `FormalSLT`, `Loogle`, `LeanConjecturer`, `QuickSpec`, `Hipster` | Unverified | **Not installed / unverified** | Per handover Section 6, treat strictly as unverified external leads. Note `plausible`, `aesop`, `Qq`, `batteries`, `importGraph`, `leansqlite`, `Cli` are already transitively pinned in `lake-manifest.json` (`plausible` runs strictly on finite computable types, `LT-15`). |

---

## 3. Structural Gaps Against the Generative-Foundations Vision

1. **Gap 1 — No Formal Bounded Grammar or Exhaustive Generator ($G_{k,b} = \mathcal{P}_{k,b}$):** `tools/atlas/Enumerate.lean` extracts only unary predicates and single-object binary edges; there is no deep-embedded syntax, positive `size`, bounded enumerator, or Lean completeness proofs.
2. **Gap 2 — Split Assumption vs. Theorem Space:** `atlas/assumptions/` + `Assumptions/Generated/` (unary predicates), `atlas/theorems/` (41 cards hard-coded to `T1`–`T4`), and `atlas/programme/` (76 prose targets) are separate; proved conclusions cannot feed back into the assumption side of downstream sequents.
3. **Gap 3 — Hard-Coded Pillar/`T1`–`T4` Taxonomy Violates Controlling Correction:** `check_atlas.py:95–110,450–453,875–888,1292–1295`, `Pillars.lean:4–64`, and `export_blueprint.py:94–106` hard-code `T1`–`T4` × 4 modalities as mandatory partitions and literature-fit gates. Empirical proof of failure inside the repo: `atlas/literature/colt-open-problems.toml` records a **9.8% fit rate** (4 fit, 37 misfit: 33 `setting`, 3 `modality`, 1 `quantity`, plus 34 outside), with 7 structural needs in `needs.toml`.
4. **Gap 4 — Three Fragmented Schemas:** Fixed-$n$ `Assumptions.Setting` (6 axes, no parameterization/init/eval/flow/singular/representation separation) vs. 120 `Assumptions/Generated/` files (23,402L, 34% of `formal/` LOC, **0 `Setting` usage, 0 downstream imports, 0/1,454 covered by theorems**) vs. untyped prose TOML `atlas/programme/` (11 facets × 24 capabilities × 11 profiles × 24 forms × 7 modes, 0 Lean checking).
5. **Gap 5 — 92% of Proved `Theory/` & Most `Specs/` Disconnected from `Setting` + Model Fragmentation:** Only 6/78 `Theory/` files and 1/10 `Specs/` files touch `Setting`; `Theory/Regions/` has 0 T2 and 0 T3 theorems; `Assumptions/Algorithm.lean` is only 63L (6 primitives); 5 disconnected neural-network types exist in `Models/`; `Assumptions/Instances/ModularAddition.lean:38` fixes the *known* addition map `(a, b) ↦ a + b` rather than unknown relabelling $f^*_\pi$.
6. **Gap 6 — Missing Context Extension DAG, Dependent Indexing, & Automated Compositional Deduction:** Flat untyped region lists lose parameter bindings, quantifier alternation, and multi-scale limit order; no structural extension DAG or Lean-certified compositional rule engine exists.

---

## 4. Verified Bugs, Junk-Value Traps, Parser Holes & Policy Contradictions (`B1`–`B7`)

| ID | Severity | Location | Verified Finding | Required Fix |
| --- | --- | --- | --- | --- |
| **B1 (Expanded)** | **Critical (Soundness)** | `tests/regression/check_atlas.py:261–271, 387–388`; `formal/core/Assumptions/Generated/PredEdges/MeasureTheory.lean:281–315`; `atlas/assumptions/*/generated/*.toml` | **Two-part soundness bug (`AUDIT` + `ML-6` + `MS-9`):** (a) `check_atlas.py:388` silently drops `imp.get("condition")` on **229 of 2,651** conditional generated `PredEdges` (treating e.g. `SatSetEqOn → SatAnalyticOn` and `SatMeasureAbsolutelyContinuous → SatMeasureMutuallySingular` as unconditional in `closure()`!). (b) Even **unconditional** generated `PredEdges` (zero `condition` field in TOML!) silently require **strictly stronger ambient typeclasses** (e.g., `SatMeasureIsAddHaarMeasure → SatIsUnifLocDoublingMeasure` requires `[NormedSpace ℝ E] [FiniteDimensional ℝ E]`; `SatMeasureInnerRegular → SatMeasureInnerRegularWRT` adds `[R1Space α] [OpensMeasurableSpace α]`) AND sometimes **transform predicate arguments** (`satMeasureIsEverywherePos` shifts `s` to `μ.everywherePosSubset s`)! | Exclude BOTH conditional edges AND extra-typeclass / arg-shifting edges from unconditional `closure()` in M0.1; capture exact `reqStructs` + argument unification in `SpecializeSig.lean` (M2.1). |
| **B2** | **High (Honesty)** | `tests/regression/check_atlas.py:467–473` | `region_lean = "statement"` only regex-checks whether each primitive's short name appears anywhere before `:=`/`where` in the Lean text — does not verify `Setting`, `Holds`, or semantic alignment. | Replace with Lean `.olean` verifier `CertifyGraph.lean` in the new registry (zero Python in TCB, `LT-13`, `ML-11`). |
| **B3 (Expanded)** | **High (Audit & Reachability)** | `lakefile.lean:11–23`, `formal/OpenTheory.lean`, `verifier/backends/formal/audit_axioms.lean:39, 51–57` | (a) `«Core»` is not a `@[default_target]`, and `Checks.{Budget,MLP,Registry}` are NOT transitively imported by `formal/OpenTheory.lean`, so both `lake build` and `audit_axioms.lean` skip them. (b) `audit_axioms.lean:52` checks string prefix `"OpenTheory"` (missing trailing dot; skips non-`OpenTheory` helpers) and `line 56` silently skips `info.isUnsafe` declarations (`LT-12`, `LT-16`). | Import `Checks.Budget` in `formal/OpenTheory.lean`; harden `audit_axioms.lean` in M0.2 to audit by defining local module (`env.getModuleIdxFor?`) and fail on user `unsafe` decls in `Core`; add transitive-import reachability check to `check_layers.py`. |
| **B4** | **Medium (Policy)** | `catalog/methods/packed-mlp-kernel-inference.toml:3,7`, `plateau-stopping-rule.toml:3,6` | Marked `verified` / `specified` while declaring `repository = "open-theory-org/open-theory-research"`, contradicting the `open-theory-research ⇒ experimental` policy. `check_catalog.py` fails to enforce this rule. | Move verified/specified producers to `open-theory-methods` (or clarify policy) and enforce in `check_catalog.py` (M0.3). |
| **B5 (Expanded)** | **High (Lock / Gate Holes)** | `interfaces/mcp/opentheory_mcp/lean_source.py:13–25, 117–121, 211, 223–232`; `formal/core/Theory/Regions/Statistics.lean:79`; `tests/regression/statement_gate.py:40–44, 116–178`; `interfaces/mcp/opentheory_mcp/tools.py:324–339` | (a) `lean_source.py` does not support `foo.{u}`, `mutual ... end` (`end` pops `namespace`!), `«…»`, `scoped`/`local`, equation-style theorems, AND **has a live lock bypass on `catoni_pacBayes` (`Statistics.lean:79`)** where `top_level_assign` stops at `letI ... :=`, leaving the entire conclusion unlocked (`LT-12`)! (b) `statement_gate.py:159, 165` silently checks **0 files** when passed directories, fails to mask comments, and triggers false positives on required `∃` witnesses (`trivial-exists`), `closure` theorems (`bundle`), and `Bool`+`rfl` lemmas (`flag-compiler`) (`LT-10`). (c) MCP `audit_repository` omits `check_layers`, `check_atlas`, `check_specs`, `check_references`. | Enforce strict Lean syntax invariants in `SPEC.md §1`; patch `statement_gate.py` & `lean_source.py` in M0.3 (under `CODEOWNERS`); run `statement_gate.py` in report mode until patched. |
| **B6** | **Medium (Drift)** | `README.md:6`, `docs/architecture/{repository,dependency-status}.md`, `formal/README.md`, `docs/atlas.md`, `docs/PLAN.md`, `specs/certificates/schema.json`, `atlas/bridge/README.md` | Stale `v4.34.0` refs vs `v4.35.0`; missing `Bridge` in 9-layer docs; stale "3 modalities / 12 pairs"; `docs/PLAN.md` Oct 31 credit-model conflict; `schema.json` missing claim types; `atlas/bridge/README.md` omits `architecture`; local Mac elan missing `v4.35.0` due to SSL CA error. | Reconcile all stale docs/schemas in M0.3 (explicitly marking `T1`–`T4` / 4-modality docs as *legacy descriptive projection*, `DL-10`); restore `v4.35.0` build in M0.4. |
| **B7 (New)** | **High (Math Junk Values)** | `formal/core/Assumptions/{Basic,Objective,Sampling,Task}.lean`; `formal/core/Theory/Regions/ZeroOne.lean:109–114` | Verified mathematical junk-value traps in existing locked primitives (`MS-3`, `MS-4`, `MS-9`): (a) `Setting.risk`/`bayesRisk` use Bochner `ℝ`-integrals (`0` when non-integrable, corrupting `bayesRisk` on Cauchy+Squared) & `ℝ`-valued `sInf` (`sInf ∅ = 0`); (b) `Algorithm.step` is an unmeasurable map (`Measure.map` returns `dirac Classical.ofNonempty` when non-`AEMeasurable`, and `init = 0` makes `TrainsTo`/`Generalizes` hold vacuously); (c) `Objective.LogLoss` uses `Real.log` (`-Real.log 0 = 0`, `-Real.log (-x) = -Real.log x`); (d) `Sampling.WithoutReplacement` collapses to `0` measure when `n > Nat.card X` (or lacks `[MeasurableSingletonClass X]`); (e) `Sampling.Contaminated` & `Task.SymmetricLabelNoise` lack `ε, η ≤ 1` guards; `SelectionBiased` collapses to `0` if `∫⁻ sel ∂ρ ∈ {0, ⊤}`. | Preserve locked definitions untouched, and fence ALL of them in `Assumptions/Generative/` via `WellPosedSetting` / `MeasurableAlgorithm` / `ennRisk` (`ℝ≥0∞`) / `PMF`-cross-entropy / explicit parameter guards (`FOUNDATIONS.md §2.1`). |

---

## 5. Open Decisions Needed From User Before Implementation

1. **`v4.35.0` Build Environment (M0.4):** Should Lean `v4.35.0` builds run locally (after fixing macOS CA certificates for `elan`), on GitHub Actions CI, or on a designated `gcloud` build VM?
2. **`CODEOWNERS`-Protected Milestone 0 Maintenance:** Confirm approval to open a targeted M0 hygiene PR covering `CODEOWNERS`-protected paths (`tests/regression/{check_atlas,check_layers,statement_gate}.py`, `verifier/backends/formal/audit_axioms.lean`, `interfaces/mcp/opentheory_mcp/lean_source.py`, and reconciling root `AGENTS.md` from `docs/design/AGENTS.reconciled.md`).
3. **Strategic Alignment with `docs/PLAN.md`:** Confirm whether the generative-foundations architecture (`FOUNDATIONS.md` / `SPEC.md` / `ROADMAP.md`) supersedes or runs in parallel with the 2026-10-31 credit-model certification track in `docs/PLAN.md`.
4. **Timing of Legacy `T1`–`T4` Gate Demotion (`DL-10`, `ML-14`):** Specification v1.0 recommends keeping legacy `check_atlas.py` passing during M1 while `atlas/graph.json` proves itself, then demoting `check_atlas.py`'s mandatory `T1`–`T4` / 4-modality literature-fit gate in M2/M4 once `atlas/graph.json` replaces `atlas/atlas.json` as primary. Confirm whether you agree with that phased retirement or prefer immediate demotion in M0/M1.
5. **Disposition of `formal/vendors/FoML`:** Keep untouched for zero statement-lock breakage (and forbid importing it in new code), or schedule deprecation under a `statement-change` PR? (*Recommendation:* Keep untouched; do not import in new code.)
