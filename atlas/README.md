# atlas/

The **compact (~1–2 MB), Lean-kernel-certified 3-zoom Atlas** of OpenTheory ([docs/atlas.md](../docs/atlas.md), [docs/ARCHITECTURE.md](../docs/ARCHITECTURE.md)).

> **Zero-Python Trusted Computing Base (TCB):**
> All certified JSON and Markdown artifacts in `atlas/` are emitted directly by the native Lean executable **`lake exe certify_atlas`** (`tools/atlas_engine/{KernelAudit,CertifyAtlas}.lean`) from compiled `OpenTheory` `.olean`s and `formal/core/Atlas/{Schema,Registry}.lean` (plus any pluggable `formal/core/Atlas/Instances/<Task>.lean`). Python (`tests/regression/check_atlas.py`) only validates schema, SHA-256 digests, and coverage — it never stamps mathematical truth or axioms.

## Directory Layout (3-Zoom Artifacts)

| Path | Zoom | Description |
| --- | --- | --- |
| [summary.md](summary.md) | Zoom 1 · Human Summary | Deterministic Lean-emitted executive overview of all 9 Problem Families, core-vs-instance counts, open frontiers, Bridge matrix summary, and axiom health. |
| [strategic.json](strategic.json) | Zoom 1 · Strategic JSON | Global dashboard (~20 KB): 9 Problem Family summary cards, `core_general_dl` vs. pluggable instance breakdown, all first-class zero-`sorry` `OpenClaim`s, 6-element Bridge poset totals, and **SHA-256 integrity digests** for every Zoom 2 and Zoom 3 file. |
| `families/<family>.json` | Zoom 2 · Scientific JSON | 9 per-family files (`identifiability`, `approximation`, `landscape`, `optimization`, `representation`, `generalization`, `robustness`, `limits`, `bridge`): Assumption Lattice summary, quantifier-stratified Pareto Frontier, kernel-checked Dominance DAG (`Dominates`, `StrictlyDominates`, `DominatesVia`, `DomEquiv`), `[L_R, U_R]` sharp/open rate brackets, and **4 Open-Problem Frontiers** (`open_conjectures`, `quantifier_gaps`, `rate_bracket_gaps`, `bridge_gaps`). `families/bridge.json` additionally carries the **Systematic Bridge Matrix** (`Axis × Primitive × Access × Metric`). |
| [formal-index.json](formal-index.json) | Zoom 3 · Complete Formal Index | Compact (`Json.compress`) exhaustive index of **100%** of declarations in `formal/core/Theorems/**/*.lean`: fully qualified Lean name, module, role (`theorem-family`, `dominance-edge`, `open-claim`, `bridge-cert`, `witness`, `supporting-lemma`), and kernel-audited axioms. |
| [literature/](literature/) | External Stress-Test Corpus | Descriptive TOML corpora (`colt-open-problems.toml`, `telgarsky-dlt.toml`, `needs.toml`) measuring how much of the external literature the canonical vocabulary expresses. Never constrains the formal theorem space. |
| [programme/](programme/) | Research Planning Notes | Descriptive research-programme tracking files. Never constrains the formal theorem space. |

## Kernel Invariants Enforced by `lake exe certify_atlas`

Before writing (or when checking with `--check`), `CertifyAtlas` enforces 10 fatal invariants inside Lean:

1. **Pre-`evalConstCheck` manifest audit**: every `AtlasManifest` constant uses strictly `{propext, Classical.choice, Quot.sound}` with zero `unsafe`/`partial`/`extern`/`sorryAx`.
2. **100% `Theorems/` coverage & reachability**: every file under `formal/core/Theorems/**/*.lean` is transitively imported by `formal/OpenTheory.lean` and indexed in `formal-index.json`.
3. **Tarjan SCC axiom audit**: cycle-safe audit across every declaration in `Theorems.*` and `Atlas.*` forbidding `sorryAx` and non-standard axioms.
4. **Canonical spine grounding**: registered entries ground on `Objects`/`Assumptions`/`Problems`/`Foundations` with zero legacy root leakage.
5. **Kernel `env.addDeclCore` replay + head-constant Expr verification**: every registered `TheoremFamily`, dominance edge, `OpenClaim`, Bridge certificate/contract, and non-vacuity witness matches its claimed Lean type shape.
6. **Metadata cross-check**: manifest metadata (`family`, `observable`, `quantifier`, `modality`, `access`, `channel`, `isInstance`) matches the kernel `Expr`.
7. **`StrictlyDominates` acyclicity & Pareto antichain**: strict dominance edges form a DAG and `pareto_maximal` holds iff a theorem has zero incoming strict-dominance edges.
8. **Bridge poset & residual honesty**: certificates respect the 6-element `AccessModel` poset, and trained-learner transfers (`trainedStability`, `trainedPureDP`, `heldoutPosttrain`) carry non-empty `residualAssumptions`.
9. **Deterministic JSON & SHA-256 digests**: sorted canonical output with SHA-256 links from `strategic.json` to all Zoom 2 and Zoom 3 files.
10. **Byte-exact CI determinism (`--check`)**: re-renders in memory and fails on any byte difference against committed `atlas/`.

## Regenerating and Validating

Do not hand-edit `strategic.json`, `families/*.json`, `formal-index.json`, or `summary.md`. Regenerate and verify them via:

```bash
lake build
lake build certify_atlas
lake exe certify_atlas                  # emit 3-zoom atlas/
lake exe certify_atlas --check          # verify determinism & all 10 kernel invariants
python3 tests/regression/check_atlas.py # schema, SHA-256 digests, 100% Theorems coverage
```
