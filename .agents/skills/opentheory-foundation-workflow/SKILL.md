---
name: opentheory-foundation-workflow
description: >-
  Operational runbook for OpenTheory contributions: pre-flight PR hygiene,
  full local Lean/engine/atlas verification (including `run_engine.py`),
  Layer 2 Atlas Engine soundness checks, and adding Layer 3 pluggable task
  instances via `AtlasMeta.lean` with zero edits to `tools/generative/`.
  Use when preparing a PR, modifying `tools/generative/Engine/`, adding
  general theory/Bridge modules, or plugging in a new task instance.
---

# OpenTheory Foundation Workflow

Concise procedure for clean, kernel-sound, Comparator-compatible contributions to OpenTheory (see [AGENTS.md](../../../AGENTS.md) for governing invariants).

## 1. Pre-Flight PR Hygiene

1. **Branch off latest `origin/main`** and keep each PR focused on a single concern.
2. **Isolate dependency/toolchain diffs**: NEVER bundle changes to `lean-toolchain`, `lakefile.lean`, or `lake-manifest.json` into formal theory, engine, or atlas PRs. `verifier/backends/formal/comparator/prepare.py` intentionally rejects those diffs on PRs so maintainers review them by hand. Land dependency bumps alone first and wait for `--paranoid` Comparator on `main`.
3. **Follow the zero-`sorry` two-PR Comparator workflow** for credited proofs (`\leanok` proofs or `verified` catalog entries):
   - **PR 1**: Land fully proved Lean code (zero `sorry`) + statement-only `\leanok` in `blueprint/src/content.tex`.
   - **PR 2**: Add `\leanok` inside `\begin{proof}` + `% proved-by:` so `lake comparator` replays against `base`.
4. **Respect statement lock & parser safety**:
   - Never modify an existing Lean statement (`tests/regression/check_statement_lock.py`); only text after `:=` may change.
   - Inside `formal/core/`: forbid `sorry`, `native_decide`, `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`; avoid `Σ` as identifier, `foo.{u}`, `mutual ... end`, `«…»`, unparenthesized top-level `let`/`letI` in statements, equation-compiler theorems, and `scoped`/`local` on locked declarations.
5. **Respect natural-folder & anti-bloat discipline**:
   - Keep existing proved `Theory/Generative/` declarations locked in place.
   - Place **new** general theorems in `Theory/Learning/`, `Theory/Training/`, `Theory/Representation/`, `Assumptions/`, or `Bridge/`—never under `Generative/`.
   - Place **new** task instances under `{Assumptions,Theory,Bridge,Specs}/Instances/<Task>/`.
   - Connect theorems to canonical vocabulary (`Setting`, `WellPosedSetting`, `Contexts`, `Optimizers`, `Models.Grammar.Arch`, `Bridge`); target the Open Frontier, `[L_R, U_R]` sharp brackets, drop-one minimality countermodels, and Tier-A witnesses rather than thin one-line Mathlib wrappers.

## 2. Full Local Verification Sequence

Run the commands that cover your touched layers (for full Lean/engine/atlas PRs, run the entire sequence):

```bash
# 1. Lean build & axiom audit (strictly {propext, Classical.choice, Quot.sound})
lake build
lake env lean --run verifier/backends/formal/audit_axioms.lean

# 2. Layer 2 Engine incremental build & full certification pipeline
python3 tools/generative/run_engine.py build
# Run pipeline whenever formal/core/, manifests, or tools/generative/ changed:
python3 tools/generative/run_engine.py pipeline

# 3. Repository integrity, statement-lock, atlas & generative gates
python3 tests/regression/check_layers.py
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_catalog.py
python3 tests/regression/check_references.py
python3 tests/regression/check_specs.py
python3 tests/regression/check_atlas.py
python3 tests/regression/check_statement_lock.py
python3 tools/generative/coverage_gate.py
python3 tests/regression/check_generative.py
python3 tests/regression/statement_gate.py --fail \
  formal/core/Foundations/Generative formal/core/Assumptions/Generative \
  formal/core/Theory/Generative formal/core/Bridge/Generative formal/core/Specs/Generative
python3 blueprint/export_blueprint.py --check

# 4. Unit & regression suites
python3 -m unittest discover -s tests/regression -p 'test_*.py'
python3 -m unittest discover -s tests/integration -p 'test_*.py'
python3 -m unittest discover -s tests/unit -p 'test_*.py'

# 5. Preview what CI's lake comparator will judge (for proof/claim PRs)
python3 verifier/backends/formal/comparator/claims.py --base . --head . --out /tmp/claims
```

Validation check: every command must exit `0`, and `git diff --name-only origin/main..HEAD` must contain only files in your PR's declared scope.

## 3. Soundness Checklist for Layer 2 Engine Changes (`tools/generative/Engine/`)

Verify every invariant before committing any change to `tools/generative/Engine/` or `tools/generative/`:

- [ ] **Zero-Python TCB**: Python (`run_engine.py`, `deduce.py`, `views.py`, `coverage_gate.py`) never writes or stamps verified statuses in `atlas/graph.json`; `Engine/ComposeDAG.lean` reads ONLY `(id, contextId, steps)` proposal hints and discards Python status/axiom/tier fields.
- [ ] **100% task-agnostic**: Zero hardcoded task/instance names (`TASK_AGNOSTIC_FORBIDDEN_RE` in `check_generative.py`) and zero compile-time imports of `Theory/*`, `Bridge/*`, or `Specs/*` inside `tools/generative/`.
- [ ] **Pre-`evalConstCheck` manifest audit & Tarjan SCC (`Engine/KernelCert.lean`, `Engine/Discover.lean`)**: Every `AtlasModuleManifest` constant passes `auditManifestDecl` (computable, empty `levelParams`, standard axioms only) *before* `env.evalConstCheck`; every certified theorem, synthesized DAG (`sc.value ∪ sc.type`), and Tier-A witness (`value ∪ type`) passes `env.addDeclCore` + cycle-safe Tarjan SCC axiom audit restricted strictly to `{propext, Classical.choice, Quot.sound}`.
- [ ] **Single sequent-wide `AlphaState` (`Engine/Canonicalize.lean`)**: Canonicalize premises and conclusions under one shared sequent telescope with structural role tags—never per-atom alpha-renaming.
- [ ] **Hereditary Tier-A non-vacuity (`Engine/Witness.lean`)**: Unpack outer positive Horn branches (`unpackPositiveBranches`, halting at `False`/`¬ R`); allow ONLY Tier-A kernel-instantiated proof terms to set `proved-nonvacuous` (`nonvacuity_kernel_certified = true`), leaving unwitnessed theorems `proved-unwitnessed` in `missing_witness_queue[]`.
- [ ] **Bridge rule & countermodel `Expr` alignment (`Engine/BridgeClassify.lean`, `CertifyGraph.lean`)**: Every `AtlasBridgePropagationRule` has its `leanDecl` `Expr` shape checked against its claimed `AtlasBridgeStatus`; every drop-one countermodel passes `verifyCountermodelAlignmentMeta`.
- [ ] **Frontier, bracket & tag-stripping invariants (`Engine/Frontier.lean`)**: Exact 5-way frontier partition, `Cl(u) ⊄ Cl(v)` separation + antichain discipline, monotone `[L_R, U_R]` propagation, and 100% view identity after stripping descriptive tags (`T1`–`T6` / `T1`–`T4`).
- [ ] **Clean topological rebuild**: `python3 tools/generative/run_engine.py build --force` compiles all 10 modules (`Types` → `KernelCert` → `Canonicalize` → `Isolation` → `Discover` → `Witness` → `ComposeDAG` → `BridgeClassify` → `Frontier` → `M1Cert`) cleanly with zero root `lakefile.lean` edits.

## 4. Adding a Layer 3 Pluggable Task Instance (Zero Edits to `tools/generative/`)

Follow the reference pattern in `formal/core/*/Instances/ModArith/` and `Specs/Instances/ModArith/AtlasManifest.lean`:

1. **Create layered instance modules** obeying the 9-layer DAG (`Checks` → … → `Specs`):
   - `formal/core/Assumptions/Instances/<Task>.lean` (or `Instances/<Task>/`): define predicates/regions connected to `Assumptions.Setting`, `WellPosedSetting`, `Contexts`, or `Models.Grammar.Arch`.
   - `formal/core/Theory/Instances/<Task>/`: prove upper/lower bounds, Tier-A concrete non-vacuity witnesses (`witness_*`), drop-one minimality countermodels (`cm_*`), and explicit `Prop`-valued `OpenFrontier_*` conjectures.
   - `formal/core/Bridge/Instances/<Task>/`: add testers, transfer theorems, and Bridge certificates (`Bridge/`).
2. **Export a pure `AtlasModuleManifest`** at `formal/core/Specs/Instances/<Task>/AtlasManifest.lean`:
   - Import **only** `Foundations.Generative.AtlasMeta` (pure `Init`-only, zero `MetaM`/`unsafe`/`partial`/`sorry`).
   - Define `def atlasManifest : OpenTheory.Generative.AtlasModuleManifest` with `manifestId := "instance-<task>"`, `scope := .taskInstance "<task>"`, `coveredModules`, additive `contexts` (grafted onto Layer 1 `parentIds` such as `ctx_setting_wellposed` or `ctx_setting_iid`), plus `witnesses`, `countermodels`, `openFrontiers`, `bridgeCerts`, `bridgeRules`, `bridgeTransfers`, `specClaims`, `sharpBrackets`, and `recipes`.
3. **Wire transitive imports**: add imports for every new module—including `Specs.Instances.<Task>.AtlasManifest`—to `formal/OpenTheory.lean`.
4. **Verify zero engine edits & full certification**:
   - Confirm `git diff --name-only origin/main -- tools/generative/` is empty.
   - Run Section 2 (`lake build`, `audit_axioms.lean`, `run_engine.py pipeline`, `coverage_gate.py`, `check_generative.py`, `check_layers.py`, unit/regression tests).
   - Inspect `atlas/views/summary.md` and `atlas/views/audit-view.md` to confirm the instance is isolated under `task-instance[<task>]` and shrinks the Open Frontier or seals `[L_R, U_R]` brackets.
