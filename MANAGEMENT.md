# OpenTheory Swarm Management & Mac Mini Launch Runbook

**Full handover, change transcript, and architecture pivot specification:** [`docs/design/MACMINI_HANDOVER.md`](docs/design/MACMINI_HANDOVER.md)  
**Active handover branch (pushed):** `feat/generative-handover` *(direct push to `origin/main` requires PR + 3 CI checks via branch protection)*

---

## 1. Strategic Direction (Locked Across Sessions)

**Keep M1 intact (do NOT delete `formal/core/*/Generative/`)** as the clean formal-logic/isolation foundation, and execute **Phases 0–2** under **Native Lean + Extensible Templates + Frontier/`[L_R, U_R]` Brackets + Composition**:

- **Logic & checker:** Lean 4 itself (do NOT translate Deep Learning into `RawNode` de Bruijn ASTs).
- **Predefined formal building blocks & composition:** Real Lean predicates on each axis (`Task`, `Population`, `Sampling`, `Architecture`, `Algorithm`, `Objective`), jointly-measurable `WellPosedSetting`/`ennRisk` (`isProbabilityMeasure_learningLaw`), `Models.Grammar.Arch` composition combinators + preservation laws, and Mathlib (`InformationTheory.klDiv`, `SignedMeasure.totalVariation`), TorchLean, Hironaka, `StatLean`, `SLT`, and existing OpenTheory theorems directly.
- **Open-world claim space & Frontier/Bracket compression:** Theorem zones emerge mechanically from Lean target symbols/observables (zero hard-coded `T1`–`T6` limits), compressed via **Frontier Tracking** (proved ceilings, disproved floors, zoomable open frontier) and quantitative **`[L_R, U_R]` sharp-rate brackets** pairing upper bounds with matching minimax/countermodel lower bounds.
- **Zero-Python TCB & 3 Linked Views + Audit Toggle:** Isolated abstract-`LocalContext` `SpecializeSig.lean` (argument-preserving canonical `prop_id`s, non-empty `req_typeclasses`) + `CertifyGraph.lean` (`env.addDeclCore` + `Meta.isDefEq` alignment, DAG synthesis, real `proved_subset_minimal`) → `atlas/graph.json` → **Assumption Space** (with composition recipes), **Theorem Space** (Frontier + `[L_R, U_R]` brackets), **Bridge Overlay**, and **Audit toggle** (`views.py`).
- **Phase 2 Dual-Task Validation Contract (reassess after Phase 2):**
  1. **Task 1 — Modular Addition mod prime `p`** (and relabelled `f*_π(a,b) = π(π⁻¹a + π⁻¹b mod p)`).
  2. **Task 2 — Composed Modular Arithmetic** `f_{p,q}(a,b) = ((a + b) mod p) mod q` for primes `q < p` (and relabelled form).
  3. **Across core axes:** 4 sampling regimes (`WithoutReplacement`, `IID`, `Contaminated`, `SelectionBiased`), 3 architectures (`MLP`, `Transformer`, `SSM` via `Models.Grammar.Arch`), inits & all 4 optimizers (`SGD`, `Momentum`, `Adam`, `AdamW`), proving **100% end-to-end predictive Master Theorems** (identifiability, expressivity/compute, multi-step training dynamics & convergence time `T`, internal Fourier/2-stage modular representations, generalization & matching lower bounds, Bridge testers & `NearTransfer`) inside the explicitly specified restricted tractable slice `R_solved`, with unrestricted deep nonlinear random-init grokking cleanly typed as `open` frontier nodes above it.

---

## 2. Pull & Pre-Flight on Mac Mini (Run Before Spawning Workers)

```bash
git fetch origin
git checkout feat/generative-handover
git pull origin feat/generative-handover

# Verify Lean v4.35.0 build, hardened axiom audit, and refresh M1 certified graph
lake build
lake env lean --run verifier/backends/formal/audit_axioms.lean
lake env lean --run tools/generative/CertifyGraph.lean atlas/graph.json
python3 tools/generative/views.py

# Verify all Python regression & unit suites
python3 tests/regression/check_layers.py
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_catalog.py
python3 tests/regression/check_atlas.py
python3 tests/regression/check_specs.py
python3 tests/regression/check_references.py
python3 tests/regression/check_statement_lock.py
python3 tests/regression/check_generative.py
python3 -m unittest discover -s tests/regression -p 'test_*.py'
python3 -m unittest discover -s tests/unit -p 'test_*.py'
```

> **Note on `check_generative.py`:** Before re-running `CertifyGraph.lean` + `views.py` above on `v4.35.0`, `atlas/graph.json` (15:43) and `atlas/views/` (15:46) are slightly behind the 16:05–16:34 hardening of `CertifyGraph.lean` / `views.py` / `check_generative.py` (source MacBook lacked `v4.35.0` due to local `elan` SSL cert error).

---

## 3. Coordinator Phase 0 (Complete Before Dispatching Swarm)

1. Confirm `lake build`, `audit_axioms.lean`, `CertifyGraph.lean`, `views.py`, and `check_generative.py` all pass green on Mac Mini (`v4.35.0`), then push and open the PR `feat/generative-handover` → `main` (satisfying branch protection's 3 required CI checks + `CODEOWNERS` review).
2. Update `AGENTS.md`, `docs/design/FOUNDATIONS.md`, `docs/design/SPEC.md`, and `docs/design/ROADMAP.md` to **Native Lean + Systematic Templates** for M2–M5 while explicitly **keeping M1 `Generative/` frozen and intact**.
3. Dispatch Tracks A–E below with disjoint file ownership.

---

## 4. Parallel Swarm Track Ownership (Disjoint Write Scopes)

| Track | Role | Exclusive Write Scope | Primary Objective |
| --- | --- | --- | --- |
| **A** | `MetaM` & Certifier Engineer | `tools/generative/SpecializeSig.lean`, `tools/generative/CertifyGraph.lean`, `formal/core/Specs/Generative/SeedTheory.lean` | Extract native Lean propositions/rules with exact typeclass guards from Mathlib/TorchLean/StatLean/SLT/OpenTheory; certify native Lean terms via `env.addDeclCore` into `atlas/graph.json`. |
| **B** | Contexts & Probability Architect | `formal/core/Foundations/Probability/`, `formal/core/Assumptions/Generative/{WellPosed,Contexts,Optimizers}.lean` | TV/Pinsker/Le Cam/Wasserstein reusing Mathlib `klDiv`; guarded `WellPosedSetting` primitives; L3 context families closing COLT misfits; wrap `Optimizers.lean`. |
| **C** | M3 Modular-Addition Theorist | `formal/core/Assumptions/Instances/RelabelledModularAddition.lean`, `formal/core/Theory/Generative/{FiniteWithoutReplacement,RelabelledModAdd,RelabelledModAddNeural}.lean`, `formal/core/Bridge/Generative/GroupLawTester.lean` | Orbit–Stabilizer $|\mathcal{H}_p| = p!/\varphi(p)$, without-replacement uniform bound, $\Theta(p\log p)$ distance-stratified recovery + $\Omega(p\log p)$ lower bound, $\pi$-invariant group-law tester, Fourier MLP & gauge equivariance. |
| **D** | Lattice Search & Views Engineer | `tools/generative/{deduce,views}.py`, `tests/regression/check_generative.py`, `tests/unit/test_generative_deduce.py` | Refactor `deduce.py` to native Lean prop IDs + `MetaM`-extracted rules; preserve Moore closure, subset-minimality, deterministic treemaps/DAGs, and 100% tag-invariance. |
| **E** | Witnesses, Countermodels & Bridge | `formal/core/Theory/Generative/{Witnesses,Countermodels}.lean`, `formal/core/Bridge/Generative/{Rules,Registry}.lean` | Hereditary non-vacuity witnesses, drop-one countermodels (`proved_subset_minimal`), and systematic `bridge_regions[]` / `bridge_transfers[]` coverage across the lattice. |

---

## 5. Worker Completion Gate (Mandatory Before Reporting Done)

Every worker MUST pass all of the following with **zero `sorry`s**, **zero statement edits on `origin/main`**, and **zero Python in the TCB**:

1. `lake build`
2. `lake env lean --run verifier/backends/formal/audit_axioms.lean`
3. `python3 tests/regression/check_layers.py` (100% reachability from `formal/OpenTheory.lean`)
4. `python3 tests/regression/check_statement_lock.py`
5. `python3 tests/regression/check_references.py`
6. `python3 tests/regression/statement_gate.py --fail <modified files>`
7. Relevant `unittest` + `check_generative.py` (for Tracks A/D/E)
