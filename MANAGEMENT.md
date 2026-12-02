# OpenTheory Swarm Management & Mac Mini Launch Runbook

**Full handover, change transcript, and architecture pivot specification:** [`docs/design/MACMINI_HANDOVER.md`](docs/design/MACMINI_HANDOVER.md)  
**Active handover branch (pushed):** `feat/generative-handover` *(direct push to `origin/main` requires PR + 3 CI checks via branch protection)*

---

## 1. Strategic Direction (Locked Across Sessions Before Launch)

**Keep M1 intact (do NOT delete `formal/core/*/Generative/`)** as the clean formal-logic/isolation foundation, and switch **M2–M5** to **Native Lean + Systematic Templates**:

- **Logic & checker:** Lean 4 itself (do NOT translate Deep Learning into `RawNode` de Bruijn ASTs).
- **Predefined formal building blocks:** Real Lean predicates on each axis (`Task`, `Population`, `Sampling`, `Architecture`, `Algorithm`, `Objective`), reusing Mathlib (`InformationTheory.klDiv`, `SignedMeasure.totalVariation`), TorchLean, Hironaka, `StatLean`, `SLT`, `Assumptions.Setting` + `WellPosedSetting`, and all 4,682 existing OpenTheory theorems directly.
- **Systematic claim space:** Predefined Lean claim templates over core observables (`risk`, `approxError`, `optError`, `genGap`, `Identifiable`, `minimaxLower`, `Bridge.Testable`, `Bridge.Untestable`, `Bridge.NearTransfer`) crossed with assumption regions.
- **Same rigor & UI:** Lean `MetaM` (`SpecializeSig.lean`) + `CertifyGraph.lean` (`env.addDeclCore`, 0% Python TCB) → exact same `atlas/graph.json`, Moore-closure lattice, Hasse treemaps, Bridge Overlay (`views.py`), and zero hard-coded `T1`–`T6` taxonomy limits.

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
