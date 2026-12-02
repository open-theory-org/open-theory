# OpenTheory Swarm Management & Mac Mini Launch Runbook

**Full handover, change transcript, and architecture pivot specification:** [`docs/design/MACMINI_HANDOVER.md`](docs/design/MACMINI_HANDOVER.md)  
**Handover branch:** `feat/generative-handover` (branched off `origin/main` @ `bd300304`)

---

## 1. Strategic Direction (Locked Before Launch)

We are pivoting from the Milestone 1 deep-embedded mini-FOL (`RawNode` + `enumFormExact` + `checkDeriv`) to **Native-Lean-First**:

- **Logic & checker:** Lean 4 itself (zero custom `RawNode` / `checkDeriv` for M2–M5).
- **Vocabulary & theorems:** Mathlib (`InformationTheory.klDiv`, `SignedMeasure.totalVariation`), TorchLean, Hironaka, `StatLean`, `SLT`, and OpenTheory's 4,682 proved theorems used *directly* as native Lean `Prop`s and lemmas.
- **OpenTheory's systematic layer on top:**
  1. Native L3 ML contexts & junk-value fencing (`WellPosedSetting` / `ennRisk`).
  2. Lean `MetaM` extractor (`SpecializeSig.lean`) reading exact typeclass & hypothesis guards straight from Lean `Expr`.
  3. Untrusted lattice/chaining search (`deduce.py`) + direct Lean kernel certification (`CertifyGraph.lean` via `env.addDeclCore`, 0% Python TCB).
  4. Systematic Bridge testability/transfer registry + single-source treemap/DAG views (`views.py`).

---

## 2. Pull & Pre-Flight on Mac Mini (Run Before Spawning Workers)

```bash
git fetch origin
git checkout feat/generative-handover
git pull origin feat/generative-handover

# Verify Lean v4.35.0 build & hardened axiom audit
lake build
lake env lean --run verifier/backends/formal/audit_axioms.lean

# Verify all Python regression & unit suites
python3 tests/regression/check_layers.py
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_catalog.py
python3 tests/regression/check_atlas.py
python3 tests/regression/check_specs.py
python3 tests/regression/check_references.py
python3 tests/regression/check_statement_lock.py
python3 -m unittest discover -s tests/regression -p 'test_*.py'
python3 -m unittest discover -s tests/unit -p 'test_*.py'
```

> **Note on `check_generative.py`:** Expected to fail on initial checkout because `atlas/graph.json` (15:43) and `atlas/views/` (15:46) predate the 16:05–16:34 hardening of `CertifyGraph.lean` / `views.py` / `check_generative.py` (source MacBook could not run Lean `v4.35.0` due to local `elan` SSL cert error).

---

## 3. Coordinator Phase 0 (Complete Before Dispatching Swarm)

1. Confirm `lake build` and `audit_axioms.lean` pass cleanly on Mac Mini (`v4.35.0`).
2. Extract the 18 Milestone 0 hygiene fixes + `tests/regression/test_milestone0_fixes.py` into a clean PR (`fix/milestone-0-hygiene`) targeting `main` (requires `CODEOWNERS` review).
3. Update `AGENTS.md`, `docs/design/FOUNDATIONS.md`, `docs/design/SPEC.md`, and `docs/design/ROADMAP.md` to Native-Lean-First, and remove/archive the deep-embedded `RawNode` modules (`Foundations/Generative/*.lean`, `Assumptions/Generative/{Semantics,Isolation,Tier1Sound,InitialSig}.lean`, `Theory/Generative/Milestone1.lean`) while keeping `Assumptions/Generative/WellPosed.lean`.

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
