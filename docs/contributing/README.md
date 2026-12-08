# Contributing

## The gold standard

OpenTheory distinguishes **verified** methods (a wrong result cannot be accepted) from
**specified** and **experimental** ones. Definitions live in
[open-theory-verifier: specs/protocols/assurance-levels.md](https://github.com/open-theory-org/open-theory-verifier/blob/main/specs/protocols/assurance-levels.md). In short:

- A new method goes in `methods/<kind>/` of [open-theory-certifier](https://github.com/open-theory-org/open-theory-certifier) **with** a manifest in `catalog/methods/` of [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier). CI fails otherwise.
- To claim `verified`, give the Lean specification, the correctness theorem, the mode (`verified-implementation` or `verified-checker`) and a conformance test that rejects a forgery.
- A floating-point implementation of a theorem about `ℝ` is `specified`, not `verified`.
- Research code goes in the research repository, `open-theory-research`, and is experimental by definition.

## Honesty rules (Lean)

- Respect the strict 6-layer bottom-up DAG (`Foundations → Objects → Assumptions → Problems → Theorems → Atlas`) and ensure every new module is imported by `formal/OpenTheory.lean` (`tests/regression/check_layers.py`). See [docs/ARCHITECTURE.md](../ARCHITECTURE.md).
- Completed proofs must contain zero `sorry`. Express open problems as first-class zero-`sorry` `Problems.OpenClaim`s with a kernel-proved `Witnessed region`, never with `sorryAx`. Do not mark stubs, `True` fillers or trivial `∃` fillers as verified (`tests/regression/statement_gate.py`).
- Allowed axioms: strictly `propext`, `Classical.choice`, `Quot.sound` (`tools/audit_axioms.lean`). Zero `native_decide`, `unsafe`, `partial`, `@[implemented_by]`, or `@[extern]` in `formal/core/`.
- Statements are locked: a pull request may replace what follows `:=` in a theorem, not the statement before it, and may not change, rename or remove an existing declaration. A deliberate change needs a maintainer to review it and add the `statement-change` label (`tests/regression/check_statement_lock.py`).
- Every public theorem in `formal/core/` is judged by `lake comparator` in CI (`tools/comparator/claims.py`).
- Keep dependency/toolchain updates (`lean-toolchain`, `lakefile.lean`, `lake-manifest.json`) in isolated PRs rather than bundling them with theory or Atlas PRs.

## Before a PR

```bash
lake build
lake build audit_axioms certify_atlas
lake env lean --run tools/audit_axioms.lean
lake exe certify_atlas --check
python3 tests/regression/check_layers.py
python3 tests/regression/check_references.py
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_atlas.py
python3 tests/regression/check_statement_lock.py
python3 tests/regression/statement_gate.py --fail formal/core/Theorems formal/core/Atlas
python3 -m unittest discover -s tests/regression -p 'test_*.py'
python3 -m unittest discover -s tests/integration -p 'test_*.py'
python3 -m unittest discover -s tests/unit -p 'test_*.py'
python3 tests/conformance/bridge/run.py
```
