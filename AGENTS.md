# OpenTheory

A **Lean 4 + Mathlib** repository with a Patrick Massot `leanblueprint`. It is not a Next.js app.
Layout: [docs/architecture/repository.md](docs/architecture/repository.md).

## Source of truth

- Mathematics: `formal/core/**/*.lean` (layers `Checks.…` → `Foundations.…` → `Models.…` → `Assumptions.…` → `Properties.…` → `Theory.…` → `Scopes.…` → `Specs.…`, each importing only earlier layers, `Checks` only Lean's core; declarations in `OpenTheory.`) and `blueprint/src/content.tex`
- Research map: `atlas/` in three parts, assumptions × theorems × bridge ([docs/atlas.md](docs/atlas.md)). A learning problem is an `Assumptions.Setting` on six axes; primitives live in `formal/core/Assumptions/<Axis>.lean` and reuse Mathlib, StatLean and TorchLean; every theorem card names its quantity (T1–T4), its modality (upper, lower, universal) and its region; bridge cards (`formal/core/Bridge/`) locate real tasks near regions, each under an access model (samples or queries). `atlas/map.md` is generated
- Assurance levels: `specs/protocols/assurance-levels.md`, with one manifest per method in `catalog/methods/`
- Platform feed: `blueprint/blueprint.json` (regenerate with `python3 blueprint/export_blueprint.py`)
- Local agents: `interfaces/mcp/` (stdio). Do not add an HTTP API on this repo.
- Companion repos: the standalone certificate verifier, `ot` CLI, and Python SDK live in `open-theory-org/open-theory-verifier` (`../open-theory-verifier` or `$OPENTHEORY_VERIFIER`); untrusted producers and examples live in `open-theory-org/open-theory-methods` (`../open-theory-methods` or `$OPENTHEORY_METHODS`, pinned in CI); experiments live in `open-theory-org/open-theory-research`. The Lean instances the producers write are in `formal/certificates/`.

## Honesty rules

- Every `\lean{Name}` in `content.tex` must be a real declaration (`python3 tests/regression/check_lean_decls.py`).
- An atlas theorem card says `region_lean = "statement"` only if its Lean statement is phrased through the `Assumptions` primitives of its region; otherwise `informal`.
- A spec claim's `region` is the union of the atlas primitives of its region-kind assumptions (`specs/assumptions/README.md`); it says `region_lean = "statement"` only if one of its `sound` theorems is phrased through them (`python3 tests/regression/check_specs.py`).
- `\leanok` on a lemma/conjecture **proof** means no `sorry`. Statement-only `\leanok` means the claim is in Lean and may still be `sorry`.
- Do not mark stubs, `True` fillers, or trivial `use` proofs as verified.
- Never edit an existing statement to make it provable: only the text after `:=` may change. `tests/regression/check_statement_lock.py` fails the PR otherwise; a maintainer's `statement-change` label is the only exception.
- Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`, and `sorryAx` on open targets.
- Every credited proof (a `\leanok` proof, a `verified` catalog entry) is judged in CI by `lake comparator` against the base: same statement, only the three axioms above, accepted by the kernel after a replay, built in a sandbox ([tools/comparator/](tools/comparator/README.md)). A new statement lands first, with `sorry`; its proof comes in a later pull request. Generated atlas nodes (`formal/core/Assumptions/Generated/`) are the generator's output: the Lean job builds and audits them, the comparator does not judge them, and they credit no one.
- A method is `verified` only with a Lean specification, a kernel-checked correctness theorem and a conformance test. Floating-point implementations are at most `specified`. Code in `open-theory-research` is experimental (`python3 tests/regression/check_catalog.py`).

## Commands

```bash
lake build
lake env lean --run tools/audit_axioms.lean
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_catalog.py
python3 tests/regression/check_atlas.py         # --write regenerates atlas/map.md
python3 tests/regression/check_specs.py         # --write regenerates specs/coverage.md
python3 tests/regression/check_statement_lock.py  # statements unchanged vs origin/main, new proofs credited
python3 blueprint/export_blueprint.py blueprint/blueprint.json
python3 ../open-theory-verifier/tests/conformance/heldout_verify.py   # ot verify conformance (in open-theory-verifier)
python3 tests/conformance/bridge/run.py       # bridge testers on planted structure
uv run --python 3.12 --no-project python tools/atlas/generate.py   # regenerate Mathlib/TorchLean coverage (after a bump)
python3 tools/comparator/claims.py --base . --head . --out /tmp/claims  # what CI's lake comparator judges
python3 tests/conformance/comparator_conformance.py --no-sandbox   # comparator conformance (sandboxed in CI; locally only on your own code)
```
