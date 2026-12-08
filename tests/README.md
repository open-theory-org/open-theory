# tests/

| Folder | What | Run |
| --- | --- | --- |
| [conformance/](conformance/) | `lake comparator` soundness and sandbox conformance | `python3 tests/conformance/comparator_conformance.py` |
| [conformance/](conformance/) | Bridge testers on planted structure | `python3 tests/conformance/bridge/run.py` |
| [integration/](integration/) | Certificate generators end to end | `python3 -m unittest discover -s tests/integration -p 'test_*.py'` |
| [regression/](regression/) | Honesty gates: 6-layer DAG, 3-zoom Atlas, references, declaration index, statement lock, anti-hollowness, MCP & comparator tests | see below |
| [unit/](unit/) | Fast Python unit tests for Bridge testers and 3-zoom Atlas checker | `python3 -m unittest discover -s tests/unit -p 'test_*.py'` |

The `specs/` and `catalog/` registry checks (`check_specs.py`, `check_catalog.py`), end-to-end `ot verify` conformance suites (`heldout-error`, `pool-rate`, `judged-rate`, `rate-gap`), and CLI regression tests live in [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier).

Conformance and integration tests run the reference certifier methods of
[open-theory-certifier](https://github.com/open-theory-org/open-theory-certifier). They find a checkout at
`../open-theory-certifier`, or at `$OPENTHEORY_CERTIFIER`; CI checks out the commit pinned in
`.github/workflows/verify.yml`. Bump that pin when a test needs newer certifier methods.

## Full Local Check Suite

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
for f in tests/regression/lean/*.lean; do lake env lean "$f"; done
python3 tests/conformance/bridge/run.py
```
