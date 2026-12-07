# tests/

| Folder | What | Run |
| --- | --- | --- |
| [conformance/](conformance/) | Honest certificates accepted, forgeries rejected | `tests/conformance/certified_accuracy.sh` (~2 min) |
| [conformance/](conformance/) | `mlp-exact` / `pool` / `pool-witness` checks: kernel (`ot_kernel`) and compiled (`ot_check`) lanes agree | `python3 tests/conformance/fast_check.py`, `python3 tests/conformance/pool_check_lanes.py` |
| [conformance/](conformance/) | `lake comparator` soundness and sandbox conformance | `python3 tests/conformance/comparator_conformance.py` |
| [conformance/](conformance/) | Bridge testers on planted structure | `python3 tests/conformance/bridge/run.py` |
| [integration/](integration/) | Certificate generators end to end | `python3 -m unittest discover -s tests/integration` |
| [regression/](regression/) | Honesty gates: axiom audit, layers, atlas, generative graph, statement lock, Lean smoke tests | see below |

The `specs/` and `catalog/` registry checks (`check_specs.py`, `check_catalog.py`), end-to-end `ot verify` conformance suites (`heldout-error`, `pool-rate`, `judged-rate`, `rate-gap`), and CLI regression tests live in [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier).

Conformance and integration tests run the reference certifier methods of
[open-theory-certifier](https://github.com/open-theory-org/open-theory-certifier). They find a checkout at
`../open-theory-certifier`, or at `$OPENTHEORY_CERTIFIER`; CI checks out the commit pinned in
`.github/workflows/verify.yml`. Bump that pin when a test needs newer certifier methods.

```bash
python3 tests/regression/check_layers.py
python3 tests/regression/check_atlas.py
python3 tests/regression/check_references.py
python3 tests/regression/check_generative.py
lake env lean --run tools/audit_axioms.lean
python3 -m unittest discover -s tests/regression
for f in tests/regression/lean/*.lean; do lake env lean "$f"; done
```
