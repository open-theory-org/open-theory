# tests/

| Folder | What | Run |
| --- | --- | --- |
| [conformance/](conformance/) | Honest certificates accepted, forgeries rejected | `tests/conformance/certified_accuracy.sh` (~2 min) |
| [conformance/](conformance/) | `mlp-exact` / `pool` / `pool-witness` checks: kernel (`ot_kernel`) and compiled (`ot_check`) lanes agree | `python3 tests/conformance/fast_check.py`, `python3 tests/conformance/pool_check_lanes.py` |
| [conformance/](conformance/) | `lake comparator` soundness and sandbox conformance | `python3 tests/conformance/comparator_conformance.py` |
| [conformance/](conformance/) | Bridge testers on planted structure | `python3 tests/conformance/bridge/run.py` |
| [integration/](integration/) | Certificate generators end to end | `python3 -m unittest discover -s tests/integration` |
| [regression/](regression/) | Honesty gates: blueprint names, axiom audit, catalog levels, Lean smoke tests | see below |

End-to-end `ot verify` conformance suites (`heldout-error`, `pool-rate`, `judged-rate`, `rate-gap`) and CLI regression tests live in [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier).

Conformance and integration tests run the reference certifier methods of
[open-theory-certifier](https://github.com/open-theory-org/open-theory-certifier). They find a checkout at
`../open-theory-certifier`, or at `$OPENTHEORY_CERTIFIER`; CI checks out the commit pinned in
`.github/workflows/verify.yml`. Bump that pin when a test needs newer certifier methods.
`tests/regression/check_catalog.py` checks method implementation paths against `open-theory-certifier`
and verifier conformance paths against `open-theory-verifier` (`../open-theory-verifier` or `$OPENTHEORY_VERIFIER`).

```bash
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_catalog.py
lake env lean --run tools/audit_axioms.lean
python3 -m unittest discover -s tests/regression
for f in tests/regression/lean/*.lean; do lake env lean "$f"; done
```
