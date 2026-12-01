# tests/

| Folder | What | Run |
| --- | --- | --- |
| [conformance/](conformance/) | Honest certificates accepted, forgeries rejected | `tests/conformance/certified_accuracy.sh` (~2 min) |
| [conformance/](conformance/) | `pool-rate`: honest variants from recorded fixtures accepted, forgeries rejected, compiled and kernel modes | `python tests/conformance/pool_rate_verify.py` (needs `py_arkworks_bls12381` or `py_ecc`; ~10 s) |
| [conformance/](conformance/) | `judged-rate`: the same for a judge plus gold audit | `python tests/conformance/judged_rate_verify.py` (~20 s) |
| [conformance/](conformance/) | `rate-gap` / `rate-ratio`: two committed pools, gap and four-fifths ratio | `python tests/conformance/rate_gap_verify.py` (~15 s) |
| [conformance/](conformance/) | `pool` / `pool-witness` checks: kernel and compiled lanes agree with each other and with a Python reading | `python3 tests/conformance/pool_check_lanes.py` (~5 s) |
| [integration/](integration/) | Certificate generators end to end | `python3 -m unittest discover -s tests/integration` |
| [adversarial/](adversarial/) | Attacks on the verifier | see its README |
| [regression/](regression/) | Honesty gates: blueprint names, axiom audit, catalog levels, Lean smoke tests | see below |

Conformance and integration tests run the untrusted producers of
[open-theory-methods](https://github.com/open-theory-org/open-theory-methods). They find a checkout at
`../open-theory-methods`, or at `$OPENTHEORY_METHODS`; CI checks out the commit pinned in
`.github/workflows/verify.yml`. Bump that pin when a test needs newer producers.
`tests/regression/check_catalog.py` also checks the catalog's implementation paths against that checkout.

```bash
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_catalog.py
lake env lean --run verifier/backends/formal/audit_axioms.lean
python3 -m unittest discover -s tests/regression
for f in tests/regression/lean/*.lean; do lake env lean "$f"; done
```
