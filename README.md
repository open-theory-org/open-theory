# OpenTheory

Open foundations for **verifiable claims about AI systems**: the mathematics in Lean 4, a
Lean-certified 3-zoom research Atlas, claim and certificate specifications, a verifier anyone can
run, and conformance tests.

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.35.0-blue.svg)](https://leanprover.github.io/)
[![Mathlib 4](https://img.shields.io/badge/Mathlib_4-pinned-brightgreen.svg)](https://github.com/leanprover-community/mathlib4)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-yellow.svg)](LICENCE)

## The gold standard: formally verified methods

Every method carries one of three [assurance levels](https://github.com/open-theory-org/open-theory-verifier/blob/main/specs/protocols/assurance-levels.md),
and CI enforces them in [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier):

| Level | Meaning |
| --- | --- |
| **verified** | A Lean specification plus a kernel-checked correctness theorem. Either the kernel runs the algorithm, or it checks the output of untrusted code. **A wrong result cannot be accepted.** |
| **specified** | The intended result is defined in Lean, but the code that runs (for example in floating point) is not proved to compute it. |
| **experimental** | Evidence, not a guarantee. Everything in the research repository, `open-theory-research`. |

The current methods and their levels are listed in [open-theory-verifier/catalog/](https://github.com/open-theory-org/open-theory-verifier/blob/main/catalog/README.md).

**Flagship:** [examples/certified_accuracy](https://github.com/open-theory-org/open-theory-certifier/tree/main/examples/certified_accuracy) in open-theory-certifier. It is a
population-error certificate for a trained network, and the Lean kernel accepts it only if it is true.
It accepts the honest claim and rejects four forgeries (`open-theory-verifier/tests/conformance/certified_accuracy.sh`).

## Layout

```text
formal/      PROVE       Lean (`formal/core/<Layer>/`): pure 6-layer DAG
                         Foundations → Objects → Assumptions → Problems → Theorems → Atlas
atlas/       MAP         Compact Lean-certified 3-zoom Atlas (`strategic.json`, `families/*.json`,
                         `formal-index.json`, `summary.md`) + stress-test corpora (`literature/`, `programme/`)
tools/       GOVERN      axiom audit (`tools/audit_axioms.lean`), Lean-kernel Atlas certifier
                         (`tools/atlas_engine/` → `lake exe certify_atlas`), `lake comparator` glue,
                         local stdio MCP for Lean proof authoring (`tools/mcp/`)
tests/       QUALITY     conformance, integration, regression (`check_layers.py`, `check_atlas.py`, ...)
docs/        EXPLAIN     ARCHITECTURE, atlas, mathematical-approach, concepts, tutorials, PLAN, references.bib
```

Three repositories sit next to this one: [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier) holds the verification standard (`specs/`), method/guarantee assurance catalog (`catalog/`), Lean certificate runtime (`Checks`, `Exact`, `QuantizedMLP`, `Properties`, `Scopes`, `Specs`, `ot_kernel`, `ot_check`), standalone certificate verifier (`ot verify` CLI), and Python SDK; [open-theory-certifier](https://github.com/open-theory-org/open-theory-certifier) holds the reference certifier methods, `ot-certify` CLI, and worked examples; and `open-theory-research` holds experiments, literature and hypotheses (experimental by definition).

Architecture: [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md). Layout: [docs/architecture/repository.md](docs/architecture/repository.md). Roadmap: [docs/PLAN.md](docs/PLAN.md).

## Build and check

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
lake exe cache get
lake build
lake build audit_axioms certify_atlas
lake env lean --run tools/audit_axioms.lean                      # no sorry, standard axioms only
lake exe certify_atlas --check                                   # Lean-kernel 3-zoom Atlas determinism & audit
python3 tests/regression/check_layers.py                         # 6-layer DAG + reachability
python3 tests/regression/check_atlas.py                          # 3-zoom schema, SHA-256 & 100% Theorems coverage
python3 tests/regression/statement_gate.py --fail formal/core/Theorems formal/core/Atlas
git clone https://github.com/open-theory-org/open-theory-certifier ../open-theory-certifier # reference certifier & examples
git clone https://github.com/open-theory-org/open-theory-verifier ../open-theory-verifier   # Lean verifier runtime, specs, catalog, and `ot verify`
../open-theory-verifier/tests/conformance/certified_accuracy.sh  # 1 accept, 4 rejects (~2 min)
python3 ../open-theory-verifier/tests/regression/check_catalog.py    # assurance levels hold
python3 ../open-theory-verifier/tests/regression/check_specs.py      # specs coverage holds
python3 ../open-theory-verifier/tests/conformance/heldout_verify.py  # ot verify: 1 accept, 14 rejects (~3 min)
```

## Check a certificate

Certificate verification lives in [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier) (`pip install -e ../open-theory-verifier` or `../open-theory-verifier/bin/ot`):

```bash
ot-certify heldout ../open-theory-certifier/examples/certified_accuracy/model/pacbayes_digits64.json --out /tmp/cert
ot verify /tmp/cert      # ACCEPTED, the claim, its level, assumptions, trusted base, scope
```

A certificate is a folder of data (`certificate.json`, `model.json`, `heldout.json`) with no Lean code in it.
`ot verify` writes the Lean statement from the claim template, re-runs the network in the Lean kernel
and checks the binomial bound. See [open-theory-verifier/specs/certificates](https://github.com/open-theory-org/open-theory-verifier/blob/main/specs/certificates/README.md).

## Lean-Certified 3-Zoom Atlas & Platform Feed

The compact (~1–2 MB) Lean-certified research map lives in `atlas/` across three zoom levels
([atlas/summary.md](atlas/summary.md), [atlas/strategic.json](atlas/strategic.json),
`atlas/families/*.json`, and `atlas/formal-index.json`), certified directly by the Lean kernel
with zero Python in the TCB:

```bash
lake exe certify_atlas                 # certify and emit 3-zoom atlas/
lake exe certify_atlas --check         # verify determinism & all 10 kernel invariants
python3 tests/regression/check_atlas.py
python3 tools/frontier_queue.py        # two-lens ranked open-theorem queue (docs/frontier-generation.md)
```

The web dashboard is a separate repo and reads the generated 3-zoom Atlas JSON files from this repository. This repo has no HTTP API.

## MCP (local agents only)

```bash
uv run tools/mcp/server.py   # stdio; tools and client setup in tools/mcp/README.md
```

## Contribute

See [docs/contributing](docs/contributing/README.md). Do not add axioms. A method without a catalog
manifest fails CI. Results proved so far: [docs/concepts/learning-theory-results.md](docs/concepts/learning-theory-results.md).
