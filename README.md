# OpenTheory

Open foundations for **verifiable claims about AI systems**: the mathematics in Lean 4, the
claim and certificate specifications, a verifier anyone can run, and conformance tests.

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
It accepts the honest claim and rejects four forgeries (`tests/conformance/certified_accuracy.sh`).

## Layout

```text
formal/      PROVE       Lean (`formal/core/<Layer>/`): Checks → Foundations → Models → Assumptions →
                         Properties → Theory → Bridge → Scopes → Specs
atlas/       MAP         Lean-certified assumption space, theorem space, bridge overlay, and open frontiers
tools/       GOVERN      axiom audit (`tools/audit_axioms.lean`), `lake comparator` glue, `ot_kernel`/`ot_check`,
                         generative atlas, local stdio MCP for Lean proof authoring (`tools/mcp/`)
tests/       QUALITY     conformance, integration, regression
docs/        EXPLAIN     concepts, tutorials, architecture, contributing, PLAN
blueprint/   leanblueprint source (content.tex) and blueprint.json
```

Three repositories sit next to this one: [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier) holds the verification standard (`specs/`), method/guarantee assurance catalog (`catalog/`), standalone certificate verifier (`ot verify` CLI), and Python SDK; [open-theory-certifier](https://github.com/open-theory-org/open-theory-certifier) holds the reference certifier methods, `ot-certify` CLI, and worked examples; and `open-theory-research` holds experiments, literature and hypotheses (experimental by definition).

Details: [docs/architecture/repository.md](docs/architecture/repository.md). Roadmap: [docs/PLAN.md](docs/PLAN.md).

## Build and check

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
lake exe cache get
lake build
lake env lean --run tools/audit_axioms.lean   # no sorry, standard axioms only
python3 tests/regression/check_lean_decls.py                     # blueprint names are real
git clone https://github.com/open-theory-org/open-theory-certifier ../open-theory-certifier # reference certifier & examples
git clone https://github.com/open-theory-org/open-theory-verifier ../open-theory-verifier   # specs, catalog, and `ot verify` verifier
tests/conformance/certified_accuracy.sh                          # 1 accept, 4 rejects (~2 min)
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

## Blueprint

`\leanok` on a statement means the statement is in Lean (it may still contain `sorry`). `\leanok` inside
`\begin{proof}` means the proof has no `sorry`.

```bash
pip install leanblueprint
leanblueprint web && leanblueprint serve
python3 blueprint/export_blueprint.py blueprint/blueprint.json
```

GitHub Pages: <https://matthieu-perso.github.io/open-theory/blueprint/>. See [blueprint/README.md](blueprint/README.md).
The web dashboard is a separate repo and only **reads** `blueprint/blueprint.json`. This repo has no HTTP API.

## MCP (local agents only)

```bash
uv run tools/mcp/server.py   # stdio; tools and client setup in tools/mcp/README.md
```

## Contribute

See [docs/contributing](docs/contributing/README.md). Do not add axioms. A method without a catalog
manifest fails CI. Results proved so far: [docs/concepts/learning-theory-results.md](docs/concepts/learning-theory-results.md).
