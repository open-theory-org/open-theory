# Repository layout

```text
formal/      PROVE       Lean library `OpenTheory` (`formal/core/<Layer>/`): pure 6-layer DAG
                         Foundations → Objects → Assumptions → Problems → Theorems → Atlas
atlas/       MAP         Compact Lean-certified 3-zoom Atlas (`strategic.json`, `families/*.json`,
                         `formal-index.json`, `summary.md`) + stress-test corpora (`literature/`, `programme/`)
tools/       GOVERN      axiom audit (`tools/audit_axioms.lean`), Lean-kernel Atlas certifier
                         (`tools/atlas_engine/` → `lake exe certify_atlas`), `lake comparator` glue
                         (`tools/comparator/`), local stdio MCP (`tools/mcp/`) for Lean proof-authoring agents
tests/       QUALITY     conformance, integration, regression, unit
docs/        EXPLAIN     ARCHITECTURE, atlas, mathematical-approach, concepts, tutorials, PLAN, references.bib
```

Three repositories sit next to this one:

- [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier) (DEFINE, CHECK, DISCOVER):
  verification standard (`specs/`: claim types, assumptions, certificate wire format, assurance levels,
  coverage matrix), certified method and guarantee directory (`catalog/`), Lean certificate runtime
  (`Checks`, `Exact`, `QuantizedMLP`, `Properties`, `Scopes`, `Specs`, `ot_kernel`, `ot_check`),
  standalone certificate verifier (`ot verify`), Python SDK (`opentheory`), cryptographic attestations
  (drand, RFC 3161), and verifier conformance tests. It finds this core at `../open-theory` or `$OPENTHEORY_CORE`.

- [open-theory-certifier](https://github.com/open-theory-org/open-theory-certifier) (CERTIFY, DEMONSTRATE):
  reference certification methods (built on `Bridge` and statistical/robustness bounds), `ot-certify` CLI,
  and worked examples (each graded by a manifest in `open-theory-verifier/catalog/`). This repository finds
  it at `../open-theory-certifier` or `$OPENTHEORY_CERTIFIER` (conformance and integration tests); CI checks
  out a pinned commit. Its certifier methods find this repository at `../open-theory` or `$OPENTHEORY_CORE`.

- `open-theory-research` (ADVANCE, private): experiments, literature, open hypotheses; experimental by
  definition.

**Trust flow.**

1. In `open-theory`, `lake build` typechecks all six Lean layers (`formal/core/`), `tools/audit_axioms.lean` enforces strictly `{propext, Classical.choice, Quot.sound}` with zero `sorry`, `tools/atlas_engine/` (`lake exe certify_atlas`) kernel-certifies the 3-zoom `atlas/` with zero Python in the TCB, and `tools/comparator/` replays credited theorems against `base` in CI.
2. A certifier (from `open-theory-certifier`, or any external/private certifier) writes a certificate bundle (data only, or a Lean instance).
3. `open-theory-verifier` checks the bundle in Lean's kernel (`ot_kernel`) against its `Checks`/`Specs` runtime, verifies external bindings/attestations, and reports the assurance level from `catalog/` and assumptions from `specs/`.

Only the Lean kernel and the Lean statements are trusted. Third-party certificate bundles and Python atlas checks never enter the TCB.

**Lean layout.**

- `lakefile.lean` builds the root module `OpenTheory` (`formal/OpenTheory.lean`), the 6 core mathematical layer roots (`Foundations`, `Objects`, `Assumptions`, `Problems`, `Theorems`, `Atlas`) from `formal/core/`, the `audit_axioms` executable (`tools/audit_axioms.lean`), and the `certify_atlas` executable (`tools/atlas_engine/`, with `supportInterpreter := true`).
- `formal/core/` enforces the strict 6-layer bottom-up DAG: `Foundations → Objects → Assumptions → Problems → Theorems → Atlas`. A module imports only its own layer and earlier ones, and every file must be transitively imported by `formal/OpenTheory.lean` (`tests/regression/check_layers.py`). See [formal/README.md](../../formal/README.md) and [docs/ARCHITECTURE.md](../ARCHITECTURE.md).
- Vendored ports live in `formal/vendors/`.
- The Lean-kernel Atlas certifier lives in `tools/atlas_engine/` (`KernelAudit.lean`, `CertifyAtlas.lean`).
