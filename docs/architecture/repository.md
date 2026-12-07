# Repository layout

```text
specs/       DEFINE      claim types, assumptions, evidence, certificate formats, protocols (assurance levels)
formal/      PROVE       Lean library OpenTheory: math, `Checks` decision procedures, and the soundness of every check
tools/       GOVERN      axiom audit (`tools/audit_axioms.lean`), `lake comparator` glue, `ot_kernel`/`ot_check`,
                         generative atlas, local stdio MCP (`tools/mcp/`) for Lean proof-authoring agents
catalog/     DISCOVER    method and guarantee manifests with levels (CI-enforced)
atlas/       MAP         assumptions × theorems × bridge: primitives, instances, theorems by quantity × modality, bridge cards (CI-enforced)
tests/       QUALITY     conformance, integration, regression
docs/        EXPLAIN     concepts, tutorials, architecture, contributing, PLAN
blueprint/   leanblueprint source and export (kept at the root, where leanblueprint expects it)
```

Three repositories sit next to this one:

- [open-theory-verifier](https://github.com/open-theory-org/open-theory-verifier) (CHECK): standalone certificate verifier (`ot verify`),
  Python SDK (`opentheory`), cryptographic attestations (drand, RFC 3161), and verifier conformance tests.
  It finds this core at `../open-theory` or `$OPENTHEORY_CORE`, and `check_catalog.py` finds it at
  `../open-theory-verifier` or `$OPENTHEORY_VERIFIER`.

- [open-theory-certifier](https://github.com/open-theory-org/open-theory-certifier) (CERTIFY, DEMONSTRATE): reference certification
  methods (built on `Bridge` and statistical/robustness bounds), `ot-certify` CLI, one catalog
  manifest each, and worked examples. This repository finds it at `../open-theory-certifier` or
  `$OPENTHEORY_CERTIFIER` (conformance and integration tests); CI checks out a pinned commit. Its
  certifier methods find this repository at `../open-theory` or `$OPENTHEORY_CORE`.
- `open-theory-research` (ADVANCE, private): experiments, literature, open hypotheses; experimental by
  definition.

**Trust flow.**

1. A certifier (from `open-theory-certifier`, or any external/private certifier) writes a certificate bundle (data only, or a Lean instance).
2. The Lean kernel checks it against a statement or registered `Checks` decision procedure in `formal/`.
3. `open-theory-verifier` verifies external bindings/attestations and reports the level from `catalog/` and the assumptions from `specs/`.
4. `tools/audit_axioms.lean` and `tools/comparator/` audit the Lean library itself in CI.

Only the kernel and the Lean statements are trusted by the verifier. Third-party certificate bundles never require trusting the certifier that produced them.

**Lean layout.**

- `lakefile.lean` builds the root module `OpenTheory` (`formal/OpenTheory.lean`), the layer modules (`Checks.…`, `Foundations.…`, `Models.…`, `Assumptions.…`, `Properties.…`, `Theory.…`, `Bridge.…`, `Scopes.…`, `Specs.…`) from `formal/core/`, and the executables `audit_axioms`, `ot_check`, and `ot_kernel`. Concrete certificate bundles live in `open-theory-certifier` and are checked dynamically by `open-theory-verifier`.
- `formal/core/` is layered bottom-up: Checks → Foundations → Models → Assumptions → Properties → Theory → Bridge → Scopes → Specs. `Checks` imports only Lean's core, so certificate checks run in a tiny kernel environment. A module imports only its own layer and earlier ones. See [formal/README.md](../../formal/README.md).
- The vendored ports are in `formal/vendors/`.
- The axiom-audit executable is `tools/audit_axioms.lean`, and the fast certificate-check executables (`ot_kernel`, `ot_check`) live in `tools/kernel/`.
