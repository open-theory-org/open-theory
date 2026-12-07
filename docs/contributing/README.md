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

- Every `\lean{Name}` in `blueprint/src/content.tex` must be a real declaration.
- `\leanok` on a proof means no `sorry`. Do not mark stubs, `True` fillers or trivial `use` proofs as verified.
- Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`, plus `sorryAx` on declared open targets only. No `native_decide`.
- Statements are locked: a pull request may replace what follows `:=` in a theorem, not the statement before it, and may not change, rename or remove an existing declaration. A deliberate change needs a maintainer to review it and add the `statement-change` label (`tests/regression/check_statement_lock.py`).
- A proof that newly verifies a blueprint node carries a `% proved-by: {json}` credit line after the statement's `\leanok`. The MCP tool `commit_proof` writes it; see [tools/mcp](../../tools/mcp/README.md).

## Before a PR

```bash
lake build
lake env lean --run tools/audit_axioms.lean
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_layers.py
python3 tests/regression/check_atlas.py
python3 blueprint/export_blueprint.py --check
python3 tests/regression/check_statement_lock.py
python3 -m unittest discover -s tests/regression && python3 -m unittest discover -s tests/unit
```
