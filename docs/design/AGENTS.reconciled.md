# OpenTheory — Proposed Reconciled `AGENTS.md` (v1.0 Candidate)

> **Note:** This file is a *proposed reconciliation* of root [`AGENTS.md`](../../AGENTS.md) incorporating all verified repository corrections (`AUDIT.md`), Specification v1.0 invariants (`FOUNDATIONS.md`, `SPEC.md`, `ROADMAP.md`), and all four independent reviews (`RECONCILIATION.md`). Root `AGENTS.md` is CODEOWNERS-protected and remains untouched until user approval.

---

# OpenTheory

A **Lean 4 + Mathlib** (`v4.35.0`) formal theory-exploration and verifiable-AI repository with a Patrick Massot `leanblueprint`. It is not a Next.js app.  
Layout: [docs/architecture/repository.md](docs/architecture/repository.md). Generative foundations: [docs/design/FOUNDATIONS.md](docs/design/FOUNDATIONS.md), [docs/design/SPEC.md](docs/design/SPEC.md).

## Source of truth

- **Mathematics (`formal/core/**/*.lean`)**: strict 9-layer bottom-up DAG `Checks` → `Foundations` → `Models` → `Assumptions` → `Properties` → `Theory` → `Bridge` → `Scopes` → `Specs` (each layer importing only itself and earlier layers; `Checks` imports only Lean `Init`/`Std`/`Checks`, enforced by `tests/regression/check_layers.py`, which also checks transitive reachability from `formal/OpenTheory.lean`). All declarations live in `namespace OpenTheory` and must be transitively imported by `formal/OpenTheory.lean` so `lake build` and `audit_axioms.lean` cover them.
- **Generative theory-exploration core** (mirroring the 9-layer DAG across `Foundations/Generative/`, `Assumptions/Generative/`, `Theory/Generative/`, `Bridge/Generative/`, and `Specs/Generative/`): plain computable finite budgeted signatures (`Sig`), two-sided de Bruijn telescopic contexts (`Ctx`) with an explicit **structural extension DAG** ($\Gamma \triangleleft \Delta$ and compatibility joins such as $\vee_{\mathrm{Borel}}$), stratified closed typed syntax (`RawNode`) with kernel-proved exact-size bounded enumeration ($G_{k,b} = \mathcal{P}_{k,b}$, `Nodup`, prefix monotonicity `<+:`), universe-polymorphic semantics (`InterpretedSig.{u}`, `CtxModels`), one unified canonical proposition registry, reusable compositional deduction rules, computable syntactic proof checker `checkDeriv`, and Lean `.olean` certifier `tools/generative/CertifyGraph.lean` ([docs/design/SPEC.md](docs/design/SPEC.md)).
- **Research map & derived views (`atlas/`)**: generated deterministically from Lean-certified `atlas/graph.json` (with Python strictly outside the TCB; backward-compatible with legacy `atlas/atlas.json` and `atlas/map.md` during migration). Existing six-axis `Assumptions.Setting`, `Assumptions.Canonical`, `Assumptions.Extensions`, `Models.Grammar`, `Foundations/Optimization/Optimizers`, and `Bridge/` are preserved and integrated as formal context/library foundations (fenced by `WellPosedSetting` and `ennRisk`). **Descriptive-tag rule:** The six pillars (`T1`–`T6`), legacy atlas quantities (`T1`–`T4`), legacy 4 modalities, and `atlas/programme/` areas are strictly descriptive navigational overlays; they must never define, partition, limit, or test completeness of the formal theorem space.
- **Assurance levels**: `specs/protocols/assurance-levels.md`, with one manifest per method in `catalog/methods/` and guarantee in `catalog/guarantees/`.
- **Platform feed**: `blueprint/blueprint.json` (regenerate with `python3 blueprint/export_blueprint.py blueprint/blueprint.json` from `blueprint/src/content.tex`).
- **Local agents**: `interfaces/mcp/` (stdio). Do not add an HTTP API on this repo.
- **Companion repos**: untrusted producers and examples live in `open-theory-org/open-theory-methods` (`../open-theory-methods` or `$OPENTHEORY_METHODS`, pinned in CI); experiments live in `open-theory-org/open-theory-research`. Kernel-checked producer instances live in `formal/certificates/`.

## Honesty & Mathematical Invariants

1. **No manually imposed taxonomy constrains the space**: Every assumption, expression, proposition, conjecture, and theorem in the generative engine must derive from explicit definitions, a declared signature $\Sigma$, explicit well-formed contexts $\Gamma$, and admissible rules.
2. **Explicit structural extension DAG only**: Never silently inject topology, metrics, measurability, Borel compatibility, `Nonempty`, differentiability, or computational cost semantics onto bare objects. Every structure must be declared in $\Gamma$ or $\Gamma \triangleleft \Delta$; base sorts may be empty unless `Nonempty` is explicit.
3. **Bounded exhaustiveness only**: Never claim exhaustiveness beyond the explicitly stated stratified grammar $\mathcal{G}$, finite signature $\Sigma$, fixed context $\Gamma$, canonical de Bruijn encoding, and explicit budgets `(k, b)`. Strictly separate (1) typing/admissibility, (2) bounded syntactic coverage ($G_{k,b} = \mathcal{P}_{k,b}$), (3) kernel-checked proof validity, and (4) ideal dovetailing calculus completeness $\mathcal{T}_\infty(\mathcal{D}) \subsetneq \mathcal{T}^{\mathrm{Lean}} \subsetneq \mathcal{T}^{\mathrm{sem}}$.
4. **Unified proposition registry & honest deduplication**: Assumptions and conclusions share one canonical proposition space (keyed by minimal introducing context + full SHA-256 + transport morphisms). Relevance filtering or ranking must never silently drop admissible statements from a claimed exhaustive generator. Do not assume decidability of semantic equivalence, truth, or arbitrary context consistency.
5. **Hereditary non-vacuity & status separation**: Track consistency (`witnessed`, `refuted-inconsistent`, `unknown`) with exact polymorphic polarities (`∀ M ρ` for proofs/inconsistency, `∃ M ρ` for witnesses/countermodels) and check all unpacked positive branches (`unpack(Γ, A, C)`) so `rule_imp_intro` cannot launder vacuous sequents into `proved-nonvacuous`. Distinguish `proved-nonvacuous` (`tier2-substantive` vs `tier1-logical`), `proved-antecedent-vacuous`, `proved-unwitnessed`, `proved-vacuous`, `disproved`, `counterexample-candidate` (advisory only, tagged with `model_fidelity`), budget-scoped `unresolved`, `uninvestigated`, and `informal-target`. Never collapse conditional or extra-typeclass/arg-shifting implications into unconditional edges.
6. **Zero-Python TCB**: Python scripts (`deduce.py`, `views.py`) are 100% untrusted. Only `tools/generative/CertifyGraph.lean` (executing against compiled `.olean`s and direct kernel reduction `env.addDeclCore` + `Eq.refl true`) may stamp verified statuses, `lean_prop`, `axioms[]`, and `used_library_decls[]` into `atlas/graph.json`. Never use `native_decide`, `unsafe`, `partial`, `@[implemented_by]`, or `@[extern]` in `formal/core/`.
7. **Reuse & composition over duplication**: Reuse pinned Mathlib (including `InformationTheory.klDiv` and `SignedMeasure.totalVariation`), TorchLean, Hironaka, StatLean, SLT, and `Foundations/Optimization/Optimizers.lean`. Derive corollaries from reusable Tier-2 rules (explicitly listing every side condition) rather than duplicating proofs; exclude `tier1-logical` tautologies from leverage metrics; keep Tier-3 structural learnability claims honestly marked conjectural until proved.
8. **Systematic Quantitative Bridge honesty**: Every region in the Assumption Lattice tracks explicit Bridge status (`white-box-checkable`, `black-box-testable` with proved sample/query complexity, `provably-untestable`, or `bridge-open`) per access model and distance metric. Never conflate $\mathrm{Near}_{\varepsilon_1}(A) \cap \mathrm{Near}_{\varepsilon_2}(B)$ with $\mathrm{Near}_\varepsilon(A \cap B)$ without a proved metric-regularity theorem, never apply fixed-parameter `Holds.near` directly to trained learners without an explicit stability/distribution/held-out transfer theorem on a coupled probability space, and always surface residual untestable assumptions explicitly.
9. **Every `\lean{Name}` in `content.tex` must be a real declaration** (`python3 tests/regression/check_lean_decls.py`).
10. **Region alignment honesty**: An atlas theorem card or spec claim says `region_lean = "statement"` only if verified through the region's Lean primitives (preferring `CertifyGraph.lean` kernel-checked sequent alignment over legacy regex); otherwise `informal`.
11. **Proof & anti-hollowness discipline**: `\leanok` on a lemma/conjecture **proof** means zero `sorry`. Do not mark stubs, `True` fillers, toy scalar proxies, or trivial `∃` fillers as verified. Run `tests/regression/statement_gate.py` in report mode until its directory-expansion and false-positive bugs are patched in M0, then enforce `--fail` on explicit `.lean` files (never directory paths until patched).
12. **Statement lock & Lean parser safety**: Never edit an existing Lean statement to make it provable: only text after `:=` may change (`tests/regression/check_statement_lock.py`; maintainer `statement-change` label is the only exception, and never bypasses `lake comparator` on credited theorems). In `formal/core/`, avoid `Σ` as an identifier, `foo.{u}`, `mutual ... end`, `«…»`, unparenthesized top-level `let`/`letI` inside theorem statements, equation-compiler style theorems, and `scoped`/`local` modifiers on locked declarations.
13. **Axioms & Zero-`sorry` Two-PR Comparator**: Allowed axioms are strictly `propext`, `Classical.choice`, `Quot.sound` (plus `sorryAx` only on explicitly `CODEOWNERS`-listed open targets). Every credited proof (`\leanok` proof or `verified` catalog entry) is judged in CI by sandboxed `lake comparator` (`--paranoid` 6-checker replay on `main`). **Zero-`sorry` two-PR workflow:** PR 1 lands fully proved Lean code (zero `sorry` → passes `audit_axioms.lean` with `openTargets = []`) + statement-only `\leanok` in `content.tex`; PR 2 adds `\leanok` inside `\begin{proof}` + `% proved-by:` so `lake comparator` replays against `base`. Bulk auto-derived sequents are certified as reflective data certificates (`comparator_credited = false`) — never emitted as mutable `.lean` theorems in locked `Theory/Generative/`.
14. **Assurance levels**: A method is `verified` only with a Lean specification, a kernel-checked correctness theorem (`ot_kernel`, never compiled-only `ot_check`), exact semantics, and a conformance test rejecting forgeries. Floating-point implementations are at most `specified`. Code in `open-theory-research` is `experimental` by definition (`python3 tests/regression/check_catalog.py`).
15. **Bibliography integrity**: Every citation (`\cite{}`, `[@key]` outside backticks in `formal/`, `specs/`, `catalog/`, `docs/`, `verifier/`, and `catalog/**/*.toml`) must resolve in `blueprint/src/references.bib` (`python3 tests/regression/check_references.py`).

## Commands

```bash
lake build
lake env lean --run verifier/backends/formal/audit_axioms.lean
python3 tests/regression/check_layers.py
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_catalog.py
python3 tests/regression/check_atlas.py         # --write regenerates legacy atlas/map.md, atlas/atlas.json
python3 tests/regression/check_specs.py         # --write regenerates specs/coverage.md
python3 tests/regression/check_references.py
python3 tests/regression/check_statement_lock.py  # statements unchanged vs origin/main, new proofs credited
python3 tests/regression/statement_gate.py formal/core/Foundations/Generative/*.lean   # report mode until M0.3 patch, then --fail
python3 tests/regression/check_generative.py    # verifies Lean-certified atlas/graph.json + tag-invariance (M1+)
python3 -m unittest discover -s tests/regression -p 'test_*.py'
python3 -m unittest discover -s tests/unit -p 'test_*.py'
python3 blueprint/export_blueprint.py blueprint/blueprint.json
python3 tests/conformance/heldout_verify.py   # ot verify conformance (needs ../open-theory-methods)
python3 tests/conformance/bridge/run.py       # bridge testers on planted structure
uv run --python 3.12 --no-project python tools/atlas/generate.py   # regenerate legacy Mathlib/TorchLean coverage
python3 verifier/backends/formal/comparator/claims.py --base . --head . --out /tmp/claims  # what CI's lake comparator judges
python3 tests/conformance/comparator_conformance.py --no-sandbox   # comparator conformance (sandboxed in CI; locally only on your own code)
```
