# Proposal: certify every credited proof with `lake comparator`

Status: implemented (see "Implemented" below). Revised after an external review (Gemini 4 Neon) and toy tests
on Lean v4.35.0 (results below).

## Goal

When OpenTheory credits a proof (`\leanok` on a proof in `blueprint/src/content.tex`, a
`% proved-by:` line, a `verified` entry in `catalog/`), the Lean kernel has accepted a proof of the
statement that is on `main`, using only `propext`, `Quot.sound` and `Classical.choice`. This holds
even when the submitter, a person or an AI agent, is adversarial.

## Threat model

The submitter controls every file in their pull request: Lean code that runs at elaboration time,
the workflow files, the Python checks, the blueprint, the catalog, the lakefile.

Trusted: `main` as reviewed by maintainers, the Lean v4.35.0 release (its kernel and bundled
checkers), the Mathlib cache for the pinned commit, GitHub-hosted runners.

## What `lake comparator` guarantees (tested on v4.35.0)

| Case | Result |
|---|---|
| Honest proof; another theorem in the same module still `sorry` | accepted: only the closure of `theorem_names` is exported and checked |
| `challenge_module == solution_module`, challenge given with `--challenge-from-export` | works |
| A definition used by the statement changed | rejected: "Const does not match between challenge and target" |
| A `def P : Prop` listed in `theorem_names` | rejected: "constant kind don't match" |
| Proof still uses `sorry` | rejected: "Illegal axiom detected: 'sorryAx'" |
| False theorem added with `debug.skipKernelTC` | rejected: kernel replay |
| Empty `theorem_names` | exit 2, "nothing to check" |
| Name absent from the challenge | rejected: "Const not found in challenge" |

The challenge export must contain the named theorems and the core constants comparator always
exports: `leanexport <Module> -- <names> Quot Quot.mk Quot.lift Quot.ind propext Quot.sound
Classical.choice Nat.add … outParam` (the list comparator prints as "Exporting #[…]"). A full-module
export is 345 MB for a toy file; the closure is about 1 MB.

Not covered by comparator: which Lean name a blueprint node or catalog entry points to, the
workflow that runs it, theorems that do not exist on `main` yet.

## Design

**D0. Toolchain.** Lean, Mathlib and hironaka `v4.35.0`, TorchLean `1c08e75`.

**D1. Trusted control plane.**
- `CODEOWNERS` on everything that decides whether a proof counts: `.github/`, `verifier/`, `tests/`,
  `interfaces/`, the blueprint scripts and LaTeX entry points (`web.tex`, `print.tex`, `macros/`,
  `blueprint.sty`, `latexmkrc`, `plastex.cfg`), `catalog/`, `formal/vendors/`, the Lake files. A
  `pull_request` workflow runs the change's own YAML, so without review a change could replace the
  check with `exit 0`.
- Branch protection on `main`: require code-owner review, dismiss stale approvals on new commits,
  require branches to be up to date, require the single check `Comparator gate` (a skipped job
  counts as passed, so the gate fails unless every job succeeded).
- The decisive scripts run from a checkout of the base commit and read the change as data. The
  change judged is GitHub's merge commit, whose first parent must be the base.
- `prepare.py` puts the base's `lean-toolchain`, `lakefile.lean`, `lake-manifest.json` in place and
  refuses a change to them (or a symlink). Dependencies are fetched in the trusted checkout and
  copied; nothing of the change runs outside the sandbox. `.lake/build` starts empty.
- The run is repeated when a pull request changes its base branch (`edited`).
- `statement-change` never relaxes any of the above, and is removed on every new push (follow-up).

**D2. The challenge is built from the base commit**, in its own job that never sees the change,
with zero `actions/cache` (a pull request run can write a cache entry that a later run would
restore). To avoid rebuilding unchanged base exports and third-party dependencies on every pull
request, `fetch_trusted_artifact.py` may fetch read-only `push`-to-`main` artifacts —
`trusted-challenge-*` keyed by `(BASE_SHA, sha256(names.txt))` and `trusted-deps-*` keyed by
`sha256(lean-toolchain, lakefile.lean, lake-manifest.json)` — exclusively from runs with
`event=push`, `branch=main`, and `status=success` on this repository, with strict archive and
`names.txt` verification and automatic fallback to a full build on any miss or rejection.

**D3. Claims are extracted from the blueprint and catalog, with no state.**
- `content.tex` is read exactly as `export_blueprint.py` reads it, so whatever the exporter
  credits (a `% \leanok` included) is judged.
- Locked against the base: a node keeps its kind and `\lean{…}` names, stays proved once proved,
  and keeps its `% proved-by:` line; a catalog manifest keeps its level and `[lean]` table.
- Refused: duplicate labels, `\proves`, environments the parser cannot read, `% proved-by:` without
  a proof, a `blueprint.json` that does not match `content.tex`.
- A proved node or a verified catalog entry must name a theorem declared on the base. Whether a
  claimed name is a theorem is decided by the base's sources, never by the change.
- Claims of the base and of the change are both judged. Nothing claimed is an error, not a skip.
- Generated atlas nodes (every `\lean{…}` name under `OpenTheory.Assumptions.Generated.`) are the
  generator's output, not credited proofs: they are not claimed (the Lean job builds and audits
  them), the lock lets a bump or a generator change rename or drop them, and they may not carry a
  `% proved-by:` line. A node that is not generated stays locked, even onto generated names.

**D4. Comparator on every pull request**, over every claim: one `ComparatorRoot` per side
importing the modules that declare the claimed theorems; `permitted_axioms` = the three; no
`definition_names`; sandboxed. Checking every claim (not only the change's) also catches a change
that breaks an older proof through a helper, `formal/vendors/` or a macro.

**D5. New theorems take two pull requests.** A name not declared on the base cannot be judged
against it: the statement lands first (with `sorry`, reviewed), its proof in a later pull request.
This holds for maintainers too.

**D6. On every push to `main`** (and a manual run on `main`): the same judge with `--paranoid`;
every bundled checker (`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) must
accept as well as Lean's kernel.

**D7. Local path.** `commit_proof` stays a convenience and is never the authority. Fix its known
holes anyway: `INCOMPLETE` misses `sorryAx`; `COMMAND` lets `set_option … in elab …` through;
`_kernel_check` reads the last `#print axioms` report without checking its name.

## Bootstrap

Before enforcement: one human pass over the existing `\leanok` nodes and `verified` catalog entries
(right theorem, right statement), then a first D6 run.

## Implemented

| Piece | Where |
| --- | --- |
| D0 toolchain | `lean-toolchain`, `lakefile.lean`, `lake-manifest.json` |
| D1 control plane | `.github/CODEOWNERS`; `comparator.yml` runs base scripts on pull request data; `prepare.py` refuses toolchain and dependency changes |
| D2 challenge from the base, no cache | `comparator.yml` job `challenge`, `export_challenge.py`, `fetch_trusted_artifact.py` |
| Gate | `comparator.yml` job `gate`: fails unless every job succeeded |
| D3 claims and metadata lock | `claims.py`, pinned by `tests/regression/test_comparator_claims.py` (27 cases) |
| D4 every claim on every pull request | `comparator.yml` job `judge` |
| D5 new statements land first | `claims.py` rejects a claim that the base does not declare |
| D6 `--paranoid` on `main` | `comparator.yml` job `judge` on `push` |
| Conformance | `tests/conformance/comparator_conformance.py`: 11 cases, honest accepted, cheats rejected for the stated reason, sandbox escape checked in CI |
| D7 local path | `interfaces/mcp/opentheory_mcp/lean_source.py`, `tools.py`, pinned by `tests/regression/test_proof_guards.py` |
| Bootstrap | `comparator.yml` job `claims`: the change's own scripts run only while the base has none |

Measured on the real library (Apple M-series, unsandboxed):

| Library | Claimed theorems | Challenge export | Pipeline (two builds + judge) | Result |
| --- | --- | --- | --- | --- |
| before the atlas | 545 in 110 modules | 40 s, 926 MB | 11 min; judge alone 3 min 49 s, 5.5 GB peak | accepted |
| with the atlas | 3,466 | 1.2 GB | 9 min 42 s | accepted |

With `--paranoid` (six kernels: Lean default and paranoid, lean4lean, nanoda, con-leche, con-ron),
before the atlas: 11 min 40 s, all six accept the 89,850 declarations the claims depend on.

## Follow-ups

- `check_statement_lock.py` / `statement-lock.yml`: remove the `statement-change` label on every
  push; never let it relax toolchain, workflow or vendored-code changes.
- `blueprint/export_blueprint.py`: refuse `% \leanok`, duplicate labels, `\proves` and unparseable
  environments itself (today `claims.py` judges whatever the exporter credits, so nothing unjudged
  is credited, but the exporter should not credit a commented-out `\leanok` at all).
- Branch protection on `main` (repository settings, see D1).
- `lean_source.py`: universe-polymorphic names (`foo.{u}`), `mutual … end`, `«…»` identifiers. Today
  a misparse fails closed (a claim not found on the base is refused).
