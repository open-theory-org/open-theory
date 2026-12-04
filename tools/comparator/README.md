# Comparator: judging credited proofs

`lake comparator` (Lean 4.35) judges a solution against a challenge: each named theorem has the
challenge's statement (compared as kernel terms, with every definition it uses), uses only the
permitted axioms, and is accepted by the kernel after a replay of the export. The solution is
built and exported inside a bubblewrap sandbox.

Here the challenge is the base commit, the solution is the pull request, and the named theorems are
everything the repository credits. CI: [`.github/workflows/comparator.yml`](../../.github/workflows/comparator.yml).

| Step | Script | Runs on |
| --- | --- | --- |
| What is claimed; blueprint and catalog metadata locked against the base | `claims.py` | base scripts, pull request as data |
| Base toolchain and dependencies, generated `ComparatorRoot` | `prepare.py` | both checkouts |
| Challenge export of the base | `export_challenge.py` | base checkout |
| Trusted push-to-main challenge/deps artifact fetch & packing | `fetch_trusted_artifact.py` | base & judge jobs |
| Judge | `lake comparator --challenge-from-export` | pull request, sandboxed |
| Sandbox on Ubuntu 24.04 | `setup_sandbox.sh` | runner |

A claim is a Lean theorem behind a blueprint node whose proof carries `\leanok` (read as the
exporter reads it), or behind a `verified` catalog entry; claims of the base and of the change are
both judged, and whether a name is a theorem is decided by the base. A generated atlas node (every
`\lean{…}` name under `OpenTheory.Assumptions.Generated.`) is not a claim: it is the generator's
output, a pure function of Mathlib and the generator, built and axiom-audited by the Lean job. A
Mathlib bump may rename or drop it, and it may not carry a `% proved-by:` line. On a push to `main` the judge
runs with `--paranoid`: every checker bundled with Lean must accept too. Branch protection requires
the one check `Comparator gate`, which fails unless every job succeeded.

What it rejects is pinned by [`tests/conformance/comparator_conformance.py`](../../tests/conformance/comparator_conformance.py):
same text with a changed meaning (a local macro), a changed definition, `sorry`, an extra axiom,
`native_decide`, a declaration added with the kernel check switched off, a definition claimed as a
theorem.

Not judged by comparator, by design:

- a new statement: it lands first with `sorry`, reviewed; its proof comes in a later pull request;
- a toolchain or dependency change: `prepare.py` refuses it, a maintainer reviews it by hand.

Locally (macOS has no bubblewrap), only on your own code:

```bash
python3 tools/comparator/claims.py --base . --head . --out /tmp/claims
python3 tests/conformance/comparator_conformance.py --no-sandbox
```
