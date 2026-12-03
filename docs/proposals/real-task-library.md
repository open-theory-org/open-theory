# Proposal: a library of real tasks, datasets and models

Status: proposed (2026-12-01).

## Goal

A library of real tasks, datasets and models that OpenTheory can make claims about. Each item has one
assurance level, links to its atlas region, and is cited by the certificates that use it. The trusted
base does not grow beyond one CI hash check (see [Trusted base](#trusted-base)). The Lean kernel and
the Lean statements stay the only things trusted for a `verified` claim.

The library closes the chain the atlas already draws. A theorem holds on a region. A bridge card
places a real task near that region. A certificate then gives numbers for a pinned model on a pinned
dataset.

## What "verified" can mean

No proof shows that data is true about the world, or that a model is good in general. Here is what
the kernel can check for each object:

| Object | Verified means | Never verified (it stays an assumption) |
| --- | --- | --- |
| Dataset | The bytes are pinned by hash. The rows the certificate uses are a Lean term bound to those bytes. Facts about that finite object are kernel-checked: row counts, label set, value ranges, no duplicates, disjoint splits, a view derived by a Lean function. | That the rows are IID draws from the deployment law (A1). That the labels are the truth (A4). That the test rows did not influence training (A2). |
| Model | The weights are pinned by hash. The forward pass is a Lean definition in exact arithmetic, and the kernel re-runs it. Properties are proved about that exact function (accuracy on pinned rows, a Lipschitz bound, an invariance: L1 to L3 of the [plan](../PLAN.md)). | That this function is what runs in production (A3), unless the weights are open and the hash matches. |
| Task | Synthetic tasks: the task is a Lean definition with proved primitives (`sparse-parity`, `modular-addition`). Real tasks: a kernel-checked tester run, under a `proved` bridge card, shows that the task lies in `Near ε R`, except with probability `exp(-2 m t²)`. | The access model's premise, for example that the tester's samples are IID. |

A4 can still be bounded by a rate. A gold relabelling of a beacon sample, done with
`judged-rate` or `pool-rate`, certifies "label error rate ≤ p with confidence 1 − δ" on the committed
dataset, under A5–A7 and A9. That certified rate is the strongest label claim the library can make,
and it is recorded as a fact of the dataset.

## What exists already

Most of the library is already in the repo. What is missing is the dataset and the model as objects
of their own.

| Piece | Where today | Gap |
| --- | --- | --- |
| Task | [`atlas/instances/`](../../atlas/instances/): `kind = "elementary"` (Lean region, proved primitives) or `"real-world"` (`mnist`, structure `unknown`) | Not linked to its datasets. No location results. |
| Model family | [`specs/models/`](../../specs/models/) (`quantized-mlp`, `relu-mlp`) | No card for a saved artifact. The two digits networks exist only inside certificate Lean files. |
| Dataset | Nowhere. The digits rows are inlined in [`formal/certificates/CertifiedDigits/`](../../formal/certificates/CertifiedDigits/) | No manifest, no hash, no license, no facts beyond `trainingRows_length`. |
| Result | [`atlas/certificates/`](../../atlas/certificates/) (three digits certificates), [`catalog/guarantees/`](../../catalog/guarantees/) | A certificate names a theorem and a Lean file, not the model and dataset it is about. |
| Locating a task | [`atlas/bridge/`](../../atlas/bridge/): distance, local-to-global, tester, transfer, limit; `Bridge.locate` | Never run on a real task. |
| Binding evidence | [`specs/evidence/`](../../specs/evidence/README.md): weights digest, held-out hash, attestation (planned) | Only described. No CI job checks a hash. |

## Design

### Four objects, two new folders

| Object | Lives in | New? |
| --- | --- | --- |
| Task | `atlas/instances/<id>.md`. A benchmark is an instance ([docs/atlas.md](../atlas.md) §1). | New fields: `datasets`, `located` |
| Dataset | `catalog/datasets/<id>.toml` | new |
| Model | `catalog/models/<id>.toml`. A saved member of a family in `specs/models/`. | new |
| Result | `atlas/certificates/<id>.md` | New fields: `model`, `dataset`. `level` is computed. |

The catalog is the place for artifacts that carry a level. The atlas is the place for mathematical
positions. So datasets and models go in the catalog, and tasks stay in the atlas.

### Manifests

A dataset (the values shown are for the first entry; `…` means to be filled):

```toml
id = "digits-8x8"
name = "Handwritten digits, 8×8 grey levels"
task = "digits-8x8"                     # atlas/instances/<id>
level = "verified"                      # verified | specified | experimental
binding = "inline"                      # inline | hash | committed-pool | none (table below)
license = "…"
source = "…"                            # upstream origin of the bytes
assumptions = ["A4-labels"]             # what no check gives; A1 belongs to the claim, not the data
producer = "open-theory-methods: methods/statistical/quantized_mlp_certificate.py"

[[files]]
name = "digits.csv"
sha256 = "…"                            # the identity; URLs are only mirrors
bytes = 0
urls = ["…"]

[splits]
train = { rows = 1400, lean = "OpenTheory.QuantizedMLPDigits.trainingRows" }
heldout = { rows = 397, lean = "…" }

[views]                                 # a derived dataset: a Lean function of its parent, kernel-checked
pooled16 = { of = "train", map = "…", lean = "…" }

[lean]
facts = ["OpenTheory.QuantizedMLPDigits.trainingRows_length", "…"]
```

A model:

```toml
id = "digits-mlp-64-16-10-2bit"
family = "quantized-mlp"                # specs/models/<id>
level = "verified"
mode = "verified-implementation"        # as for methods
binding = "inline"
trained_on = ["digits-8x8:train"]       # recorded, not checked (A2 is a protocol)
producer = "…"

[[files]]
name = "weights.json"
sha256 = "…"
bytes = 0
urls = ["…"]

[lean]
weights = "OpenTheory.PACBayesMLPDigits.network"
semantics = "OpenTheory.QuantizedMLP.scoresOfWeights"
facts = []                              # L2 / L3 properties of this exact function
```

### Binding the bytes to Lean

| `binding` | How | Checked by | Fits |
| --- | --- | --- | --- |
| `inline` | Rows or weights are Lean literals generated from the hashed file. CI regenerates them and compares. Option to test: `include_str` (in Lean core) plus a parser written in Lean, so the elaborator reads the file and the kernel parses it. | CI hash, then the diff or the parse | Files of about 100 KB today (the digits certificates) |
| `hash` | Lean holds only what the claim needs. The manifest pins the rest. | CI hash comparison (the "weights digest" row of `specs/evidence/`) | Open weights too large to inline |
| `committed-pool` | A commitment before a beacon round. Lean holds the beacon sample, as `pool-rate` does today. | The kernel on the sample, under A5–A7 | Datasets too large for the kernel |
| `attested` | A TEE or zkVM receipt | The vendor's verifier (planned) | Served models |
| `none` | Nothing | Nothing | Experimental only |

The evidence rule still applies: evidence that the verifier cannot recheck is listed as an
assumption, never as checked.

### Levels

These are the three levels of [assurance-levels.md](../../specs/protocols/assurance-levels.md),
applied to each object:

| | verified | specified | experimental |
| --- | --- | --- | --- |
| Dataset | `inline` or `committed-pool`. Every listed fact is kernel-checked. | The facts are stated in Lean but checked by a named script over the full bytes, because the data is too large for the kernel. | Manifest and hash only. Facts are measured. |
| Model | The forward pass is a Lean definition in exact arithmetic. The weights are bound, and the kernel re-runs them. | The architecture is specified in Lean (`specs/models`, TorchLean), but the model runs in floating point. | Hash and card only. |
| Task | A synthetic instance with proved primitives, or a real task located by a kernel-checked tester under a `proved` bridge card | Located under an `open` bridge card (the check is in Lean, the constant is not) | Structure unknown, or evidence from `open-theory-research` |

The composition rule does not change. A certificate's level is at most the lowest level among its
model, its dataset and its methods. Its assumptions are the union of theirs.

### How a result is put together

```mermaid
flowchart LR
  DS["Dataset<br/>catalog/datasets"] -->|samples or queries| TS["Tester run<br/>atlas/bridge"]
  TK["Task<br/>atlas/instances"] --> TS
  TS -->|"task ∈ Near ε R"| TR["Transfer<br/>atlas/bridge"]
  TH["Theorem on R<br/>atlas/theorems"] --> TR
  TR --> CE["Certificate<br/>atlas/certificates"]
  MD["Model<br/>catalog/models"] --> CE
  DS --> CE
```

There are two routes. Theorems that need no structure on the task, such as held-out error under
`iid`, go straight from the model and the dataset to a certificate. This is how the digits
certificates work today. Theorems on a region `R` also need the task located near `R`, and they cost
the transfer price in `ε`.

## Storage and repositories

- **Bytes stay out of git.** The exception is inline Lean literals within a size budget. All other
  bytes live in a content-addressed store: the Hugging Face Hub (with a pinned revision) for
  day-to-day use, and Zenodo (with a DOI) for archiving. The `sha256` is the identity, and the URLs
  are mirrors. CI caches by `sha256`. When a license forbids redistribution, the manifest keeps the
  hash and the upstream URL only.
- **This repo** holds the manifests, the Lean bindings and facts (`formal/certificates/<Name>/`),
  task regions (`formal/core/Assumptions/Instances/`) and the checks.
- **open-theory-methods** holds the untrusted producers: exporters, trainers and testers.
- **open-theory-research** holds experiments. Anything there is `experimental` by definition.

## CI

1. `check_catalog.py` also reads `catalog/datasets/` and `catalog/models/`. It checks the schema and
   that every Lean name exists. For `verified`, it checks that the binding is `inline` or
   `committed-pool` and that there is at least one kernel fact. It also checks the composition rule
   on certificates.
2. `check_atlas.py` checks that the `datasets` and `located` fields of instance cards and the `model`
   and `dataset` fields of certificate cards resolve.
3. New: `tests/integration/check_artifacts.py`. It fetches each file (from the `sha256` cache),
   compares the hash, regenerates the `inline` Lean and compares it with the file.
4. Unchanged: `lake build`, the axiom audit and the comparator. A `verified` dataset or model is a
   `verified` catalog entry, so the comparator judges its `facts` (D3 of
   [comparator.md](comparator.md)).

## Trusted base

One addition: CI's hash comparison, which binds a file to its manifest. It is trusted in the same way
as GitHub-hosted runners already are. The exporters stay untrusted. If an exporter produces wrong
literals, the diff in step 3 rejects them. With `include_str`, the comparison is done by the
elaborator and the kernel instead.

## Rollout

1. **Schemas, no new Lean.** `catalog/datasets/README.md` and `catalog/models/README.md`, with the
   checker extended. Backfill the digits dataset and the two digits networks (16–4–10 and
   64–16–10), pointing at the existing `CertifiedDigits` names. Add a `digits-8x8` instance (a
   different input space from `mnist`). Add `model` and `dataset` to the three digits certificates.
2. **Hash job.** Publish the digits bytes and weights. Add `check_artifacts.py` with its cache.
3. **Dataset facts.** Kernel facts on the digits rows: the label set, disjoint train and held-out
   splits, and the 16-feature view as a Lean pooling of the 64-feature rows. Statements land first,
   proofs in the next PR.
4. **First located real task.** Run one `samples`-access tester from `atlas/bridge/` on
   `digits-8x8`. Either outcome is recorded as a certificate.
5. **First large dataset.** One dataset too large for the kernel, through `committed-pool`, plus a
   certified label-error rate from a gold audit. One floating-point model, at `specified`.

## Open questions

- **Binding.** Should `inline` use `include_str` plus a Lean parser, or a regenerate-and-diff in CI?
  To decide: measure the kernel time of each on the digits files.
- **Judging generated facts.** Should kernel facts about exported data be judged by the comparator
  (two PRs per dataset), or treated like generated atlas nodes (not judged, credit no one)?
- **Store.** Hugging Face Hub, Zenodo, or a bucket of our own? Who pays, and who can delete?
- **Network in CI.** Should `check_artifacts.py` be a required check (flaky downloads) or a nightly
  job?
- **Platform feed.** Should the library go into `blueprint/blueprint.json`, or into a separate
  generated index?
- **A2.** Commit-before-training stays a protocol until the transparency log exists. Should
  `trained_on` stay unchecked until then?
