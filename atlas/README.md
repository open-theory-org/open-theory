# atlas/

The registry of the assumption space, the theorem space and the bridge between real tasks and
regions ([docs/atlas.md](../docs/atlas.md)).
The generated overview is [map.md](map.md), and its machine-readable form [atlas.json](atlas.json) (cells
with their covering and touching theorems, instances × pairs, bridge status per access model, gap
views, unreached blueprint entries). `tests/regression/check_atlas.py` checks every card and
regenerates both (`--write`).

Each card is Markdown with a TOML header between `+++` lines, then a `#` title and a short text.
Ids are unique across the atlas. Every hand-written card becomes a node of the blueprint graph;
generated cards (below) are grouped into one node per family.

## assumptions/&lt;axis&gt;/&lt;id&gt;.md: one primitive

```toml
id = "iid"
axis = "sampling"            # task | population | sampling | architecture | algorithm | objective
family = "independent"       # grouping within the axis
status = "defined"           # defined (in formal/core/Assumptions) | informal (older declaration only) | planned (no Lean)
lean = ["OpenTheory.Assumptions.Sampling.IID"]
reuses = ["StatLean: sampleLaw"]
implies = [{ id = "exchangeable", lean = "OpenTheory.Assumptions.Sampling.IID.exchangeable" }]   # optional, proved
# an implication may need extra premises: { id = "kernel-invariant", lean = "…", with = ["invariant"] }
# specializes = "is-hom"     # optional: the Lean definition is an instance of this generator (checked)
references = []
```

## instances/&lt;id&gt;.md: a point or partly specified region

```toml
id = "modular-addition"
name = "Modular addition"
kind = "elementary"          # elementary | compositional | real-world
fixes = { task = ["deterministic", "group-law"], population = ["uniform"], sampling = ["without-replacement"] }
unknown = []                 # world axes with no known structure (real-world tasks)
lean = ["OpenTheory.Assumptions.Instances.ModularAddition.region"]   # definitions
facts = ["OpenTheory.Assumptions.Instances.ModularAddition.target_isAddHom"]   # proved structure
evidence = []                # links to experiments in open-theory-research, or paths here
references = [{ key = "power2022grokking", relation = "background" }]
```

## theorems/&lt;id&gt;.md: one guarantee

```toml
id = "catoni-pac-bayes"
quantity = "T4"              # T1 identifiability … T4 statistics
modality = "upper"           # upper | lower | universal
status = "proved"            # proved | sorry | open | published (in a paper, not in Lean)
region = ["iid", "bounded01", "finite-class"]
region_lean = "informal"     # statement: the Lean statement uses these primitives (checked); informal: mapped by reading
lean = ["OpenTheory.PACBayes.catoni_pacBayes"]
blueprint = "thm:catoni_pac_bayes"   # optional
references = [{ key = "catoni2007pac", relation = "formalizes" }]
```

Upper bounds and universality transfer down to every subregion (`Holds.mono`); lower bounds transfer
up to every larger family (`minimaxExcess_mono`).

## bridge/&lt;id&gt;.md: from real tasks to regions

The third part of the atlas: distance, local-to-global, tester, transfer and limit cards, which say
how to decide from queries that a task lies near a region, what survives the move, and which regions
no sample-based test can detect. Format: [bridge/README.md](bridge/README.md). `check_atlas.py`
checks their fields, ids, Lean names and primitives, lists them and the world-primitive bridge
status in `map.md` (part III), and gives each card a blueprint node `atlas:bridge:<id>`.

## chapters.toml: the part of each blueprint chapter

The blueprint has no `\part`. `chapters.toml` lists, under `[assumptions]`, `[theorems]` and
`[bridge]`, the titles of the `\chapter`s of `blueprint/src/content.tex` that belong to that part
(the Introduction excepted). `check_atlas.py` fails when a chapter has no part or a title is not a
chapter, and writes the assignment to `atlas.json` (`chapters`), where the platform map reads it.

## assumptions/&lt;axis&gt;/generated/&lt;source&gt;-&lt;family&gt;.toml: generated primitives

Written by `tools/atlas/generate.py`; do not edit. One primitive is generated for every case of a
generator that exists in Mathlib or TorchLean, so that the assumption space covers every structure
they define, not only the ones someone carded by hand:

| Source | Generator | Generated Lean definition | Axis |
| --- | --- | --- | --- |
| `hom` | `Task.IsHom` | `Is<F> … f := Task.IsHom F f`, for every type `F` with a `FunLike`/`EquivLike` instance (`→+`, `→ₗ[R]`, `→o`, `C(·,·)`, `≃ᵢ`, …) | task |
| `quotient` | `Task.Respects` | `Respects<s> … f := Task.Respects s f`, for every `Setoid`-valued definition | task |
| `kernel` | named kernel | `Is<κ₀> … κ := κ = κ₀ …`, for every `Kernel`-valued definition of `Mathlib.Probability` | task |
| `law` | named law | `Is<μ₀> … P := P = μ₀ …`, for every `Measure`/`PMF`-valued definition of `Mathlib.Probability` | population |
| `predicate` | unbundled predicate | `Sat<P> … f := P … f`, for every `Prop`-valued Mathlib definition or structure with an explicit argument that is a map, the first such being the object and the other explicit arguments parameters placed before it (`Monotone`, `Continuous`, `Measurable`, `LipschitzWith K`, `ContDiff 𝕜 n`, `ContinuousOn f s`, `IntegrableOn f s μ`, …); through the canonical forms it also applies to the map generating a population or sampling law | task |
| `measure-predicate` | predicate on a law | `Sat<P> … P := P … P`, for every `Measure α → Prop` (`IsProbabilityMeasure`, `SigmaFinite`, `NoAtoms`, `IsGaussian`, …) | population |
| `kernel-predicate` | predicate on a kernel | `Sat<P> … κ := P … κ`, for every `Kernel α β → Prop` (`IsMarkovKernel`, `IsFiniteKernel`, …) | task |
| `torch-op` | operator | `UsesOp<op> g`: the TorchLean IR graph has an `op` node | architecture |
| `torch-activation` | activation | `IsActivation<k> σ := σ = Kind.applySpec k` | architecture |
| `torch-optimizer` | update rule | `Is<Opt>Update u := u = Opt.update` | algorithm |
| `torch-layer` | neural-network layer | `IsLayer<L> f := f = L`, for every definition of a TorchLean `NN.Spec.Layers` module (losses excluded) that maps data over the scalar type (tensors, tensor packs, parameter or state structures) to such data: activations, softmax, attention, normalizations, positional encodings, embeddings, dropout, convolutions, pooling, recurrent cells, selective scans; TorchLean's building blocks of a layer (`layerBuildingBlocks`) are skipped | architecture |
| `torch-loss` | loss | `IsLoss<L> loss := loss = L`, for every definition of `NN.Spec.Layers.Loss` that maps a prediction and a target to the scalar type (MSE, MAE, Huber, cross-entropy, binary cross-entropy, hinge, Poisson, cosine, log-cosh) | objective |

Each file holds one `[[card]]` table per primitive, with the fields of a hand-written card plus
`generated = true`, `source`, `key` (the Mathlib/TorchLean constant) and `title`; `twin` names a
hand-written card for the same Mathlib type. `implies` lists every proved inclusion:
`Is<F> f → Is<G> f` between bundled maps (Mathlib's coercion keeps the function; the proof is
`fun ⟨φ, h⟩ => ⟨φ, h⟩`), `Sat<P> x → Sat<Q> x` between predicates (proved by the Mathlib lemma or
instance it names; its other hypotheses may only be instances, kept as instance arguments, or
side conditions on the parameters such as `1 ≤ n`, kept as hypotheses and listed in the entry's
`condition`; never a second hypothesis on the object), and `Is<F> f → Sat<Q> f` (a Mathlib lemma
`Q ⇑φ`). `cover = true` marks the edges of the transitive reduction of the unconditional
inclusions, and the conditional ones that no unconditional path implies. The Lean files are
`formal/core/Assumptions/Generated/<Source>/<Family>.lean` (inclusions: `Generated/HomEdges/`,
`Generated/PredEdges/`; `Generated/All.lean` imports every module).

How it is produced and checked:

1. `tools/atlas/Enumerate.lean` (run by `generate.py` with `lake env lean --run`) imports Mathlib
   and the built TorchLean modules, finds every case, prints the declaration with Lean's
   delaborator and elaborates the printed text; it keeps what elaborates and records the error
   otherwise. Output: `tools/atlas/enumeration.json`.
2. `generate.py` writes the Lean modules (each imports only the modules its declarations use), the
   cards and `tools/atlas/coverage.json` (every case found, with status `generated`, `carded`,
   `skipped` or `failed`), then builds every generated module with `lake build`, dropping any
   declaration that does not compile with its narrow imports.
3. `tests/regression/check_atlas.py` validates the generated cards like hand-written ones,
   recomputes all generated files from `enumeration.json` and fails if they differ, and fails if a
   case is neither generated, carded nor excluded in `tools/atlas/exclusions.toml` (a rule or a
   case, each with a reason). `atlas/map.md` reports the counts (section I.3).

Generated cards are grouped in one TOML file per source and Mathlib area rather than one Markdown
file each, and `map.md` and the blueprint show one node per such family (listing its Lean names)
and one node per family of inclusions: with hundreds of primitives and inclusions, one graph node
each would make the dependency graph unreadable.

Regenerate after a Mathlib or TorchLean bump:

```bash
uv run --python 3.12 --no-project python tools/atlas/generate.py           # enumerate, write, build
uv run --python 3.12 --no-project python tests/regression/check_atlas.py --write
```
