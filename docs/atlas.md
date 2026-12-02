# The atlas: assumptions, theorems, bridge

OpenTheory organizes the mathematics of deep learning in three parts.

| Part | Holds | Organized by | Lean |
| --- | --- | --- | --- |
| **Assumption space** | learning problems | six axes | `Assumptions.Setting`, `Assumptions.<Axis>` |
| **Theorem space (legacy projection)** | theorems proved about regions of problems | 4 quantities × 4 modalities *(legacy descriptive overlay; see `docs/design/FOUNDATIONS.md`)* | `Theory.Pillars` |
| **Bridge** | how to decide from samples or queries that a real task lies near a region, what survives, and what no test can detect | five kinds of card, two access models | `Assumptions.Near`, `Bridge.*` |

The first two say what is true where. The bridge says how a real task, whose structure nobody
gives us, gets a theorem. The generated map, [atlas/map.md](../atlas/map.md), has the same three
parts, each with its gaps, a fourth, **open questions**: the units of open work, as opposed
to the cells, which index coverage. They are the empty (quantity, modality) pairs, the instances ×
pairs with no theorem, the *unmatched bounds* (an upper theorem on `R` and a lower one on `R'` of
the same quantity are matched when `R ⊆ C(R')`, so both hold on both regions; matching does not
mean the rates agree), cards not yet proved, and blueprint entries that no card reaches, and a fifth,
**literature**: how much of a reference literature the frame can state (fit rate) and what the
results that do not fit ask of it ([atlas/literature/](../atlas/literature/)). An *open* theorem card
is a sourced question (a precise claim nobody has proved); it is listed on the gap it would close
and never counts as coverage. Gaps that are not questions are dismissed with a reason in
[atlas/gaps.toml](../atlas/gaps.toml). Everything
the map computes is also in [atlas/atlas.json](../atlas/atlas.json), so other tools never
reimplement the closure, modality and access rules. The blueprint's chapters belong to the three
parts too: [atlas/chapters.toml](../atlas/chapters.toml) assigns each `\chapter` of the blueprint to
one part, and `atlas.json` (`chapters`) carries the assignment.

The [deep-learning research programme](../atlas/programme/README.md) adds parameterized
[assumption profiles](../atlas/programme/assumptions.md) and
[theorem targets](../atlas/programme/theorems.md) over combinations of assumptions.
It records precise propositions before they enter the Lean proof workflow.

## 1. The frame

| Object | What it is | In Lean |
| --- | --- | --- |
| point | one fully specified learning problem | `Assumptions.Setting` |
| primitive | a condition on one axis (IID, junta, squared loss…) | a `Prop` in `Assumptions.<Axis>` |
| region (family) | the settings satisfying some primitives | `Assumptions.Region` (a `Set` of settings) |
| instance | a named point or region, such as modular addition | `Assumptions.Instances.*` |
| theorem | one quantity (T1–T4) in one modality (`upper`, `lower`, `universal`, `exact`) on one region | `Holds R G`, or a statement with those hypotheses |
| generalization | the same `upper` or `universal` result on a larger region | `Holds.mono` read backwards |

Benchmarks are not a separate category: a benchmark is an instance. A real-world task such as
MNIST is an instance whose task and population structure is *unknown*, so only theorems that
need no structure on those axes apply to it. Papers are not organizing units either: a paper is
a source, and its definitions become primitive cards and its results theorem cards.

## 2. The assumption space: six axes

| Axis | Field of `Setting` | Mathematical object | Reused from |
| --- | --- | --- | --- |
| population | `population` | law `P_X` of one input | Mathlib `Measure` |
| task | `task` | Markov kernel `P_{Y∣X}` | Mathlib `Kernel` |
| sampling | `sampling` | law of the whole dataset | StatLean `sampleLaw`, Mathlib `Measure.pi`, `Measure.bind` |
| architecture | `model` | `θ ↦ f_θ` | TorchLean MLPs, `Models.*` |
| algorithm | `algorithm` | initial law and transition kernels of the training state | TorchLean `Optim.*` |
| objective | `loss` | loss of an output against a label | StatLean `risk`, `empRisk`, `bestRisk` |

**Why task, population and sampling are three axes.** The law of one example is
`population ⊗ₘ task`. `exists_population_task` proves that this loses nothing: every law on
`X × Y` (with `Y` standard Borel) splits this way, by Mathlib's disintegration. So the true
distribution is fully described by a population and a task. Sampling is a third, independent
choice: it says how the dataset reaches the learner. IID is one option; drawing without
replacement, as in the grokking protocol for modular addition, is another, and it is not IID.

**Nothing is missing: canonical forms** (`Assumptions.Canonical`, all proved). On standard Borel
spaces every random object of a learning problem is a deterministic map applied to uniform noise
`U` on `[0, 1]`:

| Axis | Canonical form | Theorem |
| --- | --- | --- |
| population | `x = f(U)` | `population_canonical` (Mathlib `Measure.exists_measurable_map_eq`) |
| task | `y = g(x, U')` | `task_canonical` (Mathlib `Kernel.exists_measurable_map_eq_unitInterval`) |
| sampling | example `i` is drawn by a kernel from the previous ones: `zᵢ = hᵢ(z₁…zᵢ₋₁, Uᵢ)` | `sampling_canonical`, `sampling_noise_canonical` (iterated `condKernel`) |

So any population, task and sampling law is a point of the space, and a structure on any of the
three axes is a structure on a measurable map. The four dimensions of sampling are conditions on
the chain `hᵢ`: dependence on the past (`Chain.IgnoresPast`, `Chain.Markov`), identity of the
laws (`Chain.IdenticalSteps`; IID is "ignores the past + identical steps",
`exists_iid_iff_exists_chain`), the pool rule (`WithoutReplacement`, `FixedDesign`) and corruption
(`Contaminated`, `Shifted`).

**Scope.** `Setting` covers supervised learning, regression, generative modelling (`X = Unit`)
and conditional generation with a fixed sample size. `Assumptions.Extensions` defines the data
laws beyond it, as separate types that are not yet fields of `Setting` (no region or theorem
quantity is stated over them yet): streams for online learning (`StreamSampling`, Ionescu–Tulcea
`Kernel.traj`), random sample sizes (`RandomSizeSampling`, including stopping a stream at a stopping
time), and learner-dependent data for active learning, bandits and RL (`AdaptiveProtocol`: the next
example depends on the learner state; a protocol that ignores the state is an ordinary stream,
`exampleStream_eq_ofKernels`). At a fixed sample size they enter the frame as primitives: the first
`n` examples of a stream (`stream-prefix`; IID is the prefix of the IID stream) and of an adaptive
protocol (`protocol-prefix`, a joint condition on sampling and algorithm), as `stationary`,
`markov-chain` and `adaptive` already are. Quantities over the whole stream (regret, random sample
sizes, `n → ∞`) wait for a scope extension. Out of scope: spaces that are not standard Borel.

**Joint conditions.** Some hypotheses span several axes at once: the empirical risk is smooth,
convex or Polyak–Łojasiewicz in `θ` (model, loss and data together), the tangent kernel at
initialization is well conditioned, the population loss is normal-crossing (task, population and
architecture). They are primitives of a seventh group, `joint` (`atlas/assumptions/joint/`), each
listing the axes it `spans`; their regions are given by `Region.satisfies`. Like the learner's
axes, they carry no bridge status.

**Any assumption is a region** (`Assumptions.Logic`). `Region.satisfies P` is the region of any
Lean predicate `P` on settings, with axis-wise forms (`Region.ofTask`, …) and `Task.ViaNoise` for
structure on the noise map. Union, intersection, difference, parametric unions and pullbacks come
with their `Holds` transfer lemmas. Named primitives are labelled shortcuts, not a limit on what
can be stated.

**How the axes are made systematic.** No list of named structures (groups, juntas, …) can
cover every case. Each axis is instead built from a few **generators**, each parametric over all
of Mathlib, so that any structure Mathlib defines is an instance of one of them. Named
structures are kept as primitives, and proved lemmas connect each one to its generator (`→` in
the map, one edge in the graph).

**Generated coverage** (`tools/atlas/`, `Assumptions.Generated`). A Lean metaprogram
(`tools/atlas/Enumerate.lean`) walks the whole Mathlib and TorchLean environment and lists every
bundled map type, setoid, measure and kernel definition, predicate on functions and on measures,
TorchLean IR operator, activation and optimizer. For each, `tools/atlas/generate.py` emits a Lean
primitive (an instance of its generator) and a card, and every inclusion between them (ring hom ⇒
additive hom, …) as a theorem the kernel checks; candidates that do not elaborate are dropped,
never assumed. `check_atlas.py` fails when a case found by the enumerator is neither generated
nor listed with a reason in `tools/atlas/exclusions.toml`; the map's coverage section gives the
numbers. After a Mathlib or TorchLean bump, rerun `generate.py`.

| Axis | Generators (parametric over Mathlib) | Named instances (examples) |
| --- | --- | --- |
| task | **morphism** `IsHom F f`, for any Mathlib map type `F`; **quotient** `Respects s f`, for any `Setoid`; **dictionary** `Sparse R D k f`; **composition** `ComposedOf P Q f`; regularity and computability predicates; noise as kernel constructions | additive, linear, order, lattice, continuous, equivariant and graph morphisms; group law; invariance (orbit relation); junta, factorization, multi-index (`Setoid.ker`); Fourier-sparse; Lipschitz, Hölder, smooth, analytic; computable, regular language; noiseless, additive noise, no signal, label flips, latent composition, sufficient statistic |
| population | **named law**: every law of `Mathlib/Probability/Distributions` (CI fails if one is missing); **constructors** product, pushforward (latent-variable and manifold models), mixture, density, conditioning; **properties** | Dirac, uniform, Bernoulli, binomial, Poisson, geometric, Gaussian (real, standard, multivariate), exponential, gamma, beta, Cauchy, Pareto, random subsets, Erdős–Rényi graphs; bounded, finite or sub-Gaussian, finite moment, invariant, low-dimensional, density |
| sampling | **chain of kernels** (canonical form) with its four dimensions; **independent** (IID, non-identical, fixed design); **symmetric** (exchangeable, mixture of IID); **finite** (without replacement, design-based); **corrupted** (contamination, shift); **beyond fixed n** (streams, random size, adaptive) | |
| architecture | **the model grammar** (`Models.Grammar`): a point-free grammar over TorchLean primitives (GraphSpec chains and DAG operators, plus TorchLean spec layers) with `seq`, `par`, `residual`, `stack`, `scan`, `tie`; structural predicates (depth, width, residual, attention, weight tying, recurrence) and the task generators applied to `θ ↦ f_θ` | MLP, residual MLP, autoencoder, CNN, Transformer encoder, decoder and encoder–decoder, RNN, GRU, LSTM, GCN, S4, gated and selective Mamba, Seq2seq, VAE: each a grammar term **proved equal** to TorchLean's specification; ReLU networks agree pointwise with one of finitely many affine maps (`PiecewiseAffine`, no condition on the pieces' regions), bias-free ones are positively homogeneous |
| algorithm, objective | initialization laws, GD, SGD, TorchLean optimizer updates; loss range, form and regularity | |

What "systematic" means:
- Every structure Mathlib has is reachable: as an instance of a generator, as a generated
  primitive (checked mechanically against the enumeration of Mathlib and TorchLean), or through
  `Region.satisfies`.
- A region is any conjunction of primitives.
- Every primitive's status is explicit: *defined*, *informal* or *planned*.
- Every relation between primitives is a proved lemma.
- Every cell of the space has an explicit status: each primitive × quantity × modality cell is
  *covered*, *partial* or *open* (`upper` and `universal` results pass down and `lower` bounds pass
  up through proved implications), and each world-axis primitive (task, population, sampling) has,
  under each access model (`samples`, `queries`), bridge status *testable*, *untestable*, *split*
  (both a tester and a limit, under different hypotheses or alternatives) or *open*.

Structures Mathlib does not have (Sobolev and Barron spaces, RKHS norms, curved manifolds)
are planned primitives.

## 3. The legacy theorem-card projection: 4 quantities × 4 modalities

Every legacy theorem card names a descriptive **quantity** (`T1`–`T4`, what is measured) and a **modality**
(`upper`, `lower`, `universal`, `exact`, what is proved about it on the region). Per [`docs/design/FOUNDATIONS.md`](design/FOUNDATIONS.md), these labels are strictly a descriptive overlay for legacy atlas cards and never define, partition, or restrict the formal generative theorem space.

| Quantity | Question | Lean (`Theory.Pillars`) |
| --- | --- | --- |
| T1 identifiability | does the data determine what must be learned? | `Identifiable` |
| T2 approximation | can the architecture represent it? | `approxError` |
| T3 optimization | what does the optimizer output? whether it fits the data, and which solution it reaches (its limit, implicit bias, plateaus, the landscape it moves on) | `optError`, `TrainsTo` |
| T4 statistics | does the trained model perform on the population? | `excessTail`, `Generalizes`; lower: `minimaxExcess`, `informationLimit` |

| Modality | Meaning | Transfer between regions |
| --- | --- | --- |
| `upper` | the quantity is controlled on the region (a guarantee) | to every subregion (`Holds.mono`) |
| `lower` | no method of the class does better on the region (a limit) | to every larger family (`minimaxExcess_mono`) |
| `universal` | the quantity does not depend on the details of the region (`Universal`) | to every subregion |
| `exact` | for one algorithm, the quantity is characterized on the region: a two-sided limit or an equality (where gradient flow ends, which solution it selects), not a bound on a class of methods | to every subregion |

`excessRisk_le` ties T2–T4 together: excess risk is at most approximation plus optimization plus
two generalization gaps. It is bookkeeping, not an explanation. The research is in bounding each
term from the primitives of a region.

**Transfer between regions.** Transfer follows the modality, not the quantity. Every `upper`,
`universal` or `exact` result passes *down* to subregions (`Holds.mono`, `Identifiable.mono`,
`Universal.mono`). Every `lower` bound — on any quantity — passes *up*: one hard instance gives
a lower bound for every family that contains it (`minimaxExcess_mono`).

**Coverage matrix (map II.2 — legacy descriptive projection).** Map II.1 arranges legacy theorem cards on the 4 × 4 quantity × modality grid.
Map II.2 scores every hand-written primitive against all 16 `(quantity, modality)` pairs — four
quantity columns (`T1`–`T4`), each showing four symbols for `upper`, `lower`, `universal` and `exact`
(theorems with empty region, holding on all settings, are listed apart above the table). Note: per [`docs/design/FOUNDATIONS.md`](design/FOUNDATIONS.md), `T1`–`T4` and the four modalities are strictly a legacy descriptive overlay, not a partition or completeness criterion for the formal theorem space. Through
proved implications, a theorem with region `R` *covers* a primitive `p` on downward modalities
(`upper`, `universal`) when `p` implies every primitive in `R`, and *touches* `p` when `R`
implies `p`; on the upward modality (`lower`) the two directions reverse. Each cell is covered
(`●` with the region in Lean, `●ⁱ` informal), partial (`◐`, touched or only non-proved) or open
(`·`), with summary counts by `(quantity, modality)` pair and axis and for generated primitives.
In map II.3, theorems applying to each instance are grouped by quantity and suffixed by `↑`
(`upper`), `↓` (`lower`), `≈` (`universal`) or `=` (`exact`).

## 4. The bridge: from a real task to a region

A theorem on a region `R` says nothing about a real task until the task is known to lie in `R`, and
real tasks are at best *near* a region. The bridge makes "near" precise and checkable.

| Kind | Says | Lean |
| --- | --- | --- |
| distance | how far two tasks (or populations) are, so `Near ε R` is a region | `Assumptions.taskDist`, `Near` |
| local-to-global | if a local check rarely fails on `f`, then `f` is within `c · rej` of `R` | `Bridge.LocalToGlobal` |
| tester | `m` draws estimate the rejection rate: accept ⇒ `Near (c (τ + t)) R`, except with probability `exp (-2 m t²)` (optionally `against` an alternative) | `Bridge.locate` |
| transfer | a guarantee on `R` holds on `Near ε R` at a stated price in `ε`; along the architecture axis, a guarantee for a model holds for an edited model (heads ablated, a circuit changed) at a stated price in the edit | `Bridge.Transfer`, `AttentionAblation` |
| limit | no test under its `access` model can locate `R` (optionally `against` an alternative, with `downward` propagation to subregions) | `Bridge.Limits` |
| certificate | a guarantee about one saved artifact (a trained network, a committed pool), an instance of a theorem or a spec claim with numbers the kernel checks, under stated assumptions (`atlas/certificates/`) | `CertifiedDigits.*` |

**Access model (`access` field).** Testability depends on how the task is accessed:

| Access | What the tester sees |
| --- | --- |
| `samples` | labelled examples `(x, f x)` drawn passively from the population |
| `queries` | evaluations of `f` at inputs chosen by the tester (membership queries) |

Whenever the tester can draw inputs from the population, queries simulate samples. This gives the
**simulation rule**:

- testable from `samples` ⇒ testable from `queries`;
- untestable from `queries` ⇒ untestable from `samples`.

Every `local-to-global`, `tester` and `limit` card with non-empty `primitives` must set
`access = "samples"` or `access = "queries"` (generic cards without primitives, such as
`bridge-tester`, omit it). Both `tester` and `limit` cards may also set `against` to name the
alternative primitive ids being separated or shown inseparable.

One generic tester (`Bridge.Tester`: soundness and completeness by Hoeffding) serves every
primitive with a local check; each primitive then needs only its local-to-global constant:

| Primitive | Access | Local check | Constant | Lean |
| --- | --- | --- | --- | --- |
| additive over `F₂ᵈ` (parity) | `queries` | `f x + f y = f (x + y)` | 1 (BLR, Fourier) | `Bridge.Linearity.blr` |
| additive, from a finite abelian group into any abelian group (modular addition) | `queries` | same | `(3 − √5)/2`, when `rej < 1/6` (majority vote) | `Bridge.LinearityZMod.blr` |
| invariant under a finite group (invariant population) | `queries` | `f (g • x) = f x` | 1 | `Bridge.Invariance.distToSet_le_rej` |
| symmetric under permutations of coordinates | `queries` | same, `g` a permutation | 1 | `Bridge.locate_symmetry` |
| `J`-junta | `queries` | flip a coordinate outside `J` | `|Jᶜ|/2` (hybrid argument) | `Bridge.Junta.exists_junta_dist_le` |
| `L`-Lipschitz, real-valued, finite input space of `N` points (uniform population) | `samples` | `\|f x − f x'\| ≤ L·d(x, x')` on uniform pairs | `N` (McShane extension; only informative with ≳ `N²` pairs, more than reading `f` at all `N` points) | `Bridge.Lipschitz.lipschitz_localToGlobal` |
| sampling: no shift between two laws (against `shifted`) | `samples` | two-sample gap on a finite test class | IPM, `4·|𝒯|·exp(−2ms²)` | `Bridge.Sampling.soundness` |

**What no test can detect** (`limit` cards, `Bridge.Limits`, proved). A `limit` card records a
proved no-go result: no test under its `access` model can locate the listed primitives, optionally
`against` an alternative, with `downward = true` propagating untestability to every subregion that
implies them. Both current limit cards have `access = "samples"`. A test of level α for "IID" has
power at most α against every mixture of IID laws (`mixtureOfIID_undetectable'`, card
`bridge-limit-mixture`, `iid` against `mixture-of-iid`, downward), so IID cannot be told apart
from mixtures of IID (de Finetti exchangeability) with one dataset; finite exchangeable laws
outside that class can be detected. And tasks equal almost everywhere give the same dataset law
(`untestable_of_ae_eq`, card `bridge-limit-ae-version`, `continuous` and `lipschitz`, downward),
so whether a real task `f : ℝ → ℝ` is continuous or Lipschitz (for any constant) is not testable
from samples of a population giving singletons zero mass (`exists_ae_eq_not_continuous`,
`exists_ae_eq_not_lipschitz`).

**World primitives × bridge (map III.2).** Every hand-written primitive on the world axes (task,
population, sampling) has a row with one column per access model (`Samples` and `Queries`). Under
each access model, a cell is:

- *testable*: a proved `local-to-global` or `tester` card covers the primitive under that access
  model (under `Queries`, this includes every primitive testable from `samples`, marked *via
  samples* by the simulation rule);
- *untestable*: a proved `limit` card covers the primitive under that access model, directly or
  via `downward` propagation through proved implications (under `Samples`, this includes every
  primitive untestable from `queries`, marked *via queries*);
- *split*: both a tester/`local-to-global` card and a `limit` card apply under the same access
  model;
- *open*: neither applies under that access model.

*Split* replaces the earlier label "both", which sounded contradictory. Under one access model, a
positive tester and a no-go limit coexist only because their cards differ in hypotheses or in the
alternative `against`: under `samples`, `lipschitz` is testable on a finite space with uniform
population (`bridge-lipschitz`) yet untestable on `ℝ` under an atomless population
(`bridge-limit-ae-version`), while `iid` is testable against `shifted` (`bridge-two-sample`) yet
untestable against `mixture-of-iid` (`bridge-limit-mixture`). The cell lists all matching cards
and their `against` ids so the reader can compare them. Architecture, algorithm and objective
primitives are choices of the learner, known by construction, so they carry no bridge status.

The first four kinds compose into a chain, data → certified region → theorem → guarantee
(`Bridge.Demo`). `sparseParity_chain` and `modularAddition_chain` are proved end to end: over the
random queries and the IID sample, the event "the tester accepts, but the task is not within
`c(τ + t)` of the additive maps or ERM's risk exceeds `c(τ + t) + 2√((log|Θ| + log(2/δ))/(2n))`"
has probability at most `max(exp(−2mt²), δ)`. `sparseParity_chain_adaptive` lets the data choose
`τ` from a grid of `K` thresholds (cost `K·exp(−2mt²) + δ`), `locate_groupLaw` certifies the exact
modular-addition law with two sampled generator tests, and `heldout_certificate` is the
structure-free guarantee for a real dataset (the scikit-learn 8×8 digits, `examples/certified_accuracy` in open-theory-methods):
an upper confidence bound on the error, valid under the explicit assumption that the held-out set
is an IID sample from the deployment law (the split itself is drawn without replacement from a
fixed corpus). The
runnable demo is [examples/bridge_chain/](https://github.com/open-theory-org/open-theory-methods/tree/main/examples/bridge_chain) in open-theory-methods; the conformance harness
[tests/conformance/bridge/](../tests/conformance/bridge/) runs the testers on planted structure and
checks the local-to-global statements on small cases, exhaustively where feasible (e.g. BLR on
all 65,536 functions `F₂⁴ → F₂`) and on planted pools otherwise (`Z₅²` additivity, Lipschitz); the
generator votes are checked one at a time (`generator_accept_le`), not as the joint event of
`locate_groupLaw`.

**Limits of the legacy bridge today.** Legacy `Assumptions.taskDist` is formulated for noiseless tasks (pinned Mathlib `56a00585` now provides both `SignedMeasure.totalVariation` and `InformationTheory.klDiv` for stochastic/distributional extensions in the systematic Bridge layer). Legacy transfer covers the risk of fixed parameters, not of trained ones. Both legacy chains assume IID training samples (the grokking protocol draws without replacement). A local-to-global card with no proved constant, and every world primitive with status *open* under either access model, is a gap of the legacy bridge (map III.3). Card format: [atlas/bridge/README.md](../atlas/bridge/README.md).

**Specs and the atlas.** Verification claims ([docs/specs.md](specs.md)) connect to the atlas
through their statistical assumptions: a spec assumption of kind `region` names an atlas primitive,
and a claim card's `region` field is the atlas region formed by those primitives (`region_lean` is
`"statement"` when a `sound` Lean theorem is phrased through them, or when the region is empty, and
`"informal"` otherwise). `OpenTheory.heldOut_sound_setting` (`formal/core/Specs/Regions.lean`) is
the first claim guarantee stated directly on an `Assumptions.Setting`, under
`Assumptions.Sampling.IID` (`iid`). A claim card's `atlas` field links the atlas theorem cards that
state the same guarantee on a setting (such as `heldout-error` → `demo-heldout-certificate`).

## 5. The roadmap this gives

1. **Start at a point.** Pick an instance, for example modular addition or sparse parity, fix an
   architecture and an algorithm, and prove theorems across the relevant quantities (legacy labels T1–T4).
2. **Widen the region.** Drop or weaken one primitive at a time: from a fixed prime to all
   primes, from without replacement to exchangeable, from one MLP to a family. Each widening is
   a new theorem card with a larger region.
3. **Close gaps.** Gaps are tracked over the whole space, not only over existing cards: planned
   and informal primitives (I.4), empty `(quantity, modality)` cells, open primitive × quantity ×
   modality cells and informal-region theorems (II.4), and open world primitives per access model
   and unproved bridge constants (III.3).
4. **Lift lower bounds.** A `lower`-modality bound on an instance — for any quantity T1–T4 — holds
   for every family containing it.
5. **Bridge to real tasks.** Give a primitive a local check and a local-to-global constant; every
   theorem on its region then reaches the tasks that pass the check.

## 6. Contributing

Card formats are in [atlas/README.md](../atlas/README.md).

- **New primitive.** Define it in `formal/core/Assumptions/<Axis>.lean`, reusing Mathlib,
  StatLean or TorchLean, and add a card.
- **New instance.** Define its region in `Assumptions/Instances/`, prove the primitives it
  satisfies, and add a card.
- **New theorem.** Add a card with its `quantity` (`T1`–`T4`), `modality` (`upper`, `lower`,
  `universal`) and `region`. Mark `region_lean = "statement"` only when the Lean statement is
  phrased through the `Assumptions` primitives; the checker verifies that the statement mentions
  them. Otherwise it is `informal`.
- **New bridge card.** A distance, local-to-global, tester, transfer or limit result, in
  `formal/core/Bridge/`, with a card in `atlas/bridge/` (setting `access = "samples"` or
  `"queries"` on every `local-to-global`, `tester` and `limit` card with non-empty `primitives`).
- **A paper.** Extract its definitions into primitive cards and its results into theorem cards.
  A result that is published but not yet in Lean has status `published`.
- **An open problem.** File it in `atlas/literature/` (fits, misfit with its need, or outside). If
  it fits and is still open, add a theorem card with status `open`, the region it is posed on, and
  the source that poses it (`relation = "poses"`).
- **A reference set.** File every result of a book, notes or survey in `atlas/literature/` with a
  `scope` saying what was filed: its fit rate measures the frame.

Run `python3 tests/regression/check_atlas.py --write` to regenerate the views: `atlas/map.md`, `atlas/atlas.json`, and
the generated block of `blueprint/src/content.tex` with one blueprint node per axis, primitive,
relation, instance and quantity. `blueprint/export_blueprint.py` then gives each node its `atlas`
metadata (axis, family, status; `quantity`, `modality` and `regionDependencies` for theorems),
which the platform graph uses. CI fails when any view is stale.
