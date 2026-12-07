# Systematic Atlas of Open Claims, Theorems, and Specifications

**Status:** Proposal & Architectural Audit (2026-12-05)
**Scope:** Unifying `atlas/` (theorems, open claims, frontiers, brackets, programme) and upgrading `specs/` (verifiable certificate specifications).
**Related:** [docs/atlas.md](../atlas.md) · [docs/specs.md](../specs.md) · [specs/taxonomy.md](../../specs/taxonomy.md) · [specs/coverage.md](../../specs/coverage.md) · [atlas/README.md](../../atlas/README.md)

---

## 1. Executive Verdict

OpenTheory currently has **two contrasting subsystems** trying to be systematic:

1. **The theorem & open-claim atlas (`atlas/` + `tools/generative/`) is *not* systematic today.**
   Its *assumption space* (`Assumptions.Setting`, `Assumptions.Canonical`, `Models.Grammar`, and the `tools/atlas/` Mathlib/TorchLean enumerator) is genuinely systematic. Its *theorem and open-claim space* is not: open problems are split across **five disconnected registries**, nearly 70% of Lean helper lemmas are dumped into a catch-all `risk_upper` bucket that floods the frontier and bracket tables with algebraic plumbing (`Norm.norm`, `Measurable`, `Singleton.singleton`), and **open claims are only listed when someone hand-declares a stub** rather than generated *a priori* from a closed product space.
2. **The verification specification system (`specs/` + `formal/core/Specs/`) *is* systematically designed at its core, but is currently sparse, partially drifted, and under-connected to the atlas.**
   `Specs/Basic.lean` + `Specs/Cells.lean` + `Sound` + `specs/assumptions/README.md` is the cleanest systematic model in the repository: it defines a closed Lean algebraic grammar (`Observable × Domain × Aggregate`), proves all 46 impossible cells `False` in the kernel, and mechanically marks every unfilled cell `open` (`specs/coverage.md`). However, only **5 of 38** meaningful cells have any claim (**0 of 19** `quantity` cells), **3 of 9** claims still lack a `Sound` bridge theorem, **8 of 9** claims have `region_lean = "informal"`, `coverage.md` hides the `Model` and `Access/Impossibility` dimensions, and v0.1 cannot natively express distribution-shift or training-procedure claims.

The solution is **not** to invent yet another taxonomy or merge theory and certificates into one blob. It is to:
1. Keep **Theory Space (`atlas/`)** and **Certificate Space (`specs/`)** cleanly separated with a **single formal functor** connecting them;
2. Apply the exact lesson that makes `specs/coverage.md` systematic — a **closed, Lean-typed algebraic claim grammar with kernel-proved `n/a` exclusions and *a priori* open-cell enumeration** — to the **Theorem & Open-Claim Atlas**;
3. Separate **canonical claims** from **proof-engineering helper lemmas** so frontiers and `[L_R, U_R]` brackets measure real mathematical progress; and
4. Close the concrete v0.1 gaps in `specs/` and extend it cleanly to v0.2 (`quantity`, `Model`, `Access/Impossibility`, `UnderShift`, and `ProcedureSpec`).

---

## 2. Honest Audit: Why the Atlas of Theorems & Open Claims Is Not Systematic

### 2.1 Five disconnected registries of theorems and open claims

Asking *"What is proved and what is open in OpenTheory?"* currently yields five incompatible answers:

| Registry | Source of truth | Proved / Covered | Open items reported | Organizing grammar |
| --- | --- | --- | --- | --- |
| **Generative Graph** | [atlas/graph.json](../../atlas/graph.json) (`CertifyGraph.lean`) | `2,989` sequents across `1,421` closure classes (`27` contexts) | **`11` open sequents** (`2` M1 toy + `9` hand-written `OpenFrontier_*`); **`7 / 5,715`** (`0.12%`) `frontier_grid` cells; **`0 / 1,748`** open brackets | `12` substring-matched `claim_template` strings + `783` raw Lean head constants |
| **Legacy Atlas Cards** | [atlas/atlas.json](../../atlas/atlas.json) (`atlas/theorems/*.md`) | `37` proved + `3` published cards | **`4` open theorem cards** (`depth-separation-beyond-three`, `sgd-last-iterate-constant-dimension`, `sgd-leap-complexity`, `vc-piecewise-polynomial-depth`) | `4` quantities (`T1`–`T4`) × `4` modalities (`upper`, `lower`, `universal`, `exact`) |
| **Research Programme** | [atlas/programme/map.json](../../atlas/programme/map.json) (`claims.toml`, `scope.toml`) | `9` `lean-proved` + `5` `published` (`12` aliased to legacy cards) | **`60` prose `target` + `1` `conjecture` + `1` `sourced-open`** (`76` total) | `11` profiles (`10+1` custom facets) × `24` prose `[[form]]` IDs |
| **Unified 6+1 Export** | [atlas/unified-6axis.json](../../atlas/unified-6axis.json) (`project_6axis.py`) | **`144` / `2,989`** (`4.8%`) Lean sequents matched onto 6+1 primitives | **`8` open frontiers** (`4` legacy open cards + `4` of `9` Lean `OpenFrontier_*`, all Lean ones with `primitives: []`) | `7` remapped observables (`T1`–`T4`, `dynamics`, `stability`, `bridge`) |
| **Literature & Gaps** | [atlas/literature/needs.toml](../../atlas/literature/needs.toml), [atlas/gaps.toml](../../atlas/gaps.toml) | Fit/misfit audit over `telgarsky-dlt` & `colt-open-problems` | **`7` frame-level `needs`** (`adaptive-data`, `online-stream`, `minimax-objective`, `relative-claim`, `computation`, `learning-curve`, `multi-distribution`) + legacy gap dismissals | Legacy `T1`–`T4` misfits |

None of these registries reconciles with the others:
- The `60` prose open targets in `atlas/programme/claims.toml` do not appear in `atlas/graph.json`, `frontier_grid`, or `unified-6axis.json`.
- The `4` open cards in `atlas/theorems/` have no Lean `Prop` declarations (`lean_decl: null`) and do not appear in `graph.json`.
- `unified-6axis.json` drops `5` of the `9` Lean `OpenFrontier_*` constants (only `4` survive its `frontier_grid` scan) and leaves `primitives: []` on every surviving Lean open frontier, so you cannot even query *"what is open on region R?"* in the 6+1 assumption space.

### 2.2 Helper-lemma pollution masquerading as theorems and sharp brackets

In [tools/generative/Engine/Canonicalize.lean](../../tools/generative/Engine/Canonicalize.lean), `inferClaimTemplate` classifies every discovered declaration across `190` `formal/core/` files via substring patterns — and ends with a catch-all fallback:

```lean
return "risk_upper"
```

Because `classifyTheoremTier` only filters `54` trivial tautologies (`Holds.*`, reflexive `R x x`) as `tier1-logical`, **every unmatched supporting lemma in the repository lands in `risk_upper` as a `tier2-substantive` theorem**:
- **`2,071` of `2,989` sequents (`69.3%`)** are classified as `risk_upper`.
- [tools/generative/Engine/Frontier.lean](../../tools/generative/Engine/Frontier.lean) then groups every `risk_upper` / `gen_gap` / `minimax_lower` / `sample_complexity` sequent by its raw Lean conclusion head constant `observableHead` and turns each group into an entry in `sharp_brackets[]`.
- The result is **`1,748` "sharp brackets"** (`1,533` `upper-only`) spread across **`783` distinct head constants**, led by internal math/plumbing symbols:
  - `Norm.norm` (`74` brackets), `Measurable` (`14`), `Inner.inner` (`13`), `Singleton.singleton` (`12`), alongside `Finsupp.prod`, `HSMul.hSMul`, `Real.cos`, `bitToSign`, `prefixFinset`, `walshChar`, `bpBucket`, `mirror`, `Nat.decLe`, `Nat.fact_prime_two` (visible directly in [atlas/views/frontier-brackets.md](../../atlas/views/frontier-brackets.md)).

A sharp bracket `[L_R, U_R]` is supposed to compare a quantitative **upper bound** and a matching **minimax lower bound** on the *same* learning-theoretic observable over region `R`. Grouping arbitrary helper lemmas by their Lean head symbol destroys signal-to-noise.

### 2.3 Open frontiers are hand-picked stubs, not generated *a priori*

In [tools/generative/Engine/Frontier.lean](../../tools/generative/Engine/Frontier.lean), `buildFrontiers` populates `open_frontier` **only** from sequents that already exist in `allSeqs` with status `unresolved` or `uninvestigated`, and `buildFrontierGridJson` only emits `(context, region, template)` cells that already have a proved, disproved, or manually declared open sequent:
- Out of `5,715` `frontier_grid` cells, only **`7`** (`0.12%`) are `open-frontier`; out of `1,748` brackets, **`0`** have status `open`.
- If nobody hand-writes an `OpenFrontier_*` Lean constant for `(Region R, ClaimForm f)`, that cell simply **does not exist** in the frontier grid.
- This creates the exact opposite of a systematic atlas: **absence of work looks like absence of open problems.**

### 2.4 Premise fragmentation vs. the 6+1 Canonical Assumption Space

- In `atlas/graph.json`, regions are `1,421` `closure_class_id`s scattered across `27` separate `context_id`s, keyed by raw Lean premise formulas such as `0 < r ∧ 1 ≤ k`, `k_2 ≤ k`, `v_Finset.Nonempty`, or `r ∈ Set.Icc 0 1`. Minor arithmetic side conditions split logically identical settings into dozens of incomparable closure classes.
- Conversely, when [tools/generative/project_6axis.py](../../tools/generative/project_6axis.py) attempts to project `graph.json` back onto the canonical 6+1 `Assumptions.<Axis>` primitives using regexes over pretty-printed premise ASTs, **only `144` of `2,989` Lean sequents (`4.8%`) match even one 6+1 primitive** — because the majority of `Theory/Generative/` proofs are stated on bespoke module-local structs (`HierTreeSpec`, `TwoLayerNet`, `FeatureStep`, `ResidualBranch`, etc.) rather than `Assumptions.Setting` / `Assumptions.<Axis>`.
- Moreover, `project_6axis.py` hardcodes `build_grammar_catalog()` (`Models.Grammar` atoms and preservation laws) in Python instead of reading them from compiled Lean `.olean`s via `MetaM`.

### 2.5 Unprincipled claim-form vocabularies

Four incompatible claim taxonomies coexist in the repo:
1. Legacy `atlas/`: `4` quantities (`T1`–`T4`) × `4` modalities — already proven incomplete by [atlas/literature/needs.toml](../../atlas/literature/needs.toml) (7 documented misfits: online streams, adaptive protocols, minimax games, multi-distribution/DRO, compute/resource complexity, relative comparisons, learning curves).
2. `Canonicalize.lean`: `12` ad-hoc substring-matched `claim_template` strings with `risk_upper` fallback.
3. `atlas/programme/claims.toml`: `24` prose `[[form]]` types paired with `11` custom profiles using `10+1` facets instead of the 6+1 `Setting` axes.
4. `project_6axis.py`: `7` remapped observables (`T1`–`T4`, `dynamics`, `stability`, `bridge`).

---

## 3. Honest Audit: Is `specs/` Still Systematic and Good?

### 3.1 What is genuinely strong in `specs/` (and should be preserved)

Compared to the theorem atlas, **`specs/` has the right foundational architecture** for single-artifact verification claims:

1. **Closed, Lean-typed algebraic grammar ([formal/core/Specs/Basic.lean](../../formal/core/Specs/Basic.lean))**:
   Every specification is a triple
   $$\mathrm{Spec}\ M\ X \;=\; \mathrm{Observable}\ M\ X \;\times\; \mathrm{Domain}\ X \;\times\; \mathrm{Aggregate}$$
   (`property | quantity` × `region | pool | distribution | pair` × `all | meanLe | meanGe | quantileLe | gapLe | ratioGe`) with one formal semantics `Spec.Target : Spec M X → M → Prop`.
2. **Kernel-proved impossibility of all `n/a` cells ([formal/core/Specs/Cells.lean](../../formal/core/Specs/Cells.lean))**:
   The full product `2 × 7 × 6 = 84` cells is enumerated *a priori*. All `46` meaningless cells are proved `¬ Spec.Target σ m` in Lean, and [tests/regression/check_specs.py](../../tests/regression/check_specs.py) enforces that every `n/a` cell cites its Lean lemma, no claim sits in an `n/a` cell, and every remaining unfilled cell is rendered explicitly as `open` in [specs/coverage.md](../../specs/coverage.md).
3. **One uniform soundness contract (`Sound`)**:
   Every checkable certificate proves `Sound P accepts target δ` — uniformly over claim parameters chosen after seeing the evidence, with `δ = 0` for deterministic region checks.
4. **Honest 3-way assumption separation ([specs/assumptions/README.md](../../specs/assumptions/README.md))**:
   Every certificate assumption is typed and CI-checked as `region` (mathematical assumption linked to `atlas/assumptions/`), `protocol` (evidence ordering/independence/timestamps), or `binding` (semantic fidelity to the deployed artifact, labels, logs, or groups).

### 3.2 Concrete gaps and drift in `specs/` today

Despite that strong core, `specs/` is **not yet fully systematic or up to date**:

1. **Severe sparsity & missing `Sound` bridges**:
   - Only **5 of 38** meaningful cells have any claim (`33` open).
   - **0 of 19 `quantity` cells** have a claim (no calibration, Brier score, clipped log loss, or quantile/latency claims, and `specs/properties/` has `0` `quantity` cards — only `4` `property` cards: `event`, `exact-output`, `predicts`, `wrong`).
   - **3 of 9** existing claims (`mlp-exact`, `occam-code-error`, `pacbayes-error`) still have **no `Sound` bridge theorem** connecting their checker/bound to `Spec.Target`.
   - **Only 1 of 9 claims (`heldout-error`) has `region_lean = "statement"`** via `OpenTheory.heldOut_sound_setting` ([formal/core/Specs/Regions.lean](../../formal/core/Specs/Regions.lean)). The other 6 claims with non-empty regions (`pool-rate`, `judged-rate`, `rate-gap`, `rate-ratio`, `occam-code-error`, `pacbayes-error`) are all `region_lean = "informal"`.
   - `rate-gap` and `rate-ratio` have `atlas = []` (no linked atlas theorem cards).
   - [specs/taxonomy.md](../../specs/taxonomy.md) §3 had drifted behind Lean (`R2` was still marked drafted even though `RateGap.gap_sound` and `RateGap.ratio_sound` are proved and verified).

2. **Two hidden dimensions in `specs/coverage.md`**:
   - **Model-family blindness:** `coverage.md` collapses the `Model` axis (`any-system`, `quantized-mlp`, `relu-mlp` — only 3 model cards). Having one `relu-mlp` theorem in `(property, region, all)` marks the cell populated while hiding that tree ensembles (`R6`), transformers, SSMs, and agents are completely open.
   - **Impossibility conflated with `open`:** `(property, distribution, all)` and `(quantity, distribution, all)` are marked `open` identically to checkable cells like `(quantity, pool, meanLe)`. Yet [specs/taxonomy.md](../../specs/taxonomy.md) already notes that `∀` over a distribution is **statistically impossible from finite samples** (only reachable via white-box global proofs over `supp(D)`). `coverage.md` should distinguish `white-box-checkable`, `black-box-checkable`, and `statistically-impossible` (citing `Bridge.Limits`).

3. **Expressivity boundaries of `Spec M X` v0.1**:
   `Spec M X` evaluates one fixed model `m : M` on one fixed `Domain X`. Three major classes of real AI verification claims sit awkwardly outside v0.1:
   - **Distribution-shift certificates:** evidence is sampled from source law $P$, while the target guarantee is required on deployment law $Q$ with $d(P, Q) \le \varepsilon$ (already formalized on the theory side in `Bridge.Transfer`, `Bridge.Sampling`, and `Theory/Generative/MeasureStabilityTransfer.lean`, but not yet a first-class wrapper on `Spec`).
   - **Training-procedure / dynamic claims:** differential privacy (`PureDP`), algorithmic stability (`UniformLossStable`), unlearning, or guarantees about a coupled training run rather than a frozen artifact (explicitly postponed in `specs/taxonomy.md`, even though Lean proofs now exist in `CoupledStabilityAndRobustness.lean` and `TrainedTransferBridge.lean`).
   - **Compositional / relational / trace claims:** multi-model comparisons `(f, g)` (distillation, version regression, head-ablation edits) and multi-step agent traces currently rely on ad-hoc tuple packing inside `M` or `X` with no typed model/protocol combinators.

4. **Thin seam between `specs/` and `atlas/`**:
   Currently, `specs/` and `atlas/` meet in just one 37-line Lean file (`Specs/Regions.lean`: `heldOut_sound_setting`). In principle, *every* statistical `specs/` establishment rule is a Bridge-certified instantiation of an Atlas theorem onto `Spec.Target`.

---

## 4. Target Architecture: Three Clean Spaces, One Formal Seam

### 4.1 The 3-way division of labor: `atlas/` vs. `specs/` vs. `catalog/`

Much of the current friction comes from blurring **three distinct jobs**. Each top-level registry should own exactly one question:

| Folder | One-line job | What belongs inside | What does **not** belong inside |
| --- | --- | --- | --- |
| **`atlas/`** | **The science:** general theorems, 6+1 assumption lattice, Bridge testers/limits, and open mathematical problems | Canonical Lean theorems over `Assumptions.Setting` / `Extensions` / `Models.Grammar`, sharp `[L_R, U_R]` brackets, Bridge cards, and the *a priori* open-claim grid | Certificate JSON schemas, Python producer paths, `verified`/`experimental` code ratings |
| **`specs/`** | **The standard:** *what* a verifiable claim about one real system means, which assumptions are allowed, and the certificate wire format (`schema.json`, `ot verify` protocol) | Closed `Spec = Observable × Domain × Aggregate` + `Sound` semantics, canonical claim types, typed assumption IDs (`region` / `protocol` / `binding`), `schema.json`, verification protocols, and `coverage.md` | Pointers to individual Python scripts or duplicate specs that differ only by proof technique |
| **`catalog/`** | **The certified directory:** *which* real code/methods exist (in `open-theory-certifier` / `open-theory-research`) to establish a spec, and what assurance level each earns | `catalog/methods/*.toml` (certifier/checker paths, Lean correctness theorem, conformance test, assurance level `verified` / `specified` / `experimental`) and composite multi-method recipes in `catalog/guarantees/` | Re-defining claim semantics or 1-to-1 wrappers duplicating a single method and single spec card |

**Simplification principle for `specs/claims/` vs. `catalog/`:**
- Semantically, `heldout-error`, `occam-code-error`, and `pacbayes-error` all establish the **same** specification cell `(wrong, distribution, meanLe)` using three different statistical **methods** (held-out split vs. Occam code bound vs. Catoni PAC-Bayes). Existing claim IDs stay backward-compatible in `v0.1` for `open-theory-verifier`, while v0.2 treats proof-technique variants as **methods in `catalog/`** sharing one canonical semantic claim spec.
- `catalog/guarantees/` should only exist when genuinely **composing multiple independent methods** (e.g., `quantized-mlp-kernel-inference` + `heldout-binomial-bound`); new single-method claims should not duplicate a 1-to-1 guarantee wrapper, and the unused `catalog/contracts/` placeholder should stay removed from active requirements until multi-party contracts exist.

### 4.2 How Theory Space (`atlas/`) and Certificate Space (`specs/`) formally connect

| Dimension | **Space I: Theory & Open-Claim Atlas (`atlas/`)** | **Space II: Verification Specifications (`specs/`)** |
| --- | --- | --- |
| **Subject** | Regions $R \subseteq \mathrm{Setting}_{\mathrm{ext}}$ of learning problems (universal / existential / minimax statements) | One concrete deployed artifact $m : M$ (or concrete training run) + evidence bundle $\omega$ |
| **Truth semantics** | Kernel-checked Lean theorem / countermodel over $R$ (with Tier-A non-vacuity & drop-one minimality) | `Sound P accepts (Spec.Target σ m) δ` under explicit `(region, protocol, binding)` assumptions |
| **Open unit** | Unfilled `(Canonical Region R, ClaimForm f)` cell in the *a priori* grid (plus `[L_R, U_R]` bracket gaps) | Unfilled `(ObservableKind, DomainKind, Aggregate, ModelFamily, Access)` cell lacking a `Sound` rule |
| **Formal seam** | **Atlas → Specs functor:** an Atlas region theorem on $R$ + a Bridge/Protocol soundness theorem yields a `Sound` establishment rule for a `Spec` cell (`formal/core/Specs/Regions.lean`). | **Specs → Atlas feedback:** every real verification need (`specs/coverage.md`) induces concrete open targets in the Atlas (tighter transfer constants, local-to-global testers, bounded-mean concentration). |

---

### 4.2 Making the Theorem & Open-Claim Atlas Systematic (Atlas v2)

#### Principle 1: Separate *Canonical Claims* from *Supporting Lemmas*

Do **not** dump all `2,989` declarations of `formal/core/` into the same theorem/bracket grid. Introduce an explicit two-tier boundary inside the pure-Lean manifest schema ([formal/core/Foundations/Generative/AtlasMeta.lean](../../formal/core/Foundations/Generative/AtlasMeta.lean)) and Layer 2 classifier ([tools/generative/Engine/Canonicalize.lean](../../tools/generative/Engine/Canonicalize.lean)):

- **`canonical-claim`**: a theorem whose conclusion matches a registered **typed `ClaimForm`** over canonical vocabulary (`Assumptions.Setting`, `Assumptions.Extensions`, `Models.Grammar`, `Theory.Pillars`, `Bridge`, `Specs`, or a manifest-registered canonical observable) — **never** assigned by a catch-all fallback.
- **`supporting-lemma`**: every other proved declaration in `formal/core/` (algebraic identities, measurability helpers, `Norm.norm` / `Inner.inner` / `Singleton.singleton` plumbing, module-local auxiliary lemmas).

Supporting lemmas remain **100% compiled, axiom-audited, and tracked by `coverage_gate.py`** (and visible when the Audit Toggle is ON), while **only `canonical-claim` theorems, `formal-open` targets, and `disproved` countermodels enter the Theorem Grid, Open-Claim Grid, and `[L_R, U_R]` Sharp Brackets**.

This single change immediately removes the catch-all `risk_upper` bug (`Canonicalize.lean:1042`) and eliminates the ~1,500 bogus helper-lemma "brackets".

#### Principle 2: A Closed, Versioned, Lean-Typed Claim Grammar (`ClaimGrammar.lean`)

Replace the four incompatible claim vocabularies (`T1–T4`, `12` substring templates, `24` prose programme forms, `7` `project_6axis` observables) with one **factorized algebraic grammar** in `formal/core/Foundations/Generative/ClaimGrammar.lean` (pure `Init`-only data, zero `MetaM`/`unsafe`/`partial`), mirroring `formal/core/Specs/Basic.lean`:

$$\mathrm{ClaimForm} \;=\; \mathrm{SettingKind} \;\times\; \mathrm{ObservableKind} \;\times\; \mathrm{Modality}$$

1. **`SettingKind`** (directly reflecting `Assumptions/Setting.lean`, `Assumptions/Extensions.lean`, and all `7` documented `atlas/literature/needs.toml` gaps):
   - `fixedSample` (`Assumptions.Setting` — supervised, regression, unconditional/conditional generative at fixed $n$)
   - `twoLawShift` (paired source/deployment laws $(P, Q)$ — covariate shift, label shift, `Bridge.Transfer`)
   - `multiDistribution` (finite family of populations — group-robust / DRO / collaborative learning)
   - `stream` (`Assumptions.Extensions.StreamSampling` — online learning, sequential testing)
   - `adaptive` (`Assumptions.Extensions.AdaptiveProtocol` — bandits, active learning, RL, adaptive holdout reuse)
   - `minimaxGame` (two-player / saddle / adversarial training objectives)

2. **`ObservableKind`** (each tied to an explicit canonical Lean predicate/quantity family — never arbitrary head constants):
   - `identifiability` (`Identifiable`, disintegration, recovery up to symmetry)
   - `approximation` (`approxError`, best-in-class error, realizability)
   - `optimization` (`optError`, stationarity residual, trajectory descent / `TrainsTo` / plateau endpoint)
   - `representation` (feature displacement, NTK/Gram motion, initialization signal scale, internal intervention)
   - `generalization` (`uniformDeviation`, `genGap`, Rademacher / Dudley / PAC-Bayes / Occam / calibration gap)
   - `populationRisk` (`risk`, `excessRisk`, `minimaxExcess`, limiting normalized risk)
   - `sampleOrQueryComplexity` (explicit finite $n(\varepsilon, \delta)$ or query budget)
   - `stabilityOrPrivacy` (`UniformLossStable`, `PureDP`, dataset-replacement sensitivity)
   - `perturbationRobustness` (input/parameter/state Lipschitz & region robustness)
   - `distributionDiscrepancy` (TV, $W_1$, KL, ELBO / score-error generation discrepancy)
   - `regret` (cumulative pseudo-regret / mistake bound)
   - `resourceTradeoff` (compute / memory / depth-width / horizon frontier)
   - `bridgeTestability` (`Bridge.LocalToGlobal`, `Bridge.Accepts`, `Bridge.Limits` under `samples` or `queries` or `whitebox`)

3. **`Modality`** (with kernel-verified monotone region transfer):
   - `upper` (↓ transfers downward to subregions via `Holds.mono`)
   - `lower` (↑ transfers upward to superregions via `minimaxExcess_mono`)
   - `exact` (↓ two-sided limit or exact characterization for a fixed procedure)
   - `universal` (↓ law-free / setting-independent invariant)
   - `separation` (ordered pair of classes/procedures under a shared budget)
   - `nogo` (impossibility / untestability, propagating according to access model)

Just as `Specs/Cells.lean` proves `46` impossible cells `n/a`, `ClaimGrammar.lean` declares an explicit **applicability relation** `ClaimForm.admissible : SettingKind → ObservableKind → Modality → Bool` (with documented mathematical reasons, e.g., `regret` is `n/a` on `fixedSample`; `distributionDiscrepancy` requires a generative or two-law setting; `bridgeTestability` applies only to world-axis assumptions).

#### Principle 3: *A Priori* Open-Claim Grid Generation over Canonical Regions

Instead of computing `frontier_grid` only over cells where a theorem or hand-written `OpenFrontier_*` stub already exists, generate the **Canonical Open-Claim Grid** *a priori*:

1. **Canonical Region Lattice $\mathcal{R}$** (eliminating `1,421`-class premise spaghetti):
   - Every region $R \in \mathcal{R}$ is an explicit conjunction of **6+1 `Assumptions.<Axis>` + `Models.Grammar` + `Extensions` primitives** (closed under the Lean-proved implication DAG from `Assumptions/*` and `Assumptions/Generated/*`).
   - Numeric side conditions (`0 < r`, `1 ≤ k`, `NeZero p`) stay attached to individual sequents as *side conditions* — they never spawn distinct regions in $\mathcal{R}$.
   - A finite, versioned **Canonical Region Spine** $\mathcal{R}_{\mathrm{core}}$ (covering key axis slices, architecture families from `Models.Grammar`, canonical task/sampling/algorithm combinations, and registered `Instances/<Task>/` points) defines the rows of the grid.

2. **Exact 7-way cell status for every $(R, f) \in \mathcal{R}_{\mathrm{core}} \times \mathcal{F}_{\mathrm{admissible}}$**:
   - `n/a`: inadmissible for $R$'s `SettingKind` or axes (with explicit reason / Lean lemma).
   - `proved-direct`: ≥1 Lean-certified `canonical-claim` theorem holds directly on $R$ (`region_lean = "statement"`, standard axioms only; displays whether Tier-A `proved-nonvacuous` and `proved_subset_minimal`).
   - `inherited-proved`: strictly implied by a weaker region (`upper`/`exact`/`universal`) or stronger region (`lower`) via proved implication edges in the 6+1 lattice.
   - `disproved` / `inherited-disproved`: refuted by a kernel-checked countermodel or no-go theorem on $R$ (or inherited monotonically).
   - `formal-open`: no proof or disproof yet, and a typed Lean `Prop` (`OpenFrontier_*`, zero `sorry`) is registered for $(R, f)$.
   - `prose-open`: no Lean `Prop` yet, and an audited prose target from `atlas/programme/` or `atlas/theorems/` (`status = "open"`) is mapped to $(R, f)$.
   - `unexplored-open`: **mechanically generated open cell** — admissible, not inherited, not disproved, and no formal or prose target exists yet.

Now *"What is open in OpenTheory?"* has **one complete, honest, mechanically maintained answer**: every cell in `{formal-open, prose-open, unexplored-open}`, ranked cleanly by whether it sits directly on the frontier between a proved ceiling and a disproved floor, or would seal an open `[L_R, U_R]` bracket!

#### Principle 4: Honest `[L_R, U_R]` Sharp Brackets

Restrict `buildSharpBracketsJson` in `Engine/Frontier.lean` strictly to pairs `(Canonical Region R, Quantitative Observable Q)` where:
- $Q$ is a registered quantitative `ObservableKind` (`approximation`, `optimization`, `generalization`, `populationRisk`, `sampleOrQueryComplexity`, `distributionDiscrepancy`, `regret`, `resourceTradeoff`, `bridgeTestability`),
- `upper_bounds` come strictly from `Modality.upper` / `Modality.exact` canonical claims measuring $Q$, and
- `lower_bounds` come strictly from `Modality.lower` canonical claims measuring the **same** $Q$ on a compatible subregion/superregion.

Every quantitative cell in the *a priori* grid gets an honest bracket status: `sealed`, `open-gap` (both $L$ and $U$ proved, rates not yet proved matching), `upper-only`, `lower-only`, or **`open`** (neither bound proved yet — which is currently artificially `0`!).

#### Principle 5: Consolidate the 5 Registries into One Pipeline

| Current artifact | Role in Atlas v2 |
| --- | --- |
| `formal/core/` + `AtlasModuleManifest` | **Sole mathematical source of truth** (all canonical claims, `ClaimGrammar`, `OpenFrontier_*`, Tier-A witnesses, drop-one countermodels, Bridge rules, `Models.Grammar` laws extracted via `MetaM`). |
| `atlas/graph.json` (`CertifyGraph.lean`) | **Sole kernel-certified graph**: splits `canonical_claims[]` from `supporting_lemmas[]`, computes the *a priori* `open_claim_grid[]` over $\mathcal{R}_{\mathrm{core}} \times \mathcal{F}_{\mathrm{admissible}}$, and computes honest `sharp_brackets[]`. |
| `atlas/programme/claims.toml` & `atlas/theorems/*.md` (`open` cards) | **Audited `prose-open` / `sourced-open` intake queue** mapped explicitly onto `(R, f)` cells in the *a priori* grid. As each target is formalized as a typed Lean `OpenFrontier_*` `Prop`, its cell graduates automatically from `prose-open` → `formal-open` → `proved-direct`. |
| `atlas/unified-6axis.json` (`project_6axis.py`) | **Pure deterministic view of `graph.json`** (zero regex guessing over pretty-printed ASTs; zero hardcoded Python `Models.Grammar` tables; 100% of `canonical_claims` and `formal-open` targets mapped to explicit 6+1 primitive sets via Lean `MetaM`). |
| `atlas/literature/needs.toml` | **Grammar-completeness monitor**: if a paper's result cannot be expressed in `ClaimForm` or `Assumptions`, it opens a `need` triggering a versioned extension of `ClaimGrammar.lean` or `Assumptions/Extensions.lean`. |

---

### 4.3 Upgrading `specs/` from v0.1 to Systematic v0.2

#### Step 1: Close immediate v0.1 debt (zero schema breaking changes)
1. **Prove the 3 missing `Sound` bridges** in [formal/core/Specs/Instances.lean](../../formal/core/Specs/Instances.lean):
   - `mlpExact_sound` (`mlp-exact`, deterministic `δ = 0` over singleton/finite region),
   - `occamCode_sound` (`occam-code-error`, connecting `Occam` bound to `Spec.Target`),
   - `pacBayes_sound` (`pacbayes-error`, connecting `Catoni` bound to `Spec.Target`).
2. **Lift `region_lean` from `"informal"` to `"statement"`** in [formal/core/Specs/Regions.lean](../../formal/core/Specs/Regions.lean):
   - Add setting-level wrappers alongside `heldOut_sound_setting` for `pool-rate`, `judged-rate`, `rate-gap`, `rate-ratio` (phrased through `Assumptions.Sampling.DesignBased`), plus `occam-code-error` and `pacbayes-error` (through `Assumptions.Sampling.IID`).
   - Add atlas theorem cards for `rate-gap` and `rate-ratio` so all statistical spec claims link cleanly into `atlas/`.
3. **Keep `specs/taxonomy.md` synchronized with `specs/coverage.md`** (already updated `R2` to proved in this proposal cycle; `check_specs.py` should eventually verify rule-table status or generate it directly).

#### Step 2: Add the 2 missing axes to `specs/coverage.md`
Extend [tests/regression/check_specs.py](../../tests/regression/check_specs.py) so `specs/coverage.md` surfaces:
1. **Checkability / Access status on every meaningful cell** (not just `open`):
   - `black-box-checkable` (sample/beacon checkable for `any-system`, e.g. `pool`/`distribution` means, gaps, ratios, quantiles),
   - `white-box-checkable` (requires structural access to the model weights/graph, e.g. `(property, region, all)` via interval propagation or exact tree enumeration),
   - `statistically-impossible` (provably uncheckable from finite samples alone — e.g. `(property, distribution, all)` and `(quantity, distribution, all)` — backed by a Lean impossibility lemma in `Bridge.Limits` or `Specs/Cells.lean`, separating genuine impossibility from open engineering work).
2. **A `ModelFamily × Cell` coverage table** across the canonical model families (`any-system`, `quantized-mlp`, `relu-mlp`, `tree-ensemble` [R6], `sequence-model`, `agent`) so white-box cells explicitly show which families have proved rules and which are open.

#### Step 3: Populate `quantity` and extend `Specs/Basic.lean` cleanly for v0.2
1. **Populate the `0 / 19` `quantity` half** of `specs/coverage.md` in priority order from `specs/taxonomy.md`:
   - `R9` (`(quantity, pool, meanLe)` / `meanGe`): Hoeffding / Empirical-Bernstein tail for `[0, 1]`-bounded quantities (Brier score, clipped log loss, per-bin calibration error);
   - `R10` (`(quantity, pool, quantileLe)`): exact order-statistic / binomial tail on `Observable.excess` (p99 latency, tail error);
   - `R8` (`(property, pool × pool, meanGe)` on ordered pairs): U-statistic / Hoeffding bound for AUC;
   - `R6` (`(property, region, all)` for `tree-ensemble`): exact per-tree region check (robustness, monotonicity).
2. **Backward-compatible v0.2 wrappers on `Spec M X`**:
   - **Distribution shift (`Spec.UnderShift`)**: wraps a target `Spec M X` on deployment law $Q$ with a source law $P$ and divergence bound $d(P, Q) \le \varepsilon$ (`TV`, `W₁`, or bounded density ratio), proved sound by composing `Specs/Instances.lean` with `Bridge.Transfer` / `MeasureStabilityTransfer.lean`.
   - **Training-procedure claims (`ProcedureSpec`)**: a sibling structure for guarantees about a randomized training algorithm $\mathcal{A}$ (differential privacy `PureDP`, algorithmic stability `UniformLossStable`, unlearning), directly reusing `Theory/Generative/CoupledStabilityAndRobustness.lean` and `Bridge/Generative/TrainedTransferBridge.lean`.

---

## 5. Phased Implementation Roadmap (Small, Comparator-Safe PRs)

Each phase is a single-concern PR obeying `AGENTS.md` #16 (no dependency diffs bundled, zero statement-lock violations, zero Python TCB):

| Phase | Status | PR scope | Concrete deliverable | Gate / Verification |
| --- | --- | --- | --- | --- |
| **P1** | **Implemented** | **Specs v0.1 Debt Closure** | Proved `occamCode_sound` / `occamCode_sound_setting`, `pacBayes_sound` / `pacBayes_sound_setting`, and design-based `*_sound_design` wrappers in `Specs/Regions.lean` (plus `Spec.distribution_all_sample_untestable_*` in `Specs/Cells.lean`); lifted all **9/9** `specs/claims/` to `region_lean = "statement"` (`8/9` proved `Sound`, only experimental `mlp-exact` open); added `design-rate-gap` / `design-rate-ratio` atlas cards and additive `specClaimsRegionsManifest`. | `lake build`, `audit_axioms.lean`, `check_specs.py`, `check_statement_lock.py` |
| **P2** | **Implemented** | **Claim Grammar & Plumbing Split (Layer 1 + Layer 2)** | Added pure-Lean `Init`-only `Foundations/Generative/ClaimGrammar.lean` (`6 × 13 × 6 = 468` forms, kernel-proved `315` admissible + `153` `n/a`, `13` task-agnostic canonical regions with pairwise-disjoint fallback contexts and structural Lean premise/declaration tokens); separated `canonical-claim` (`693`) vs `supporting-lemma` (`2,236`) vs `logical-helper` (`52`) across 16 `ClaimGrammar`-aligned templates (removing catch-all `risk_upper` and tightening `identifiable`/`bridge_whitebox`/`opt_error`/`minimax_lower`); slashed `sharp_brackets[]` from `1,748` to `265` with **0** plumbing heads; merged additive `specClaims` manifests in `Engine/BridgeClassify.lean`. | `run_engine.py build`, `run_engine.py pipeline`, `coverage_gate.py`, `check_generative.py` |
| **P3** | **Implemented** | **A Priori Open-Claim Grid & Registry Consolidation** | Certified the *a priori* `13 × 78 = 1,014`-cell `systematic_open_grid` in `Engine/Frontier.lean` (`686` admissible, `328` `n/a`, structural zero-leakage region matching); projected `atlas/views/open-claims.{json,md}` reconciling all **9/9** Lean `OpenFrontier_*`, **4/4** open `atlas/theorems/` cards, and **74/74** open `atlas/programme/claims.toml` targets while surfacing the explicit 6+1 assumption-grounding metric (`58/562` = `10.3%`); updated `project_6axis.py` so all `13` open frontiers carry non-empty 6+1 primitives; added permanent regression gates in `check_generative.py` and unit suites. | `check_generative.py` (19 tag-invariant views), `test_project_6axis.py`, `test_generative_foundation.py` |
| **P4** | **Implemented** | **Specs Coverage Matrix v0.2** | Added Lean-backed finite-sample impossibility lemmas (`Spec.distribution_all_sample_untestable_*`), `Access/Checkability` status per cell, planned model cards (`tree-ensemble`, `sequence-model`), and a `ModelFamily × Key Spec Cells` matrix in `tests/regression/check_specs.py` + `specs/coverage.md`. | `check_specs.py`, `lake build`, `audit_axioms.lean` |
| **P5** | **Next (future PRs)** | **Specs v0.2 New Establishment Rules** | Land `quantity` rules (`R9` bounded mean / calibration, `R10` quantile, `R8` AUC), `R6` tree ensembles, `Spec.UnderShift`, and `ProcedureSpec` as separate, Comparator-checked PRs. | Two-PR zero-`sorry` Comparator workflow per rule + `open-theory-verifier` conformance tests |

---

## 6. Success Criteria ("How We Know It Is Systematic")

Both subsystems are genuinely systematic once every one of the following holds and is CI-enforced:

1. **One canonical open-claim inventory:** asking *"what is open on region $R$?"* returns the exact same set across `atlas/graph.json`, `atlas/views/`, and `atlas/unified-6axis.json`, partitioned cleanly into `formal-open`, `prose-open`, and `unexplored-open`.
2. **Zero helper-lemma pollution:** `0` supporting algebra/measure lemmas appear as `risk_upper` claims or `[L_R, U_R]` sharp brackets.
3. **Closed grammar with proved/declared exclusions:** both `specs/coverage.md` and `atlas/` enumerate a closed, versioned algebraic product space *a priori* where every `n/a` or statistically impossible cell cites its formal justification.
4. **Canonical-vocabulary grounding:** `100%` of `canonical-claim` theorems and `formal-open` targets carry explicit 6+1 `Assumptions` / `Models.Grammar` / `Extensions` regions extracted by Lean `MetaM` (not Python regexes), and `100%` of `specs/claims/` cards have proved `Sound` bridges and `region_lean = "statement"`.
5. **Non-empty `quantity` and multi-model coverage in `specs/`:** the `quantity` half of `specs/coverage.md` is populated with verified rules, and `ModelFamily` + `Access` gaps are visible at a glance.
