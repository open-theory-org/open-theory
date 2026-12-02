# Mac Mini Agent Swarm Handover (`MACMINI_HANDOVER.md`)

**Date:** 2026-12-02  
**Base commit on `origin/main`:** `bd30030411a0117330877a3a969c22c57395a845`  
**Active handover branch (pushed):** `feat/generative-handover` *(direct push to `origin/main` is blocked by `GH006` branch protection: PR + 3 required CI checks)*  
**Companion runbook:** [`MANAGEMENT.md`](../../MANAGEMENT.md)  
**Design archive:** [`AUDIT.md`](AUDIT.md), [`FOUNDATIONS.md`](FOUNDATIONS.md), [`SPEC.md`](SPEC.md), [`ROADMAP.md`](ROADMAP.md), [`RECONCILIATION.md`](RECONCILIATION.md)

---

## 1. Quick Pull & Bootstrap on Mac Mini

```bash
git fetch origin
git checkout feat/generative-handover
git pull origin feat/generative-handover

# 1. Verify Lean v4.35.0 toolchain, full build, axiom audit, and refresh M1 certified graph
elan toolchain list
lake build
lake env lean --run verifier/backends/formal/audit_axioms.lean
lake env lean --run tools/generative/CertifyGraph.lean atlas/graph.json
python3 tools/generative/views.py

# 2. Verify Python regression & unit suites
python3 tests/regression/check_layers.py
python3 tests/regression/check_lean_decls.py
python3 tests/regression/check_catalog.py
python3 tests/regression/check_atlas.py
python3 tests/regression/check_specs.py
python3 tests/regression/check_references.py
python3 tests/regression/check_statement_lock.py
python3 tests/regression/check_generative.py
python3 -m unittest discover -s tests/regression -p 'test_*.py'
python3 -m unittest discover -s tests/unit -p 'test_*.py'
```

> **Merging to `main`:** Once step 1 & 2 pass green on the Mac Mini (refreshing `atlas/graph.json` and `atlas/views/` on Lean `v4.35.0`), push the refreshed snapshot and open a PR from `feat/generative-handover` → `main` (`https://github.com/open-theory-org/open-theory/pull/new/feat/generative-handover`) so all 3 required CI checks + `CODEOWNERS` review pass cleanly.

---

## 2. Transcript of the Architectural Review & Pivot Decision (2026-12-02)

After completing Milestone 0 fixes and implementing the Milestone 1 deep-embedded generative prototype, we audited whether the deep-embedded mini-logic (`RawNode` + `enumFormExact` + `checkDeriv` + `InterpretedSig`) is the right level of abstraction for proving **all relevant deep learning claims**.

### Key Conclusions Agreed Across Sessions Before Handover

#### Verbatim Excerpt from Prior Session (2026-12-02 — "Native Lean + Systematic Templates")

> **User:** *"i mean by abstractions making it a bit simpler, via using predefined stuff ? But i'm not sure, not super knowledgeable if our approach is right or too complicated ?"*
>
> **Summary agreed:**
> - **Why M1 feels complicated:** Following the Codex handover PDF (Exchanges 41–48), we built a mini-logic inside Lean (`RawNode`, de Bruijn indices, custom typechecker, custom enumerator with 1,076 lines of completeness proofs, custom proof checker `checkDeriv`). What that buys is a proved completeness theorem ($G_{k,b} = \mathcal{P}_{k,b}$) saying no tiny logic formula of AST size $\le k$ was missed. The hidden tax: every time you add a real DL concept (Transformers, SGD, Rademacher complexity, KL/TV distance, covering-number testers), you have to encode it twice—once in real Lean/Mathlib, and again as integer-indexed AST codes in `RawNode`. Dependent types and real analysis (`Fin n → ℝ`, `∫⁻`, `Kernel`, RLCT) get painful fast inside a custom mini-AST.
> - **The Simpler, Better-Fit Alternative ("Native Lean + Systematic Templates"):** Instead of re-implementing logic inside Lean, let Lean + Mathlib **be** the language, and generate the systematic map directly at the Lean level (closer to what `tools/atlas/Enumerate.lean` started doing, just fixed & generalized):
>   - **Predefined formal building blocks (no double-encoding):**
>     - **Assumptions:** Real Lean predicates on each axis (`Task`, `Population`, `Sampling`, `Architecture`, `Algorithm`, `Objective`), directly reusing Mathlib, TorchLean, `StatLean`, `SLT`, `Hironaka`, and `Assumptions.Setting` + `WellPosedSetting`.
>     - **Claim space:** Systematic predefined Lean claim templates over core observables (`risk`, `approxError`, `optError`, `genGap`, `Identifiable`, `minimaxLower`, `Bridge.Testable`, `Bridge.Untestable`, `Bridge.NearTransfer`) crossed with assumption regions—not raw AST brute-forcing.
>   - **Keep ALL the rigor we just built:**
>     - **Zero-Python TCB:** Lean's `MetaM` + `CertifyGraph` inspects the real `.olean` theorem statements, checks axioms (`audit_axioms.lean`), checks non-vacuity (`∃ s, s ∈ R`), checks unconditional vs. conditional edges (no silent typeclass injection), and emits `atlas/graph.json`.
>     - **Exact same map & UI:** Moore-closure equivalence classes, Hasse lattice, linked Assumption + Theorem treemaps, Bridge Overlay, and `proved` / `disproved` / `open` / `bridge-open` statuses (`views.py`), with zero hard-coded `T1`–`T6` taxonomy limits.
> - **Binding Recommendation:**
>   1. **Don't delete M1** — keep the M1 `Generative/` core intact as the clean formal logic/isolation foundation (it is already built and passing).
>   2. **Do NOT translate all of Deep Learning into `RawNode` de Bruijn ASTs.** For the full Assumption + Theorem + Bridge landscape on the Mac Mini, switch to **Native Lean + Predefined Mathlib/TorchLean/StatLean blocks + Systematic Claim Templates + Lean `MetaM` graph extraction** into the exact same `atlas/graph.json` + linked treemaps.
>   3. **Payoff:** All 4,682 existing Lean theorems plug straight into the map immediately, parallel agents write normal Mathlib Lean proofs instead of fighting `RawNode` plumbing, and the full formal map (including open claims & Bridge slots) comes online rapidly so agents can fill in tight proofs at full speed.

1. **The previous spec bundled two very different layers together:**
   - **Layer A — Systematic Knowledge-Graph, Lattice, TCB & Bridge Architecture (ESSENTIAL — KEEP):**
     - Explicit ML contexts and structural/typeclass dependencies (fixing `B1`: never collapsing conditional or extra-typeclass implications into unconditional edges).
     - Unified assumption/conclusion registry and **Moore-closure lattice** $\mathcal{L}_{\mathcal{R}}$ (replacing rigid manual `T1`–`T4` boxes that failed 90% of COLT open problems).
     - **Junk-value fencing** (`WellPosedSetting` / `ennRisk`), **hereditary non-vacuity** (blocking `impIntro` vacuity laundering), and **drop-one countermodels** (`proved_subset_minimal`).
     - **Zero-Python TCB** (Lean kernel via `env.addDeclCore` is the sole verification authority for `atlas/graph.json`).
     - **Systematic Quantitative Bridge** classifying every assumption region as `white-box-checkable`, `black-box-testable`, `provably-untestable`, or `bridge-open`, with quantitative `NearTransfer` bounds.
   - **Layer B — Deep-Embedded Mini-FOL Inside Lean (`RawNode`, two-sided de Bruijn `Subst`, `enumFormExact`, `checkDeriv`, `InterpretedSig`) (KEEP FROZEN AS M1 FOUNDATION — DO NOT EXTEND TO DL):**
     - Already built and clean as a self-contained formal-logic & isolation foundation—**do not delete it**.
     - **Do not expand `RawNode` for M2–M5 deep learning:** every ML concept would suffer a triple-encoding tax across (1) real Lean/Mathlib, (2) monomorphic `Sig`/`RawNode`/`StructDecl`/`RuleSpec` wrappers, and (3) JSON AST mirrors in `deduce.py`, while dependent types and real analysis (`Fin n → ℝ`, `∫⁻`, `Kernel`, RLCT, `Equiv.Perm (ZMod p)`) belong directly in native Lean.

2. **Target Architecture for M2–M5: Native Lean + Systematic Templates**
   - **Logic, type system, & proof checker:** **Lean 4 itself** (zero new `RawNode` or `checkDeriv` wrappers for M2–M5).
   - **Mathematical vocabulary & library:** **Mathlib** (`InformationTheory.klDiv`, `SignedMeasure.totalVariation`, probability kernels, topology/analysis), **TorchLean**, **Hironaka**, **`StatLean`**, **`SLT`**, and OpenTheory's existing **4,682 proved theorems** used *directly* as native Lean `Prop`s and lemmas.
   - **Four thin, high-leverage OpenTheory layers on top:**
     1. **Predefined Lean Assumption Blocks & Clean ML Contexts:** Real Lean predicates on each axis (`Task`, `Population`, `Sampling`, `Architecture`, `Algorithm`, `Objective`) + `WellPosedSetting` / `ennRisk` + sibling L3 contexts (streaming, adversarial online, coupled stability, sequence/ICL, generative, multi-distribution, adaptation/LoRA, saddle, paired, and `Filter`-indexed scaling).
     2. **Systematic Predefined Claim Templates & Lean `MetaM` Extractor (`tools/generative/SpecializeSig.lean`):** Crosses assumption regions with predefined Lean claim templates over core observables (`risk`, `approxError`, `optError`, `genGap`, `Identifiable`, `minimaxLower`, `Bridge.Testable`, `Bridge.Untestable`, `Bridge.NearTransfer`), while `MetaM` inspects real Lean `Expr` directly (`forallMetaTelescope`, `isDefEq`, `synthInstance?`, `Meta.check`) to capture exact typeclass and hypothesis guards across all 4,682 existing theorems plus Mathlib/TorchLean/StatLean/SLT.
     3. **Untrusted Lattice/Composition Search + Direct Kernel Certification (`deduce.py` + `CertifyGraph.lean`):** Computes the Moore-closure lattice $\mathcal{L}_{\mathcal{R}}$, searches combinations ($|A| \le m$) and rule chains over canonical Lean proposition IDs, checks hereditary non-vacuity (`∃ s, s ∈ R`) & drop-one countermodels, and submits **real Lean proof terms** directly to `env.addDeclCore` (keeping **0% Python in the TCB**).
     4. **Systematic Bridge & Single-Source Views (`views.py` + `atlas/graph.json`):** Classifies every region's testability/untestability and renders deterministic linked treemaps, Hasse spanning trees, lattice DAGs, proof DAGs, and Bridge overlays with zero hard-coded `T1`–`T6` taxonomy limits.
   - **Domain-specific syntax exception:** Deep ASTs remain where syntax *is* the mathematical object itself (such as `Models.Grammar.Arch` for neural architectures and `ot_kernel` certificates).

### Reuse Matrix for Current Working Tree

| Category | Share | Files | Disposition |
| --- | --- | --- | --- |
| **Keep as-is (high-value)** | ~65–70% | All Milestone 0 fixes (18 modified files + `test_milestone0_fixes.py`), `Assumptions/Generative/WellPosed.lean`, `atlas/graph.json` schema concepts, `tools/generative/views.py`, `tests/regression/check_generative.py`, `docs/design/{AUDIT,FOUNDATIONS §2 & §5.4,ROADMAP M3–M5}.md` | **Keep & verify on `v4.35.0`** |
| **Keep frozen as M1 foundation (do NOT delete, do NOT extend into DL)** | ~20–25% | `formal/core/Foundations/Generative/{Signature,Context,Syntax,Typing,Size,Subst,Enumerate,Soundness,CheckDeriv}.lean`, `formal/core/Assumptions/Generative/{Semantics,Isolation,Tier1Sound,InitialSig}.lean`, `Theory/Generative/{Rules,Milestone1}.lean`, `tests/regression/test_generative_foundation.py` | **Keep intact as formal logic/isolation foundation; do NOT translate M2–M5 DL concepts into `RawNode`** |
| **Keep & extend for Native Lean + Templates** | ~10–15% | `tools/generative/CertifyGraph.lean` (keep `env.addDeclCore`, axiom audit, SHA-256, Moore closure, JSON export; add native Lean `Expr` / template certification alongside M1); `tools/generative/deduce.py` + `test_generative_deduce.py` (keep `sublists_len_le`, Horn closure, subset-minimality, budgeted chaining; target native Lean prop IDs + `MetaM`-extracted rules); `Bridge/Generative/Rules.lean` & `Specs/Generative/SeedTheory.lean` | **Extend in Track A & D** |

---

## 3. Complete Transcript / Inventory of All Changes in This Handover Snapshot

### 3.1 Modified Tracked Files (18 files, `+562 / -101` lines — Milestone 0 Fixes & Wiring)

| File | Exact Changes Implemented | Audit Ref |
| --- | --- | --- |
| `tests/regression/check_atlas.py` | Fixed unconditional `closure()` soundness bug: excluded BOTH the 229 conditional `PredEdges` (`condition != []`) AND unconditional `PredEdges` that secretly add stronger ambient typeclasses or transform argument terms (`1,724` sound unconditional inclusions retained out of `2,651`). | `B1`, `ML-6`, `MS-9` |
| `verifier/backends/formal/audit_axioms.lean` | Hardened axiom audit: Tarjan SCC-safe traversal (`getAxiomsTarjan`), audits every declaration whose defining module (`env.getModuleIdxFor?`) is a local project module (not merely `"OpenTheory"` prefix), fails fatally on user `unsafe` in local modules, fails on `partial` (`._unsafe_rec`), `@[implemented_by]`, and `@[extern]` in `formal/core/`, while allowing genuine safe Lean compiler aux symbols (`_cstage1`, `_boxed`, `_closed_`, etc.). | `B3`, `LT-12`, `LT-16` |
| `formal/OpenTheory.lean` | Added `import Checks.Budget` (closing the unaudited `Checks` hole) and `import Specs.Generative.SeedTheory` (ensuring transitive import of all new generative modules). | `B3` |
| `tests/regression/check_layers.py` | Masked Lean comments/strings via `lean_source.mask`; added mechanical transitive-import reachability check ensuring 100% of `.lean` files in `formal/core/` are reachable from `formal/OpenTheory.lean` (`307` files verified). | `B3` |
| `interfaces/mcp/opentheory_mcp/lean_source.py` | Extended `DECL` to recognize `scoped`/`local`; extended `SCOPE` to track `mutual`; tightened `INCOMPLETE` regex; fixed `top_level_assign` to track pending `let`/`letI`/`let_fun`/`have`/`haveI` bindings at depth 0 (closing the `catoni_pacBayes` lock bypass hole). | `B5`, `LT-12` |
| `interfaces/mcp/opentheory_mcp/tools.py` | Expanded MCP `audit_repository` to include `check_layers.py`, `check_specs.py`, `check_atlas.py`, `check_generative.py`, and `check_references.py`. | `B5` |
| `tests/regression/statement_gate.py` | Expanded directory CLI arguments (`rglob("*.lean")`), masked comments/strings via `lean_source.mask`, switched to `top_level_assign`, and fixed false positives on required `∃` witness theorems (`AssumptionsWitnessed`/`SequentDisproved`), `closure` theorem names, and `Bool`+`rfl` checker lemmas. | `B5`, `LT-10` |
| `tests/regression/check_catalog.py` | Enforced `open-theory-org/open-theory-research ⇒ level == "experimental"`, with explicit allowlist `LEGACY_RESEARCH_MIGRATION` for the two legacy methods pending migration (`packed-mlp-kernel-inference`, `plateau-stopping-rule`). | `B4` |
| `tests/regression/check_lean_decls.py` | Aligned scope/declaration parsing hygiene with `lean_source.py`. | `B5` |
| `specs/certificates/schema.json` | Added all 9 claim types from `specs/claims/` (`heldout-error`, `pool-rate`, `judged-rate`, `rate-gap`, `rate-ratio`, `mlp-exact`, `occam-code-error`, `pacbayes-error`, `robust-region`) with accurate status note. | `B6` |
| `AGENTS.md`, `README.md`, `atlas/bridge/README.md`, `docs/architecture/{dependency-status,repository}.md`, `docs/atlas.md`, `formal/README.md` | Reconciled Lean `v4.35.0`, 9-layer DAG (with `Bridge`), descriptive-tag rule, and generative workflow commands. *(Note: `AGENTS.md` still reflects the M1 deep-embedded spec and MUST be updated in Phase 0 below to Native-Lean-First!)* | `B6`, `DL-10` |
| `blueprint/blueprint.json` | Timestamp refresh from `export_blueprint.py` (`646` nodes unchanged). | Hygiene |

### 3.2 New / Untracked Files Included in This Snapshot

- **Design specs & adversarial reviews (`docs/design/`):**
  - `FOUNDATIONS.md`, `SPEC.md`, `AUDIT.md`, `ROADMAP.md`, `RECONCILIATION.md`, `AGENTS.reconciled.md`, `MACMINI_HANDOVER.md` (this file), plus `reviews/{review-dl-theory,review-lean-architecture,review-math-structures,review-mathematical-logic}.md`.
- **Root swarm runbook:** `MANAGEMENT.md`.
- **Milestone 1 Lean modules (`formal/core/*/Generative/` — KEEP FROZEN AS FORMAL LOGIC/ISOLATION FOUNDATION):**
  - `Foundations/Generative/{Signature,Context,Syntax,Typing,Size,Subst,Enumerate,Soundness,CheckDeriv}.lean` *(keep frozen — do NOT delete, do NOT extend for DL)*
  - `Assumptions/Generative/WellPosed.lean` *(KEEP & extend — `WellPosedSetting` / `ennRisk` junk-value fencing)*
  - `Assumptions/Generative/{Semantics,Isolation,Tier1Sound,InitialSig}.lean` *(keep frozen — do NOT delete, do NOT extend for DL)*
  - `Theory/Generative/{Rules,Milestone1}.lean` *(keep frozen as M1 certified demo; write M2–M5 ML theorems in native Lean)*
  - `Bridge/Generative/Rules.lean` & `Specs/Generative/SeedTheory.lean` *(extend to native Lean `SeedTheory` + Bridge registry)*
- **Generative tooling (`tools/generative/`):**
  - `CertifyGraph.lean` (1,258L — pure Lean SHA-256, axiom audit, `env.addDeclCore` verification, Moore closure, JSON emitter)
  - `deduce.py` (889L — untrusted bounded subset enumeration `sublists_len_le`, forward/backward chaining, Horn closure, subset-minimality)
  - `views.py` — deterministic single-source view projector (assumption/theorem treemaps with canonical Hasse spanning tree, lattice DAG, proof DAG, Bridge overlay, summary)
- **Snapshot artifacts (`atlas/`):**
  - `atlas/graph.json` and `atlas/views/{assumptions-treemap,theorems-treemap,bridge-overlay}.{json,md}`, `{assumption-lattice-dag,proof-dag}.json`, `summary.md`.
- **New regression & unit tests:**
  - `tests/regression/test_milestone0_fixes.py` (M0 regressions — **PASS**)
  - `tests/regression/check_generative.py` (graph integrity, consistency propagation, vacuity-minimality guard, Bridge coverage, view freshness, tag-invariance)
  - `tests/regression/test_generative_foundation.py` (M1 foundation tests — **PASS**)
  - `tests/unit/test_generative_deduce.py` (`deduce.py` unit tests — **PASS**)

### 3.3 Exact Live Verification State at Handover (2026-12-02 17:05 UTC)

| Check | Result on Source MacBook | Notes |
| --- | --- | --- |
| `check_layers.py` | **PASS** | `307` files, 100% reachable from `formal/OpenTheory.lean` |
| `check_lean_decls.py` | **PASS** | All `5,610` `\lean{}` names resolve |
| `check_catalog.py` | **PASS** | 11 methods, 5 guarantees |
| `check_atlas.py` | **PASS** | 199 hand + 1,454 generated primitives, `1,724` sound unconditional inclusions |
| `check_specs.py` | **PASS** | 3 models, 4 properties, 3 domains, 9 claims |
| `check_references.py` | **PASS** | 57 citations → 61 bib entries |
| `check_statement_lock.py` | **PASS** | Zero statement changes vs `origin/main` |
| `statement_gate.py formal/core/*/Generative` | **PASS** | `0/209` theorems flagged |
| `unittest tests/regression/test_*.py` | **PASS** | `91/91` tests OK |
| `unittest tests/unit/test_*.py` | **PASS** | `22/22` tests OK |
| `lake build` & `audit_axioms.lean` | **NOT RUN ON SOURCE MACBOOK** | Local MacBook `elan` lacks `v4.35.0` due to local SSL CA cert error (`AUDIT.md §1.2`). **First action on Mac Mini!** |
| `check_generative.py` | **EXPECTED FAIL (STALE ARTIFACT)** | `CertifyGraph.lean` (16:34), `check_generative.py` (16:24), and `views.py` (16:05) were hardened *after* `atlas/graph.json` (15:43) and `atlas/views/` (15:46) were generated. Re-running `CertifyGraph.lean` + `views.py` on Lean `v4.35.0` (or pivoting `atlas/graph.json` to Native-Lean-First) resolves every reported item: 4 witness-propagation checks on `cls:ctx_full:1444ea427bca42b3`, 2 vacuous-minimality flags, `inconsistent_lean_decl` on `seq_vacuous_bot`, systematic `bridge_regions` coverage for 15 classes, and stale view regeneration. |

---

## 4. Necessary Changes — Execution Playbook for the Mac Mini Agent Swarm

### Phase 0: Pre-Flight & Spec Pivot (Coordinator — Do BEFORE Spawning Parallel Workers)

Do **not** launch parallel workers until Phase 0 is green; otherwise agents will obey the old `AGENTS.md`/`SPEC.md` and keep building `RawNode` wrappers.

1. **Verify Lean `v4.35.0` Build & Regenerate M1 Snapshot on Mac Mini:**
   - Run `lake build` and `lake env lean --run verifier/backends/formal/audit_axioms.lean`.
   - Re-run `lake env lean --run tools/generative/CertifyGraph.lean atlas/graph.json && python3 tools/generative/views.py && python3 tests/regression/check_generative.py` so the frozen M1 baseline is 100% green on `v4.35.0`.
2. **Lock Down "Native Lean + Systematic Templates" in Docs & `AGENTS.md` (Keep M1 Frozen!):**
   - Update `AGENTS.md`, `docs/design/FOUNDATIONS.md` (§3–§4), `docs/design/SPEC.md` (§1–§4), and `docs/design/ROADMAP.md` (M2–M5) to specify **Native Lean + Systematic Templates**:
     - **Keep M1 `Generative/` intact and frozen** as the formal-logic/isolation foundation (do **not** delete it and do **not** translate M2–M5 deep learning into `RawNode` de Bruijn ASTs!).
     - M2–M5 assumptions are **real Lean predicates** on each axis (`Task`, `Population`, `Sampling`, `Architecture`, `Algorithm`, `Objective`) reusing Mathlib, TorchLean, `StatLean`, `SLT`, `Hironaka`, `Assumptions.Setting` + `WellPosedSetting`.
     - M2–M5 claims come from **systematic predefined Lean claim templates** over core observables (`risk`, `approxError`, `optError`, `genGap`, `Identifiable`, `minimaxLower`, `Bridge.Testable`, `Bridge.Untestable`, `Bridge.NearTransfer`) crossed with assumption regions.
     - Structural isolation & guarded edges come from **Lean `MetaM` inspecting real Lean `Expr` typeclasses and binders** (`SpecializeSig.lean`), and certification goes directly through Lean's kernel (`env.addDeclCore`) in `CertifyGraph.lean` into the exact same `atlas/graph.json` + linked treemaps (`views.py`).

---

### Phase 1: Parallel Swarm Tracks (Disjoint File Ownership)

Once Phase 0 passes `lake build` + `audit_axioms.lean`, dispatch up to **5 parallel worker tracks** with strictly disjoint write ownership:

#### Track A — `MetaM` Extractor & Native-Lean `CertifyGraph.lean`
- **Owns:** `tools/generative/SpecializeSig.lean` (new), `tools/generative/CertifyGraph.lean` (refactor), `formal/core/Specs/Generative/SeedTheory.lean`
- **Deliverables:**
  1. Implement `tools/generative/SpecializeSig.lean` operating directly on Lean `Expr` (`forallMetaTelescope`, `isDefEq`, `synthInstance?`, `Meta.check` — zero fragile delaborator string round-trips).
  2. Index native Lean propositions and multi-premise theorems from **Mathlib** (`InformationTheory.klDiv`, `SignedMeasure.totalVariation`, `LipschitzWith`, `MeasureTheory`), **TorchLean**, **`StatLean`**, **`SLT`**, and existing **`OpenTheory`** (`Theory/Regions/`, `Theory/Learning/`, `Theory/Training/{Dynamics,Singular}/`, `Bridge/`, `Specs/`), capturing exact Lean typeclass requirements (`req_typeclasses`) and side-condition hypotheses mechanically (fixing `B1` permanently and exposing restrictive hypotheses of `MuPScaling`, `FeatureLearningAdvantage`, `GradientFlow`, `InContextRetrieval`).
  3. Refactor `tools/generative/CertifyGraph.lean` so it certifies:
     - Direct native Lean declarations (checking exact `Expr` / typeclass alignment and collecting `axioms[]` + `used_library_decls[]`),
     - Composed derivations proposed by `deduce.py` by constructing real Lean proof terms in `MetaM` and submitting them directly to `env.addDeclCore` (zero `sorryAx`, zero `native_decide`, zero Python TCB),
     - Exact Moore-closure equivalence classes `Cl_R(A)`, upward/downward consistency propagation, vacuity checks (hereditary `unpack`), all 3 minimality flags, and systematic `bridge_regions[]` coverage for every closure class.
- **Done when:** `lake build`, `audit_axioms.lean`, `lake env lean --run tools/generative/CertifyGraph.lean atlas/graph.json`, and `check_generative.py` all exit 0.

#### Track B — Native L3 ML Contexts & Probability Foundations
- **Owns:** `formal/core/Foundations/Probability/` (new), `formal/core/Assumptions/Generative/{WellPosed,Contexts,Optimizers}.lean`
- **Deliverables:**
  1. `Foundations/Probability/{TotalVariation,Pinsker,Wasserstein}.lean`: reuse pinned Mathlib `InformationTheory.klDiv` (Gibbs, chain rule, DPI) and `SignedMeasure.totalVariation`; prove `tvDist` probability equivalences, **Pinsker's inequality** (`2 * tvDist^2 ≤ klDiv`), true **TV/KL Le Cam two-point minimax lower bound**, and Wasserstein $W_2$ on `[MetricSpace] [BorelSpace]`.
  2. Extend `Assumptions/Generative/WellPosed.lean` with guarded primitives (`WithoutReplacement` requiring `1 ≤ n ≤ Nat.card X` & `[MeasurableSingletonClass X]`, `Contaminated`/`SymmetricLabelNoise` requiring `ε, η ≤ 1`, `SelectionBiased` non-degenerate integral guard, `PMF`-based cross-entropy).
  3. Add additive sibling L3 context families in native Lean closing the 7 COLT misfits (`atlas/literature/needs.toml`): `Coupled` (algorithmic stability / DP), `Stream`, `AdvOnline`, `RandomSize` (`WithTop ℕ`), factored `Adaptive` (`(Mem, Action)`), `Seq` (+ `ICL`), split generative (`Meas`/`Metric`/`Diff`/`Latent`), `MultiDist`, `Adapt` (pretrain/LoRA), `Saddle`, `Paired` (distinct `(U₁, Θ₁)` vs `(U₂, Θ₂)`), and `Filter`-indexed `Scale` — plus structural mixins (`Param`, `Init`, `Eval`, `Flow`, `Singular`, `Rep`, `Cost`, `Oracle`).
  4. Wrap existing `Foundations/Optimization/Optimizers.lean` (TorchLean SGD, Momentum, Adam, AdamW) directly into `Assumptions/Generative/Optimizers.lean`.
- **Done when:** All new files are transitively imported by `formal/OpenTheory.lean`, pass `lake build`, `audit_axioms.lean` (0 `sorryAx`), `check_layers.py`, and `statement_gate.py --fail`.

#### Track C — Milestone 3 Deep-Learning Research Lab (Relabelled Modular Addition)
- **Owns:** `formal/core/Assumptions/Instances/RelabelledModularAddition.lean`, `formal/core/Theory/Generative/{FiniteWithoutReplacement,RelabelledModAdd,RelabelledModAddNeural}.lean`, `formal/core/Bridge/Generative/GroupLawTester.lean`
- **Deliverables (native Lean, zero `RawNode`!):**
  1. **M3-A1 (Orbit–Stabilizer & Identifiability):** Define $f^*_\pi(a, b) = \pi(\pi^{-1}(a) + \pi^{-1}(b) \bmod p)$ for $\pi \in \mathrm{Equiv.Perm}(\mathrm{ZMod}\ p)$. Prove stabilizer $= \mathrm{Aut}(\mathbb{Z}/p\mathbb{Z}) \cong (\mathbb{Z}/p\mathbb{Z})^\times$ of order $\varphi(p)$, exact $|\mathcal{H}_p| = p!/\varphi(p)$, formal non-identifiability of $\pi$ for all $p \ge 3$, relational `IdentifiableUpTo`, and fixed-design row identifiability ($p-1$ entries).
  2. **M3-A2 (Reusable Without-Replacement Rule):** Prove `IsProbabilityMeasure` for `WithoutReplacement` under `1 ≤ n ≤ Nat.card X` & `[MeasurableSingletonClass X]`; prove finite-class without-replacement uniform bound $\Pr[\exists h \in \mathcal{H} : \widehat{R}_S(h) = 0 \wedge R_P(h) > \varepsilon] \le |\mathcal{H}| e^{-n\varepsilon}$ via exact hypergeometric falling factorials (strictly tighter than IID).
  3. **M3-A3 (Sharp Distance-Stratified Recovery & Lower Bound):** Formalize both the naive vacuity failure against transpositions ($\pi = (1\;2)$) and the **distance-stratified without-replacement union bound** achieving exact recovery at $n = \Theta(p\log p)$, matched by an **$\Omega(p\log p)$ coupon-collector lower bound**.
  4. **M3-A4 ($\pi$-Invariant Group-Law Bridge Tester):** Implement & prove soundness/sample complexity of a $\pi$-invariant property tester for group axioms (associativity, commutativity, cancellativity) in `Bridge/Generative/GroupLawTester.lean`.
  5. **M3-B (Neural Expressivity & Gauge Equivariance):** Separate one-hot vs. binary/integer encoding; prove one-hot $\pi$-gauge equivariance of isotropic-init GD/AdamW; prove width-$O(p)$ Fourier MLP exact representation of $f^*_\pi$.
- **Done when:** Zero `sorry`s, passes `lake build`, `audit_axioms.lean`, `check_layers.py`, `statement_gate.py --fail`, and registered in `SeedTheory.lean` + `atlas/graph.json`.

#### Track D — Native-Lean Orchestration, Horn Lattice & Views
- **Owns:** `tools/generative/deduce.py`, `tools/generative/views.py`, `tests/regression/check_generative.py`, `tests/unit/test_generative_deduce.py`
- **Deliverables:**
  1. Refactor `deduce.py` to operate on **canonical native Lean proposition IDs** and `MetaM`-extracted guarded rules `(req_typeclasses, premises, conclusion, lean_rule_decl)` instead of hardcoded `sig₀` `RawNode` JSON ASTs.
  2. Preserve exact bounded premise subset enumeration (`sublists_len_le`), non-vacuous Horn closure, subset-minimality proposals, and honest `search_budget` accounting; emit **Lean composition plans** consumable by `CertifyGraph.lean` (still 0% Python TCB).
  3. Keep `views.py` + `check_generative.py` enforcing deterministic single-source treemaps, Hasse spanning tree, single-occurrence invariant, Bridge overlay, and **100% tag-invariance** (stripping all `T1`–`T6` / `T1`–`T4` tags changes zero counts).
- **Done when:** All unit tests, `check_generative.py`, and full view regeneration from Lean-certified `atlas/graph.json` pass cleanly.

#### Track E — Non-Vacuity Witnesses, Drop-One Countermodels & Bridge Registry
- **Owns:** `formal/core/Theory/Generative/Witnesses.lean` (new), `formal/core/Theory/Generative/Countermodels.lean` (new), `formal/core/Bridge/Generative/{Rules,Registry}.lean`
- **Deliverables:**
  1. Prove native Lean `AssumptionsWitnessed` (hereditary `unpack`) witnesses for every core assumption set in `SeedTheory` and `WellPosedSetting` contexts.
  2. Prove native Lean `SequentDisproved` countermodels for dropped premises of flagship theorems so `proved_subset_minimal = true` is kernel-certified.
  3. Populate `Bridge/Generative/Registry.lean` indexing all 17 existing `Bridge/` files, 16 bridge cards, testers, `Bridge/Limits` no-go boundaries, and quantitative `NearTransfer` theorems (fixed-parameter `Holds.near`, stability-trained in `Coupled`, dataset-level IPM/TV/$W_2$/`klDiv` + Pinsker, and post-training `heldOut_sound_setting` + `ot_kernel`).
- **Done when:** Every closure class in `atlas/graph.json` has a certified `bridge_regions[]` entry and zero propagation/vacuity violations in `check_generative.py`.

---

## 5. Non-Negotiable Invariants for Every Swarm Worker

1. **Zero-`sorry` & 3-Axiom Rule:** Only `propext`, `Classical.choice`, `Quot.sound`. Never add `sorry`, `native_decide`, `unsafe`, `partial`, `@[implemented_by]`, or `@[extern]` in `formal/core/`.
2. **Strict 9-Layer DAG & Reachability:** `Checks → Foundations → Models → Assumptions → Properties → Theory → Bridge → Scopes → Specs`. Every new `.lean` file in `formal/core/` MUST be transitively imported by `formal/OpenTheory.lean`.
3. **Statement Lock & Two-PR Comparator:** Never edit an existing Lean statement on `origin/main` (only proof bodies after `:=`). For credited blueprint theorems, follow the zero-`sorry` two-PR workflow (PR 1: proved Lean code + statement-only `\leanok`; PR 2: `\leanok` inside `\begin{proof}` + `% proved-by:` for `lake comparator`).
4. **Lean Parser Safety (`formal/core/`):** Avoid `Σ` as an identifier, `foo.{u}` (use file-level `universe u`), `mutual ... end`, `«…»`, unparenthesized `let`/`letI` inside theorem statements, equation-compiler style theorems, and `scoped`/`local` on locked declarations.
5. **Zero-Python TCB:** Python scripts (`deduce.py`, `views.py`) NEVER stamp `certified_by_lean = true` or `axioms[]`. Only `CertifyGraph.lean` running against compiled `.olean`s may certify `atlas/graph.json`.
6. **Bibliography & Gate Discipline:** Never write unresolved `[@key]` or `\cite{key}` outside backticks in `docs/`, `formal/`, `specs/`, `catalog/`, or `verifier/`. Before finishing any task, run:
   ```bash
   lake build
   lake env lean --run verifier/backends/formal/audit_axioms.lean
   python3 tests/regression/check_layers.py
   python3 tests/regression/check_lean_decls.py
   python3 tests/regression/check_catalog.py
   python3 tests/regression/check_atlas.py
   python3 tests/regression/check_specs.py
   python3 tests/regression/check_references.py
   python3 tests/regression/check_statement_lock.py
   python3 tests/regression/check_generative.py
   python3 tests/regression/statement_gate.py --fail formal/core/Assumptions/Generative formal/core/Theory/Generative formal/core/Bridge/Generative formal/core/Specs/Generative
   python3 -m unittest discover -s tests/regression -p 'test_*.py'
   python3 -m unittest discover -s tests/unit -p 'test_*.py'
   ```
