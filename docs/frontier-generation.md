# Two-Lens Systematic Open-Theorem Generation

OpenTheory separates **certifying what is proved** (Lean kernel, `tools/atlas_engine/CertifyAtlas.lean`) from **proposing what to prove next** (untrusted read-only CLI, `tools/frontier_queue.py`).

This document explains the **Two-Lens Frontier Method** used to generate relevant, non-vacuous open theorems systematically across the entire theory — with **100% kernel-derived inputs**, zero duplicated Python taxonomy rules, zero free-string matching heuristics, and zero Python-TCB pollution.

---

## 1. Core Mathematical Principle: Questions Are Closed, Assumptions Are Open-Ended

A learning-theory theorem is a pair $(R, G)$ where:

- $R \subseteq \mathcal{S}$ is an **assumption region** (`Assumptions.Lattice.Region`) on a learning setup `s : Objects.Setup`, and
- $G : \mathcal{S} \to \mathrm{Prop}$ is a **guarantee** typed by `GuaranteeSignature = Observable × ClaimOperator × Quantifier × Modality` in a `SettingKind`.

Two fundamental asymmetries govern systematic discovery:

1. **The space of *question types* is finite and complete.**
   `formal/core/Problems/Taxonomy.lean` kernel-proves an exhaustive partition (`claimForms_partition`) of all $7 \times 21 \times 6 = 882$ `ClaimForm = SettingKind × Observable × Modality` cells into **admissible** cells (`615`) and explicitly justified **`n/a`** cells (`267`). This grid does **not** depend on what assumptions exist.
2. **The space of *assumption regions* $\mathcal{P}(\mathcal{S})$ is infinite and open-ended.**
   No finite script can enumerate every future mathematical assumption (for example, a new spectral-decay law, curvature invariant, or architectural symmetry) in advance. Naively taking $2^{|A|}$ subsets of existing primitives produces contradictory, vacuous, or trivial claims rather than real mathematics.

The Two-Lens method respects both facts simultaneously:

- **Lens 1 (Inside-Out — Kernel-Extracted, Assumption-Agnostic Boundary Expansion):** takes *whatever* assumption conjuncts Lean's compiled `Expr` actually proves for each Pareto-maximal `TheoremFamily` (across **100%** of auto-discovered `.olean` declarations, not just manually curated manifests), and systematically probes its immediate boundary via four canonical operators.
- **Lens 2 (Outside-In — Kernel-Exported, Assumption-Free Question Map):** projects all certified Pareto frontiers and `OpenClaim`s onto the exact 882-cell `ClaimForm` partition exported directly from `Problems.Taxonomy` by `CertifyAtlas.lean` (plus per-observable core quantifier coverage), surfacing every blank admissible region across all 9 Problem Families without constraining $R$.

```text
  Compiled OpenTheory .oleans
        │
        ▼  (Lean kernel: tools/atlas_engine/CertifyAtlas.lean + KernelAudit.lean)
  3-zoom atlas/ (strategic.json + 9 families/*.json + formal-index.json)
    • kernel-evaluated 882-cell taxonomy (`taxonomy_claim_forms`)
    • 100% auto-discovered non-alias `TheoremFamily`s & dominance edges
    • kernel `Expr`-extracted `region_conjuncts`, `kernel_countermodel_consts`,
      and Bridge `kernel_cert_constants`
        │
        ▼  (read-only, untrusted, task-agnostic)
  tools/frontier_queue.py
   ┌──────────┴──────────┐
   ▼                     ▼
  Lens 1: Inside-Out    Lens 2: Outside-In
  4 boundary operators  882-cell assumption-free
  on kernel Exprs       ClaimForm + quantifier map
   └──────────┬──────────┘
              ▼
  Lexicographically ranked queue (+ --emit-stub zero-sorry OpenClaim)
              │
              ▼  (Conjecture / Proof / Refutation)
  Prove TheoremFamily (+ StrictlyDominates)   OR   Prove Countermodel / UntestableCert
              │
              ▼
  lake exe certify_atlas  ──► resolved targets drain automatically
```

---

## 2. Three Zero-Drift Kernel Invariants

All structural data consumed by `tools/frontier_queue.py` comes directly from Lean's compiled environment (`tools/atlas_engine/KernelAudit.lean` & `CertifyAtlas.lean`):

1. **Kernel `Expr` Conjunct & Constant Extraction (no free-string guesswork):**
   `extractClaimSpecFull` unfolds local region bundles (`Set.ofPred`, `Set.setOf`, `And`, `Inter.inter`, `andRegion`, `Region.of*`) directly in Lean's compiled `Expr` AST to decompose every `TheoremFamily.region` into canonical Lean constants tagged `assumption` vs. `structural`. Likewise, `extractDeclSemanticConstants` extracts exact Lean constants from every Bridge certificate (`kernel_cert_constants`) and countermodel (`kernel_countermodel_consts`).
2. **100% `.olean` Auto-Discovery (no invisible theorems):**
   `CertifyAtlas` scans every compiled `TheoremFamily` and dominance theorem (`Dominates`, `StrictlyDominates`, `DominatesVia`, `DomEquiv`) across all `formal/core/Theorems/**/*.lean` modules, deduplicates `abbrev` re-export aliases, resolves dominance endpoints directly from Lean types, computes `auto_pareto`, and emits the complete graph in `atlas/formal-index.json` (plus `unregistered_theorem_families` in Zoom 2). Newly proved theorems enter both lenses immediately even before manual registration in `Atlas/Registry.lean`.
3. **Single-Source Kernel Taxonomy Export (zero Python duplication):**
   `CertifyAtlas` evaluates `OpenTheory.Problems.allClaimForms` and `ClaimForm.naReason` directly inside Lean and exports `taxonomy_claim_forms` into `atlas/formal-index.json`. `tools/frontier_queue.py` has zero duplicated taxonomy tables or `na_reason` logic.

---

## 3. Lens 1 — Inside-Out (Assumption-Agnostic Frontier Boundary)

Lens 1 operates **strictly on Pareto-maximal frontiers** (`auto_pareto = true`, covering both curated manifests and unregistered `.olean` discoveries; pass `--curated-only` to restrict to curated manifests) and applies four mechanical boundary operators regardless of what assumptions $R$ contains:

| Operator | Trigger on Pareto frontier $T = (R, G)$ | Win if **proved** | Win if **refuted** | Non-vacuity |
| --- | --- | --- | --- | --- |
| **1. `drop_one`** | Kernel-extracted `assumption` conjunct $A_i \in R$ does not occur in `kernel_countermodel_consts`. | New `TheoremFamily` on $R \setminus \{A_i\}$ + `StrictlyDominates` edge (shrinks the Pareto frontier). | Minimality countermodel proving $A_i$ is strictly necessary for $T$. | **Inherited automatically:** $R \subseteq R \setminus \{A_i\}$, so `Witnessed R` implies `Witnessed (R \ {A_i})`. |
| **2. `quantifier_lift`** | $T$ is proved only under `expectation`, `asymptotic`, or `existential` with no stronger-quantifier (`highProb` / `deterministic`) dominator on the same `(family, observable, scope, modality)` and subset of kernel conjuncts. | Stronger `highProb` / `deterministic` `TheoremFamily` + `StrictlyDominates` edge over $T$. | Separation countermodel proving the weaker quantifier cannot lift without an extra hypothesis. | Same witnessed region $R$. |
| **3. `bracket_completion`** | Either a registered `RateBracketEntry` has `sharp = false`, or a quantitative Pareto `upper` (resp. `lower`) frontier lacks a matching opposite-side bound on overlapping kernel conjuncts where the opposite modality is admissible in `taxonomy_claim_forms`. | Matching opposite-side bound sealing a sharp `[L_R, U_R]` bracket (`sharp = true`). | Strictly tighter bound on the proved side showing the current bound was loose. | Same witnessed region $R$. |
| **4. `bridge_closure`** | (A) Any `openGap` cell in `systematic_bridge_matrix`; (B) any `whiteBox`-only cell lacking a black-box (`samples`/`queries`/`adaptive`) verdict; (C) any `testable` cell with `fixedParam`/no transfer whose `kernel_cert_constants` appear in trained-learner frontiers; or (D) any bridgeable Lean assumption constant occurring in $\ge 2$ Pareto frontiers' `region_conjuncts` and zero Bridge `kernel_cert_constants`. | `BlackBoxTesterCert` or `CoupledEmpiricalBridgeContract` (with explicit `ResidualAssumptions`). | `UntestableCert` proving black-box testing or trained transfer is information-theoretically impossible. | Grounded on verified Pareto frontiers / Bridge cells. |

### Structural Conjunct Classification

`KernelAudit.isStructuralConjunctConst` classifies pure Lean/Mathlib typeclass, measurability, probability-measure, and container boilerplate (`Measurable`, `Fintype`, `Nonempty`, `IsProbabilityMeasure`, `IsMarkovKernel`, `Setup.WellPosed`, etc.) as `kind = "structural"` directly during `certify_atlas`. By default `drop_one` targets only `kind = "assumption"` conjuncts (pass `--include-structural` to inspect structural drops explicitly).

---

## 4. Lens 2 — Outside-In (Assumption-Free 882-Cell Question Map)

Inside-Out alone cannot see an area that currently has **zero** proved theorems. Lens 2 closes that blind spot systematically across all 9 Problem Families:

1. **Kernel-Exported 882-Cell `ClaimForm` Projection:** Reads `formal-index.json["taxonomy_claim_forms"]` (`615` admissible + `267` `n/a` = `882` cells) and classifies every admissible `(SettingKind, Observable, Modality)` cell as:
   - **Populated** (at least one auto-discovered or curated Pareto frontier),
   - **`OpenClaim`-only** (tracked as a witnessed open conjecture, not yet proved), or
   - **Blank** (zero proved frontiers and zero `OpenClaim`s).
2. **Core Quantifier Blind-Spot Detection:** Flags observables missing primary quantifiers for their family, prioritizing **family-wide quantifier blind spots** (where an entire family has `0` frontiers in that quantifier).
3. **Assumption-Free Prompting:** Every blank Outside-In slot states a question valid under *any* future assumption lattice:
   > *"What is the weakest non-vacuous region $R \subseteq \mathcal{S}$ (using existing or brand-new Lean assumptions) for which `<observable>` satisfies `<modality>` in `<setting>` — or does an impossibility theorem hold?"*

---

## 5. Lexicographic Priority Tiers, Promotion Gate & Zero-Python TCB

`tools/frontier_queue.py` uses **lexicographic mathematical priority tiers** instead of opaque heuristic point sums:

- **Inside-Out:** `T1` (explicitly registered open gaps: Bridge `openGap`, open `[L_R, U_R]` brackets, tracked quantifier gaps) → `T2` (unbridged Lean assumption constants across multiple frontiers, non-static `whiteBox`-only cells, trained-learner transfer lifts, untracked `expectation`/`asymptotic` lifts) → `T3` (unmatched one-sided brackets, `drop_one` assumption relaxations ordered by Lean-constant citation count and family thinness), breaking ties by `core-general` before task instances.
- **Outside-In:** `T1` (completely virgin observables & family-wide quantifier blind spots) → `T2` (virgin `(observable, modality)` cells) → `T3` (per-observable quantifier gaps) → `T4` (partial setting coverage gaps), ordered by lowest family coverage first.

`tools/frontier_queue.py` is **100% untrusted** and **never writes into `atlas/`**. Any candidate promoted into Lean as a `Problems.OpenClaim` (optionally starting from `--emit-stub <target-id>`) must pass Lean's kernel (`0 sorry`, `{propext, Classical.choice, Quot.sound}`, mandatory `WellPosedWitnessed` / `Witnessed`, `statement_gate --fail`). Once proved or refuted and `lake exe certify_atlas` is re-run, the target **drains automatically**.

---

## 6. CLI Usage

```bash
# Default two-lens ranked queue (100% .olean auto-discovered + curated manifests)
python3 tools/frontier_queue.py

# Core general DL only, top 25 targets
python3 tools/frontier_queue.py --scope core --top 25

# Restrict to curated manifests only (compare against full .olean auto-discovery)
python3 tools/frontier_queue.py --curated-only

# Inspect a single Problem Family or single operator
python3 tools/frontier_queue.py --family optimization
python3 tools/frontier_queue.py --lens inside-out --operator drop_one --top 20
python3 tools/frontier_queue.py --lens outside-in --format markdown

# Machine-readable JSON output for research / proof agents
python3 tools/frontier_queue.py --format json --top 30

# Generate a zero-sorry Lean `Problems.OpenClaim` skeleton for any target ID
python3 tools/frontier_queue.py --emit-stub io.bracket.rb_gen_rrr_plateau_vs_bayes
```

See [docs/atlas.md](atlas.md) for the 3-zoom Atlas specification and [docs/ARCHITECTURE.md](ARCHITECTURE.md) for the full 6-layer architecture.
