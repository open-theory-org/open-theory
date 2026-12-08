# Two-Lens Systematic Open-Theorem Generation

OpenTheory separates **certifying what is proved** (Lean kernel, `tools/atlas_engine/CertifyAtlas.lean`) from **proposing what to prove next** (untrusted read-only CLI, `tools/frontier_queue.py`).

This document explains the **Two-Lens Frontier Method** used to generate relevant, non-vacuous open theorems systematically across the entire theory without combinatorial spam or Python-TCB pollution.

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

- **Lens 1 (Inside-Out — Assumption-Agnostic Boundary Expansion):** takes *whatever* assumption structure $R$ each proved Pareto-maximal theorem actually uses, and systematically probes its immediate mathematical boundary via four canonical operators.
- **Lens 2 (Outside-In — Assumption-Free Question Map):** projects all certified frontiers and `OpenClaim`s onto the complete 882-cell `ClaimForm` partition (plus core quantifier coverage per observable) and flags every blank admissible region across all 9 Problem Families without constraining $R$.

```text
  Lean-certified 3-zoom atlas/ (strategic.json + 9 families/*.json)
                         │
                         ▼  (read-only, untrusted, task-agnostic)
              tools/frontier_queue.py
               ┌─────────┴─────────┐
               ▼                   ▼
   Lens 1: Inside-Out       Lens 2: Outside-In
   4 boundary operators     882-cell assumption-free
   on Pareto frontiers      ClaimForm + quantifier map
               └─────────┬─────────┘
                         ▼
       Ranked open-theorem queue (+ --emit-stub zero-sorry OpenClaim)
                         │
                         ▼  (Conjecture / Proof / Refutation)
   Prove TheoremFamily (+ StrictlyDominates)   OR   Prove Countermodel / UntestableCert
                         │
                         ▼
              lake exe certify_atlas  ──► resolved targets drain automatically
```

---

## 2. Lens 1 — Inside-Out (Assumption-Agnostic Frontier Boundary)

Lens 1 operates **strictly on Pareto-maximal frontiers** (`pareto = true` in `atlas/families/*.json`) — never on theorems already subsumed by a `StrictlyDominates` edge — and applies four mechanical boundary operators regardless of what assumptions $R$ contains:

| Operator | Trigger on Pareto frontier $T = (R, G)$ | Win if **proved** | Win if **refuted** | Non-vacuity |
| --- | --- | --- | --- | --- |
| **1. `drop_one`** | Non-structural assumption $A_i \in R$ has no matching entry in `countermodel_decls`. | New `TheoremFamily` on $R \setminus \{A_i\}$ + `StrictlyDominates` edge (shrinks the Pareto frontier). | Minimality countermodel proving $A_i$ is strictly necessary for $T$. | **Inherited automatically:** $R \subseteq R \setminus \{A_i\}$, so `Witnessed R` implies `Witnessed (R \ {A_i})`. |
| **2. `quantifier_lift`** | $T$ is proved only under `expectation`, `asymptotic`, or `existential` with no stronger-quantifier (`highProb` / `deterministic`) dominator on the same `(family, observable, scope, modality)` and region. | Stronger `highProb` / `deterministic` `TheoremFamily` + `StrictlyDominates` edge over $T$. | Separation countermodel proving the weaker quantifier cannot lift without an extra hypothesis. | Same witnessed region $R$. |
| **3. `bracket_completion`** | Either a registered `RateBracketEntry` has `sharp = false`, or a quantitative Pareto `upper` (resp. `lower`) frontier lacks a matching opposite-side bound on the same `(observable, scope, setting)`. | Matching opposite-side bound sealing a sharp `[L_R, U_R]` bracket (`sharp = true`). | Strictly tighter bound on the proved side showing the current bound was loose. | Same witnessed region $R$. |
| **4. `bridge_closure`** | (A) Any `openGap` cell in `systematic_bridge_matrix`; (B) any `whiteBox`-only cell lacking a black-box (`samples`/`queries`/`adaptive`) `testable` or `untestable` verdict; (C) any `testable` cell with `fixedParam`/no transfer cited in trained-learner families; or (D) any non-structural primitive cited by $\ge 2$ Pareto frontiers with zero Bridge cells. | `BlackBoxTesterCert` or `CoupledEmpiricalBridgeContract` (with explicit `ResidualAssumptions`). | `UntestableCert` proving black-box testing or trained transfer is information-theoretically impossible. | Grounded on verified Pareto frontiers / Bridge cells. |

### Filtering Structural Noise

Bare typing/container predicates (`Fintype`, `MeasurableSpace`, `Setup.*`, `Access.*`, `Metrics.*`, `Derived.*`, and Bridge contract type names) are excluded from `drop_one` and unbridged-primitive targets by default so the queue surfaces genuine mathematical assumptions (use `--include-structural` to inspect them explicitly).

---

## 3. Lens 2 — Outside-In (Assumption-Free 882-Cell Question Map)

Inside-Out alone cannot see an area that currently has **zero** proved theorems. Lens 2 closes that blind spot systematically across all 9 Problem Families:

1. **Exact 882-Cell `ClaimForm` Projection:** Mirrors `Problems.Taxonomy.ClaimForm.naReason` verbatim (`615` admissible + `267` `n/a` = `882` cells), classifying every admissible `(SettingKind, Observable, Modality)` cell as:
   - **Populated** (at least one certified Pareto frontier),
   - **`OpenClaim`-only** (tracked as a witnessed open conjecture, not yet proved), or
   - **Blank** (zero proved frontiers and zero `OpenClaim`s).
2. **Core Quantifier Blind-Spot Detection:** Flags observables that lack core quantifiers for their family (for instance, `optimization` observables having deterministic convergence theorems but zero `highProb` or `expectation` stochastic frontiers).
3. **Assumption-Free Prompting:** Every blank Outside-In slot states a question valid under *any* future assumption lattice:
   > *"What is the weakest non-vacuous region $R \subseteq \mathcal{S}$ (using existing or brand-new Lean assumptions) for which `<observable>` satisfies `<modality>` in `<setting>` — or does an impossibility theorem hold?"*

---

## 4. Two-Stage Promotion Loop & Zero-Python TCB

`tools/frontier_queue.py` is **100% untrusted** and **never writes into `atlas/`**. Nothing generated by the queue enters the repository as a claim until it passes Lean's kernel:

1. **Queue Selection (`tools/frontier_queue.py`):** Ranks targets deterministically using an explicit score breakdown (`scope`, `family_thinness`, `primitive_leverage` / `virgin_territory`, `urgency`, and `family_quantifier_blindspot`).
2. **Conjecture Synthesis & Kernel Gate:** A mathematician or proof agent takes a target (optionally starting from `--emit-stub <target-id>`) and writes a concrete zero-`sorry` `Problems.OpenClaim` — or proves the result directly. To pass CI, any promoted `OpenClaim` MUST:
   - compile with **0 `sorry`** and strictly `{propext, Classical.choice, Quot.sound}`,
   - carry a kernel-proved **`WellPosedWitnessed` / `Witnessed`** non-vacuity proof,
   - pass `tests/regression/statement_gate.py --fail` (anti-hollowness), and
   - not already be subsumed by an existing frontier (`¬ OpenClaim.isSubsumedBy`).
3. **Proof or Refutation & Self-Draining Recertification:** Once the target is proved (`TheoremFamily` + `StrictlyDominates` / `RateBracketEntry` / `BlackBoxTesterCert`) or refuted (`Countermodel` / `UntestableCert`) and `lake exe certify_atlas` is re-run, the target **automatically drains** from `tools/frontier_queue.py`.

---

## 5. CLI Usage

```bash
# Default two-lens ranked queue (top 15 Inside-Out + full 9-family map + top 15 Outside-In)
python3 tools/frontier_queue.py

# Core general DL only, top 25 targets
python3 tools/frontier_queue.py --scope core --top 25

# Inspect a single Problem Family or single operator
python3 tools/frontier_queue.py --family optimization
python3 tools/frontier_queue.py --lens inside-out --operator bridge_closure --top 20
python3 tools/frontier_queue.py --lens outside-in --format markdown

# Machine-readable JSON output for research / proof agents
python3 tools/frontier_queue.py --format json --top 30

# Generate a zero-sorry Lean `Problems.OpenClaim` skeleton for any target ID
python3 tools/frontier_queue.py --emit-stub io.bracket.rb_gen_rrr_plateau_vs_bayes
```

See [docs/atlas.md](atlas.md) for the 3-zoom Atlas specification and [docs/ARCHITECTURE.md](ARCHITECTURE.md) for the full 6-layer architecture.
