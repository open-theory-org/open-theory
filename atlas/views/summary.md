# OpenTheory Generative Atlas Summary

<!-- Generated deterministically from Lean-certified atlas/graph.json by tools/generative/views.py -->

## Anti-Tautology & Progress Metrics

- **Signatures:** 1
- **Structural Extension DAG Contexts:** 8
- **Unified Propositions:** 46
- **Moore-Closure Assumption Classes:** 18
- **Total Sequents:** 20
  - `proved-nonvacuous`: 9
  - `proved-antecedent-vacuous`: 1
  - `proved-vacuous`: 1
  - `disproved` (polymorphic countermodels): 7
  - `unresolved` (budget-scoped): 1
  - `uninvestigated`: 1
- **Substantive vs Logical Leverage (`DL-1`):** `tier2-substantive` = 9, `tier1-logical` = 2
- **Permanently Subset-Minimal Sequents (`proved_subset_minimal = true`):** 3
- **Lean-Certified Bridge Regions:** 4 (white-box=1, testable=1, untestable=2)
- **Lean-Certified Bridge Transfers:** 2
- **Lean-Certified Isolation Theorems:** 10
- **Lean-Certified Enumeration & Soundness Theorems:** 11

## Exact Lean-Computed Bounded Space Counts ($G_{k,b} = \mathcal{P}_{k,b}$)

| Context | Parents | Active Structures | Exact $G_{k,b}$ Counts |
|---|---|---|---|
| `ctx_bare` | *(root)* | 0 | `k2_b1`=2, `k3_b0`=5, `k4_b0`=5 |
| `ctx_top` | ctx_bare | 3 | `k2_b1`=4, `k3_b0`=7, `k4_b0`=8 |
| `ctx_metric` | ctx_top | 6 | `k2_b1`=4, `k3_b0`=11, `k4_b0`=12 |
| `ctx_meas` | ctx_bare | 3 | `k2_b1`=4, `k3_b0`=7, `k4_b0`=8 |
| `ctx_prob` | ctx_meas | 4 | `k2_b1`=4, `k3_b0`=11, `k4_b0`=16 |
| `ctx_cost` | ctx_bare | 1 | `k2_b1`=2, `k3_b0`=9, `k4_b0`=21 |
| `ctx_borel_prob` | ctx_metric, ctx_prob | 13 | `k2_b1`=6, `k3_b0`=17, `k4_b0`=23 |
| `ctx_full` | ctx_borel_prob, ctx_cost | 14 | `k2_b1`=6, `k3_b0`=21, `k4_b0`=39 |
