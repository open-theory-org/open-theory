# OpenTheory Generative Atlas Summary

<!-- Generated deterministically from Lean-certified atlas/graph.json by tools/generative/views.py -->

## Anti-Tautology & Progress Metrics

- **Signatures:** 2
- **Structural Extension DAG Contexts:** 23
- **Unified Propositions:** 2573
- **Moore-Closure Assumption Classes:** 831
- **Total Sequents:** 1630
  - `proved-nonvacuous`: 345
  - `proved-antecedent-vacuous`: 1
  - `proved-unwitnessed`: 1268
  - `proved-vacuous`: 1
  - `disproved` (polymorphic countermodels): 13
  - `counterexample-candidate`: 0
  - `unresolved` (budget-scoped): 1
  - `uninvestigated`: 1
  - `informal-target`: 0
- **Substantive Compositional Leverage (`DL-1`):** `tier2-substantive` nonvacuous minimal = 341 (total `tier2-substantive` = 1572, `tier1-logical` = 43)
- **Permanently Subset-Minimal Sequents (`proved_subset_minimal = true`):** 9
- **Bridge Region Classifications:** 1255 (white-box=221, testable=124, untestable=812, bridge-open=98)
- **Lean-Certified Bridge Transfers:** 8
- **Lean-Certified Bridge Cards (`atlas/bridge/`):** 16
- **Lean-Certified Spec Claims (`specs/claims/`):** 9
- **Lean-Certified Isolation Theorems:** 10
- **Lean-Certified Enumeration & Soundness Theorems:** 12
- **Frontier Compression & `[L_R, U_R]` Sharp Brackets (`frontier-brackets.md`):** 1514 per-proposition frontiers (collapsed `inherited_true`=67287, `open_frontier`=2); 2837 `(Region × Template)` grid cells (`covered-proved`=832, `inherited-proved`=1988, `covered-disproved`=5, `inherited-disproved`=2, `covered-mixed`=10, `open-frontier`=0); 905 brackets (`sealed`=0, `open-gap`=6, `upper-only`=865, `lower-only`=34, `open`=0)
- **Composition Recipes vs. Logical Nesting (`composition-recipes.md`):** 7 structural recipes (`seq`/`par`/`scan`/`reparam`/`comp`) separated from 1026 logical nesting edges (`R₂ ⊂ R₁`)
- **3-View Audit Toggle (`audit-view.md`):** 1587 substantive leaves vs. 43 audit-only leaves (`tier1-logical`=43, vacuity=2, drop-one countermodels=13)
- **Research Work Queues (`audit-view.md`):** missing-minimality=356 (102 one countermodel away from sealing), missing-tierA-witness=1268
- **Scope Separation (General Core vs. Task-Instance Labs vs. M1 Frozen):** core-general-dl=1600 (37 composed, 6 minimal), task-instance[modularaddition]=6 (0 composed, 0 minimal), task-instance[parity]=4 (0 composed, 0 minimal), m1-frozen-logic=20 (3 minimal)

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
| `ctx_info_theory` | ctx_prob | 33 | *(native templates)* |
| `ctx_setting_wellposed` | ctx_prob | 53 | *(native templates)* |
| `ctx_setting_iid` | ctx_setting_wellposed | 90 | *(native templates)* |
| `ctx_setting_bridge_near` | ctx_borel_prob, ctx_setting_wellposed | 113 | *(native templates)* |
| `ctx_l3_contexts` | ctx_setting_wellposed | 79 | *(native templates)* |
| `ctx_training_dynamics` | ctx_metric | 21 | *(native templates)* |
| `ctx_singular_slt` | ctx_borel_prob | 33 | *(native templates)* |
| `ctx_coupled_stability_robustness` | ctx_training_dynamics, ctx_setting_bridge_near | 132 | *(native templates)* |
| `ctx_expanded_assumptions` | ctx_l3_contexts | 88 | *(native templates)* |
| `ctx_feature_learning` | ctx_training_dynamics, ctx_setting_iid | 106 | *(native templates)* |
| `ctx_depth_hierarchy` | ctx_training_dynamics, ctx_l3_contexts | 99 | *(native templates)* |
| `ctx_sequence_icl` | ctx_training_dynamics, ctx_expanded_assumptions | 108 | *(native templates)* |
| `ctx_generative_dro` | ctx_info_theory, ctx_expanded_assumptions | 125 | *(native templates)* |
| `ctx_instance_modularaddition` | ctx_setting_iid | 90 | *(native templates)* |
| `ctx_instance_parity` | ctx_setting_iid | 90 | *(native templates)* |
