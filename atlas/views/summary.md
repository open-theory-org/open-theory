# OpenTheory Generative Atlas Summary

<!-- Generated deterministically from Lean-certified atlas/graph.json by tools/generative/views.py -->

## Anti-Tautology & Progress Metrics

- **Signatures:** 2
- **Structural Extension DAG Contexts:** 23
- **Unified Propositions:** 3570
- **Moore-Closure Assumption Classes:** 1138
- **Total Sequents:** 2280
  - `proved-nonvacuous`: 589
  - `proved-antecedent-vacuous`: 1
  - `proved-unwitnessed`: 1630
  - `proved-vacuous`: 1
  - `disproved` (polymorphic countermodels): 53
  - `counterexample-candidate`: 0
  - `unresolved` (budget-scoped): 1
  - `uninvestigated`: 5
  - `informal-target`: 0
- **Substantive Compositional Leverage (`DL-1`):** `tier2-substantive` nonvacuous minimal = 584 (total `tier2-substantive` = 2172, `tier1-logical` = 49)
- **Permanently Subset-Minimal Sequents (`proved_subset_minimal = true`):** 36
- **Bridge Region Classifications:** 4709 (white-box=1231, testable=596, untestable=2846, bridge-open=36)
- **Lean-Certified Bridge Transfers:** 15
- **Lean-Certified Bridge Cards (`atlas/bridge/`):** 16
- **Lean-Certified Spec Claims (`specs/claims/`):** 9
- **Lean-Certified Isolation Theorems:** 10
- **Lean-Certified Enumeration & Soundness Theorems:** 12
- **Frontier Compression & `[L_R, U_R]` Sharp Brackets (`frontier-brackets.md`):** 2108 per-proposition frontiers (collapsed `inherited_true`=114149, `open_frontier`=6); 4322 `(Region × Template)` grid cells (`covered-proved`=1126, `inherited-proved`=3132, `covered-disproved`=11, `inherited-disproved`=4, `covered-mixed`=46, `open-frontier`=3); 1278 brackets (`sealed`=10, `open-gap`=23, `upper-only`=1180, `lower-only`=65, `open`=0)
- **Composition Recipes vs. Logical Nesting (`composition-recipes.md`):** 13 structural recipes (`seq`/`par`/`scan`/`reparam`/`comp`) separated from 1439 logical nesting edges (`R₂ ⊂ R₁`)
- **3-View Audit Toggle (`audit-view.md`):** 2231 substantive leaves vs. 49 audit-only leaves (`tier1-logical`=49, vacuity=2, drop-one countermodels=53)
- **Research Work Queues (`audit-view.md`):** missing-minimality=510 (125 one countermodel away from sealing), missing-tierA-witness=1630
- **Scope Separation (General Core vs. Task-Instance Labs vs. M1 Frozen):** core-general-dl=2250 (26 composed, 33 minimal), task-instance[modularaddition]=6 (0 composed, 0 minimal), task-instance[parity]=4 (0 composed, 0 minimal), m1-frozen-logic=20 (3 minimal)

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
| `ctx_info_theory` | ctx_prob | 41 | *(native templates)* |
| `ctx_setting_wellposed` | ctx_prob | 55 | *(native templates)* |
| `ctx_setting_iid` | ctx_setting_wellposed | 99 | *(native templates)* |
| `ctx_setting_bridge_near` | ctx_borel_prob, ctx_setting_wellposed | 118 | *(native templates)* |
| `ctx_l3_contexts` | ctx_setting_wellposed | 81 | *(native templates)* |
| `ctx_training_dynamics` | ctx_metric | 22 | *(native templates)* |
| `ctx_singular_slt` | ctx_borel_prob | 33 | *(native templates)* |
| `ctx_coupled_stability_robustness` | ctx_training_dynamics, ctx_setting_bridge_near | 142 | *(native templates)* |
| `ctx_expanded_assumptions` | ctx_l3_contexts | 93 | *(native templates)* |
| `ctx_feature_learning` | ctx_training_dynamics, ctx_setting_iid | 115 | *(native templates)* |
| `ctx_depth_hierarchy` | ctx_training_dynamics, ctx_l3_contexts | 101 | *(native templates)* |
| `ctx_sequence_icl` | ctx_training_dynamics, ctx_expanded_assumptions | 111 | *(native templates)* |
| `ctx_generative_dro` | ctx_info_theory, ctx_expanded_assumptions | 144 | *(native templates)* |
| `ctx_instance_modularaddition` | ctx_setting_iid | 99 | *(native templates)* |
| `ctx_instance_parity` | ctx_setting_iid | 99 | *(native templates)* |
