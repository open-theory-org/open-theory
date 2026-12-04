# OpenTheory Generative Atlas Summary

<!-- Generated deterministically from Lean-certified atlas/graph.json by tools/generative/views.py -->

## Anti-Tautology & Progress Metrics

- **Signatures:** 2
- **Structural Extension DAG Contexts:** 27
- **Unified Propositions:** 4532
- **Moore-Closure Assumption Classes:** 1421
- **Total Sequents:** 2989
  - `proved-nonvacuous`: 661
  - `proved-antecedent-vacuous`: 1
  - `proved-unwitnessed`: 2246
  - `proved-vacuous`: 1
  - `disproved` (polymorphic countermodels): 69
  - `counterexample-candidate`: 0
  - `unresolved` (budget-scoped): 1
  - `uninvestigated`: 10
  - `informal-target`: 0
- **Substantive Compositional Leverage (`DL-1`):** `tier2-substantive` nonvacuous minimal = 656 (total `tier2-substantive` = 2855, `tier1-logical` = 54)
- **Permanently Subset-Minimal Sequents (`proved_subset_minimal = true`):** 37
- **Bridge Region Classifications:** 5003 (white-box=1256, testable=596, untestable=2860, bridge-open=291)
- **Lean-Certified Bridge Transfers:** 18
- **Lean-Certified Bridge Cards (`atlas/bridge/`):** 16
- **Lean-Certified Spec Claims (`specs/claims/`):** 9
- **Lean-Certified Isolation Theorems:** 10
- **Lean-Certified Enumeration & Soundness Theorems:** 12
- **Frontier Compression & `[L_R, U_R]` Sharp Brackets (`frontier-brackets.md`):** 2780 per-proposition frontiers (collapsed `inherited_true`=163655, `open_frontier`=11); 5715 `(Region × Template)` grid cells (`covered-proved`=1399, `inherited-proved`=4210, `covered-disproved`=13, `inherited-disproved`=8, `covered-mixed`=78, `open-frontier`=7); 1748 brackets (`sealed`=22, `open-gap`=96, `upper-only`=1533, `lower-only`=97, `open`=0)
- **Composition Recipes vs. Logical Nesting (`composition-recipes.md`):** 25 structural recipes (`seq`/`par`/`scan`/`reparam`/`comp`) separated from 1818 logical nesting edges (`R₂ ⊂ R₁`)
- **3-View Audit Toggle (`audit-view.md`):** 2935 substantive leaves vs. 54 audit-only leaves (`tier1-logical`=54, vacuity=2, drop-one countermodels=69)
- **Research Work Queues (`audit-view.md`):** missing-minimality=620 (145 one countermodel away from sealing), missing-tierA-witness=2246
- **Scope Separation (General Core vs. Task-Instance Labs vs. M1 Frozen):** core-general-dl=2254 (27 composed, 32 minimal), task-instance[foldedmodularaddition]=72 (0 composed, 0 minimal), task-instance[modarith]=605 (0 composed, 2 minimal), task-instance[parity]=4 (0 composed, 0 minimal), task-instance[relabelledmodularaddition]=34 (0 composed, 0 minimal), m1-frozen-logic=20 (3 minimal)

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
| `ctx_setting_bridge_near` | ctx_borel_prob, ctx_setting_wellposed | 119 | *(native templates)* |
| `ctx_l3_contexts` | ctx_setting_wellposed | 81 | *(native templates)* |
| `ctx_training_dynamics` | ctx_metric | 22 | *(native templates)* |
| `ctx_singular_slt` | ctx_borel_prob | 33 | *(native templates)* |
| `ctx_coupled_stability_robustness` | ctx_training_dynamics, ctx_setting_bridge_near | 143 | *(native templates)* |
| `ctx_expanded_assumptions` | ctx_l3_contexts | 93 | *(native templates)* |
| `ctx_feature_learning` | ctx_training_dynamics, ctx_setting_iid | 115 | *(native templates)* |
| `ctx_depth_hierarchy` | ctx_training_dynamics, ctx_l3_contexts | 101 | *(native templates)* |
| `ctx_sequence_icl` | ctx_training_dynamics, ctx_expanded_assumptions | 111 | *(native templates)* |
| `ctx_generative_dro` | ctx_info_theory, ctx_expanded_assumptions | 144 | *(native templates)* |
| `ctx_relabelled_modadd` | ctx_setting_wellposed | 83 | *(native templates)* |
| `ctx_folded_modadd` | ctx_relabelled_modadd | 90 | *(native templates)* |
| `ctx_sota_architectures` | ctx_folded_modadd | 100 | *(native templates)* |
| `ctx_instance_foldedmodularaddition` | ctx_setting_iid | 99 | *(native templates)* |
| `ctx_instance_parity` | ctx_setting_iid | 99 | *(native templates)* |
| `ctx_instance_relabelledmodularaddition` | ctx_setting_iid | 100 | *(native templates)* |
