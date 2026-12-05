# OpenTheory Generative Atlas Summary

<!-- Generated deterministically from Lean-certified atlas/graph.json by tools/generative/views.py -->

## Anti-Tautology & Progress Metrics

- **Signatures:** 2
- **Structural Extension DAG Contexts:** 27
- **Unified Propositions:** 4550
- **Moore-Closure Assumption Classes:** 1426
- **Total Sequents:** 3001
  - `proved-nonvacuous`: 661
  - `proved-antecedent-vacuous`: 1
  - `proved-unwitnessed`: 2258
  - `proved-vacuous`: 1
  - `disproved` (polymorphic countermodels): 69
  - `counterexample-candidate`: 0
  - `unresolved` (budget-scoped): 1
  - `uninvestigated`: 10
  - `informal-target`: 0
- **Substantive Compositional Leverage (`DL-1`):** `tier2-substantive` nonvacuous minimal = 656 (total `tier2-substantive` = 2867, `tier1-logical` = 54)
- **Permanently Subset-Minimal Sequents (`proved_subset_minimal = true`):** 37
- **Bridge Region Classifications:** 5028 (white-box=1266, testable=596, untestable=2875, bridge-open=291)
- **Lean-Certified Bridge Transfers:** 18
- **Lean-Certified Bridge Cards (`atlas/bridge/`):** 16
- **Lean-Certified Spec Claims (`specs/claims/`):** 9
- **Lean-Certified Isolation Theorems:** 10
- **Lean-Certified Enumeration & Soundness Theorems:** 12
- **Frontier Compression & `[L_R, U_R]` Sharp Brackets (`frontier-brackets.md`):** 2792 per-proposition frontiers (collapsed `inherited_true`=164526, `open_frontier`=11); 6279 `(Region × Template)` grid cells (`covered-proved`=1416, `inherited-proved`=4750, `covered-disproved`=14, `inherited-disproved`=15, `covered-mixed`=77, `open-frontier`=7); 313 brackets (`sealed`=22, `open-gap`=14, `upper-only`=140, `lower-only`=137, `open`=0)
- **Composition Recipes vs. Logical Nesting (`composition-recipes.md`):** 25 structural recipes (`seq`/`par`/`scan`/`reparam`/`comp`) separated from 1828 logical nesting edges (`R₂ ⊂ R₁`)
- **3-View Audit Toggle (`audit-view.md`):** 2947 substantive leaves vs. 54 audit-only leaves (`tier1-logical`=54, vacuity=2, drop-one countermodels=69); roles: `canonical-claim`=988, `supporting-lemma`=1941, `logical-helper`=54
- **Closed `ClaimGrammar` & *A Priori* Open-Claim Grid (`open-claims.md`):** 468 algebraic forms (315 admissible, 153 `n/a`); 1014 `(Region × Observable × Modality)` cells (`proved-direct`=72, `disproved`=16, `formal-open`=0, `prose-open`=35, `unexplored-open`=563, `n/a`=328); unified inventory: 9 Lean `OpenFrontier_*`, 4 open atlas cards, 74 open programme targets
- **Research Work Queues (`audit-view.md`):** missing-minimality=620 (145 one countermodel away from sealing), missing-tierA-witness=2258
- **Scope Separation (General Core vs. Task-Instance Labs vs. M1 Frozen):** core-general-dl=2266 (27 composed, 32 minimal), task-instance[foldedmodularaddition]=72 (0 composed, 0 minimal), task-instance[modarith]=605 (0 composed, 2 minimal), task-instance[parity]=4 (0 composed, 0 minimal), task-instance[relabelledmodularaddition]=34 (0 composed, 0 minimal), m1-frozen-logic=20 (3 minimal)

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
| `ctx_setting_iid` | ctx_setting_wellposed | 101 | *(native templates)* |
| `ctx_setting_bridge_near` | ctx_borel_prob, ctx_setting_wellposed | 119 | *(native templates)* |
| `ctx_l3_contexts` | ctx_setting_wellposed | 81 | *(native templates)* |
| `ctx_training_dynamics` | ctx_metric | 22 | *(native templates)* |
| `ctx_singular_slt` | ctx_borel_prob | 33 | *(native templates)* |
| `ctx_coupled_stability_robustness` | ctx_training_dynamics, ctx_setting_bridge_near | 143 | *(native templates)* |
| `ctx_expanded_assumptions` | ctx_l3_contexts | 93 | *(native templates)* |
| `ctx_feature_learning` | ctx_training_dynamics, ctx_setting_iid | 117 | *(native templates)* |
| `ctx_depth_hierarchy` | ctx_training_dynamics, ctx_l3_contexts | 101 | *(native templates)* |
| `ctx_sequence_icl` | ctx_training_dynamics, ctx_expanded_assumptions | 111 | *(native templates)* |
| `ctx_generative_dro` | ctx_info_theory, ctx_expanded_assumptions | 144 | *(native templates)* |
| `ctx_relabelled_modadd` | ctx_setting_wellposed | 83 | *(native templates)* |
| `ctx_folded_modadd` | ctx_relabelled_modadd | 90 | *(native templates)* |
| `ctx_sota_architectures` | ctx_folded_modadd | 100 | *(native templates)* |
| `ctx_instance_foldedmodularaddition` | ctx_setting_iid | 101 | *(native templates)* |
| `ctx_instance_parity` | ctx_setting_iid | 101 | *(native templates)* |
| `ctx_instance_relabelledmodularaddition` | ctx_setting_iid | 102 | *(native templates)* |
