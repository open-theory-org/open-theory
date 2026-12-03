# OpenTheory Generative Atlas Summary

<!-- Generated deterministically from Lean-certified atlas/graph.json by tools/generative/views.py -->

## Anti-Tautology & Progress Metrics

- **Signatures:** 2
- **Structural Extension DAG Contexts:** 24
- **Unified Propositions:** 1580
- **Moore-Closure Assumption Classes:** 563
- **Total Sequents:** 771
  - `proved-nonvacuous`: 679
  - `proved-antecedent-vacuous`: 1
  - `proved-unwitnessed`: 2
  - `proved-vacuous`: 1
  - `disproved` (polymorphic countermodels): 77
  - `counterexample-candidate`: 0
  - `unresolved` (budget-scoped): 1
  - `uninvestigated`: 10
  - `informal-target`: 0
- **Substantive Compositional Leverage (`DL-1`):** `tier2-substantive` nonvacuous minimal = 661 (total `tier2-substantive` = 673, `tier1-logical` = 10)
- **Permanently Subset-Minimal Sequents (`proved_subset_minimal = true`):** 40
- **Bridge Region Classifications:** 568 (white-box=68, testable=17, untestable=95, bridge-open=388)
- **Lean-Certified Bridge Transfers:** 23
- **Lean-Certified Bridge Cards (`atlas/bridge/`):** 16
- **Lean-Certified Spec Claims (`specs/claims/`):** 9
- **Lean-Certified Isolation Theorems:** 10
- **Lean-Certified Enumeration & Soundness Theorems:** 12
- **Frontier Compression & `[L_R, U_R]` Sharp Brackets (`frontier-brackets.md`):** 658 frontiers (collapsed `inherited_true`=4671, `open_frontier`=11); 53 brackets (`sealed`=22, `open-gap`=9, `upper-only`=13, `lower-only`=3, `open`=6)
- **Composition Recipes vs. Logical Nesting (`composition-recipes.md`):** 20 structural recipes (`seq`/`par`/`scan`/`reparam`/`comp`) separated from 591 logical nesting edges (`R₂ ⊂ R₁`)
- **3-View Audit Toggle (`audit-view.md`):** 761 substantive leaves vs. 10 audit-only leaves (`tier1-logical`=10, vacuity=2, drop-one countermodels=77)
- **Scope Separation (General Core vs. M3 Lab vs. M1 Frozen):** core-general-dl=595 (51 composed, 32 minimal), m3-modarith-lab=156 (3 composed, 5 minimal), m1-frozen-logic=20 (3 minimal)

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
| `ctx_setting_wellposed` | ctx_prob | 47 | *(native templates)* |
| `ctx_setting_iid` | ctx_setting_wellposed | 42 | *(native templates)* |
| `ctx_setting_bridge_near` | ctx_borel_prob, ctx_setting_wellposed | 70 | *(native templates)* |
| `ctx_training_dynamics` | ctx_metric | 21 | *(native templates)* |
| `ctx_singular_slt` | ctx_borel_prob | 5 | *(native templates)* |
| `ctx_info_theory` | ctx_prob | 26 | *(native templates)* |
| `ctx_relabelled_modadd` | ctx_setting_wellposed | 30 | *(native templates)* |
| `ctx_folded_modadd` | ctx_relabelled_modadd | 19 | *(native templates)* |
| `ctx_l3_contexts` | ctx_setting_wellposed | 68 | *(native templates)* |
| `ctx_sota_architectures` | ctx_folded_modadd | 14 | *(native templates)* |
| `ctx_coupled_stability_robustness` | ctx_training_dynamics, ctx_setting_bridge_near | 43 | *(native templates)* |
| `ctx_expanded_assumptions` | ctx_folded_modadd, ctx_l3_contexts | 22 | *(native templates)* |
| `ctx_feature_learning` | ctx_training_dynamics, ctx_setting_iid | 10 | *(native templates)* |
| `ctx_generative_dro` | ctx_info_theory, ctx_expanded_assumptions | 54 | *(native templates)* |
| `ctx_depth_hierarchy` | ctx_training_dynamics, ctx_l3_contexts | 8 | *(native templates)* |
| `ctx_sequence_icl` | ctx_training_dynamics, ctx_expanded_assumptions | 16 | *(native templates)* |
