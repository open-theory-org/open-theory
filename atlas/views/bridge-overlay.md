# Systematic Quantitative Bridge Layer Overlay

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

## Bridge Region Classifications

| Closure Class | Access Model | Status | Distance Metric | Lean Certificate |
|---|---|---|---|---|
| `cls:ctx_full:5b97b19a9ecb5b18` | `white-box` | `white-box-checkable` | `exact-nat-budget` | `OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable` |
| `cls:ctx_full:0d6786e3ab035787` | `queries` | `black-box-testable` | `taskDist_uniformOn` | `OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable` |
| `cls:ctx_full:0d6786e3ab035787` | `samples` | `provably-untestable` | `ae_eq_NullSingletonClass` | `OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable` |
| `cls:ctx_full:6d6d380425e036fe` | `samples` | `provably-untestable` | `ae_eq_NullSingletonClass` | `OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable` |

## Bridge Guarantee Transfers

| Transfer ID | Scope | Distance Metric | Penalty Formula | Lean Certificate |
|---|---|---|---|---|
| `transfer_near_fixed_param` | `fixed-param` | `Assumptions.taskDist` | `b + B * eps.toReal` | `OpenTheory.Bridge.Generative.rule_near_transfer_fixedParam` |
| `transfer_near_lipschitz_fixed_param` | `fixed-param` | `Assumptions.taskDist` | `b + B * eps.toReal` | `OpenTheory.Bridge.Generative.bridge_near_lipschitz_transfer` |
