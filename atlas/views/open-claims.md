# OpenTheory Systematic Open-Claim Atlas (`ClaimGrammar` Grid)

<!-- Generated deterministically from Lean-certified atlas/graph.json + prose overlays by tools/generative/views.py -->

## 1. Closed Algebraic Claim Grammar (`Foundations.Generative.ClaimGrammar`)

- **Product Space:** `SettingKind` (6) × `ObservableKind` (13) × `ClaimModality` (6) = **468** claim forms
- **Kernel-Proved Partition (`OpenTheory.Generative.claimForms_partition`):** **315** admissible + **153** `n/a` (every `n/a` cell carries an explicit mathematical justification)

## 2. *A Priori* `(Canonical Region × Observable × Modality)` Grid Summary

- **Total Enumerated Grid Cells:** 1014 (686 admissible, 328 `n/a`)
- **Lean-Certified Statuses (`atlas/graph.json`):** `proved-direct`=72, `disproved`=16, `formal-open`=0, `unexplored-open`=598
- **Unified Statuses (with untrusted prose overlay):** `proved-direct`=72, `disproved`=16, `formal-open`=0, `prose-open`=35, `unexplored-open`=563 (58 admissible cells carry active open frontiers)
- **Reconciled Open Inventory:** 9 Lean `OpenFrontier_*` (4 core-general + 5 task-instance), 4/4 open `atlas/theorems/` cards, 74/74 open `atlas/programme/claims.toml` targets

## 3. Per-Region Coverage Rollup

| Region | Setting Kind | `proved-direct` | `disproved` | `formal-open` | `prose-open` | `unexplored-open` | `n/a` | Active Open Cells |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `reg_iid_general` (IID Bounded Supervised Learning) | `fixed-sample` | 8 | 3 | 0 | 2 | 40 | 25 | 5 |
| `reg_iid_finite_class` (IID Finite-Class / Metric-Entropy Learning) | `fixed-sample` | 8 | 3 | 0 | 2 | 40 | 25 | 6 |
| `reg_arch_depth_hierarchy` (Piecewise-Affine & Deep Architecture Hierarchy) | `fixed-sample` | 7 | 2 | 0 | 6 | 38 | 25 | 9 |
| `reg_feature_learning` (Nonlinear Two-Layer Feature Learning (muP / SGD)) | `fixed-sample` | 6 | 0 | 0 | 4 | 43 | 25 | 7 |
| `reg_singular_slt` (Singular Learning & Deep Linear Plateaus) | `fixed-sample` | 3 | 0 | 0 | 2 | 48 | 25 | 5 |
| `reg_training_dynamics` (Smooth / Preconditioned Gradient Dynamics) | `fixed-sample` | 7 | 3 | 0 | 0 | 43 | 25 | 2 |
| `reg_sequence_icl` (Causal Attention & Sequence In-Context Learning) | `fixed-sample` | 0 | 0 | 0 | 8 | 45 | 25 | 8 |
| `reg_generative_models` (Generative & Latent-Variable Modeling) | `fixed-sample` | 5 | 1 | 0 | 4 | 43 | 25 | 6 |
| `reg_two_law_shift` (Distribution Shift, Coupled Stability & Bridge Transfer) | `two-law-shift` | 7 | 0 | 0 | 4 | 42 | 25 | 6 |
| `reg_multi_dist_dro` (Multi-Distribution & Group-Robust (DRO) Learning) | `multi-distribution` | 5 | 1 | 0 | 0 | 47 | 25 | 0 |
| `reg_stream_online` (Online Stream & Sequential Learning) | `stream` | 4 | 0 | 0 | 0 | 53 | 21 | 0 |
| `reg_adaptive_interactive` (Adaptive / Interactive Protocol Learning) | `adaptive` | 4 | 0 | 0 | 3 | 46 | 25 | 3 |
| `reg_minimax_game` (Minimax Saddle & Adversarial Training Objectives) | `minimax-game` | 8 | 3 | 0 | 0 | 35 | 32 | 1 |

## 4. Formal Lean `OpenFrontier_*` Declarations (All Registered Targets)

| Lean Declaration | Scope | Context | Claim Template |
|---|---|---|---|
| `OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_SoftmaxTransformer_JointAttentionGD` | `task_instance` (`modarith`) | `ctx_sota_architectures` | `opt_error` |
| `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_DeepNonlinearAdamWGrokking` | `task_instance` (`modarith`) | `ctx_relabelled_modadd` | `opt_error` |
| `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal` | `task_instance` (`modarith`) | `ctx_relabelled_modadd` | `bridge_blackbox` |
| `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task2_DeepNonlinearCompositionalGrokking` | `task_instance` (`modarith`) | `ctx_folded_modadd` | `opt_error` |
| `OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_Task2_TightWorExactRecoveryUpper` | `task_instance` (`modarith`) | `ctx_folded_modadd` | `sample_complexity` |
| `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization` | `core_general_dl` | `ctx_training_dynamics` | `gen_gap` |
| `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD` | `core_general_dl` | `ctx_feature_learning` | `sample_complexity` |
| `OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity` | `core_general_dl` | `ctx_feature_learning` | `sample_complexity` |
| `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower` | `core_general_dl` | `ctx_coupled_stability_robustness` | `transfer` |

## 5. Open `atlas/theorems/` Cards Mapped to Grid Cells

| Card ID | Quantity | Modality | Mapped Grid Cell | Status |
|---|---|---|---|---|
| `depth-separation-beyond-three` | `T2` | `lower` | `reg_arch_depth_hierarchy:approximation:lower` | `open` |
| `sgd-last-iterate-constant-dimension` | `T3` | `upper` | `reg_training_dynamics:optimization:upper` | `open` |
| `sgd-leap-complexity` | `T4` | `upper` | `reg_feature_learning:population-risk:upper` | `open` |
| `vc-piecewise-polynomial-depth` | `T4` | `upper` | `reg_iid_general:population-risk:upper` | `open` |
