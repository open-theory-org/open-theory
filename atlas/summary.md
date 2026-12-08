# OpenTheory Lean-Certified 3-Zoom Atlas Summary

- **Schema:** `atlas-v3` · **Certifier:** `tools/atlas_engine/CertifyAtlas.lean` · **Toolchain:** `leanprover/lean4:v4.35.0`
- **Axiom Policy:** strictly `{Classical.choice, Quot.sound, propext}` · **`sorryAx`:** `0` · **Legacy Imports:** `0`
- **Coverage:** `106` `Theorems/` modules (`5102` public declarations, `100%` grounded on `Objects`/`Assumptions`/`Problems`)
- **Frontier & Graph:** `129` Pareto frontiers (`189` curated / `549` discovered `TheoremFamily`s), `70` curated dominance edges (`13` strict / `336` discovered), `46` Bridge matrix cells, `11/14` sharp rate brackets, `11` zero-`sorry` `OpenClaim`s

## Problem Families (Zoom 2 Index)

| Family | Detail File | Pareto Frontiers | Dominance Edges (Max Depth) | Sharp / Total Brackets | Open Claims |
| :--- | :--- | ---: | ---: | ---: | ---: |
| **Identifiability** | `atlas/families/identifiability.json` | 2 | 5 (2) | 0 / 0 | 0 |
| **Approximation** | `atlas/families/approximation.json` | 12 | 15 (2) | 1 / 1 | 0 |
| **Landscape** | `atlas/families/landscape.json` | 5 | 1 (1) | 1 / 1 | 1 |
| **Optimization** | `atlas/families/optimization.json` | 20 | 7 (1) | 0 / 0 | 2 |
| **Representation** | `atlas/families/representation.json` | 10 | 4 (1) | 2 / 2 | 3 |
| **Generalization** | `atlas/families/generalization.json` | 33 | 16 (2) | 4 / 6 | 3 |
| **Robustness** | `atlas/families/robustness.json` | 8 | 3 (1) | 1 / 1 | 0 |
| **Limits** | `atlas/families/limits.json` | 13 | 6 (1) | 2 / 3 | 1 |
| **Bridge** | `atlas/families/bridge.json` | 26 | 13 (2) | 0 / 0 | 1 |

## Systematic Bridge Readiness by Axis

| Axis | White-Box | Black-Box Testable | Provably Untestable | Open Gap |
| :--- | ---: | ---: | ---: | ---: |
| `population` | 0 | 2 | 4 | 0 |
| `task` | 1 | 9 | 3 | 1 |
| `sampling` | 1 | 0 | 3 | 0 |
| `architecture` | 4 | 0 | 0 | 0 |
| `optimizer` | 2 | 0 | 2 | 0 |
| `objective` | 3 | 0 | 0 | 0 |
| `joint` | 7 | 3 | 0 | 1 |

## First-Class Zero-`sorry` Open Claims (Tier-A Non-Vacuity Verified)

| ID | Family | Scope | Lean Declaration | Summary |
| :--- | :--- | :--- | :--- | :--- |
| `oc.dl.continuous_multi_index_sgd` | `representation` | `core-general` | `OpenTheory.Theorems.Frontiers.OpenClaims.openClaim_continuousMultiIndex_jointMultiStepSGD` | Distribution-independent O(d (r m)^α / (ε² δ)) sample complexity for SmoothTwoLayerMLP learners recovering arbitrary bounded smooth r-index teachers on isotropic ℝ^d. |
| `oc.dl.non_contractive_deep_mlp` | `generalization` | `core-general` | `OpenTheory.Theorems.Frontiers.OpenClaims.openClaim_nonContractive_deepMLP_randomDesign_generalization` | Dimension-free O(L log(1/δ) / ε²) random-design generalization & unit-norm excess risk for depth-L (L ≥ 3) Zoo.deepMlp .relu without nonlinearRate < 1 or global PL. |
| `oc.dl.wasserstein1_reg_erm_minimax` | `limits` | `core-general` | `OpenTheory.Theorems.Frontiers.OpenClaims.openClaim_wasserstein1_stabilityTransfer_minimaxLower` | Non-atomic wd-regularized-ERM minimax tightness matching StabilityTransfer.trained_learner_wasserstein1_near_transfer on [0,1]-bounded L_z-Lipschitz losses. |
| `oc.ma.softmax_transformer_joint_gd` | `optimization` | `task-instance:ModArith` | `OpenTheory.Theorems.Instances.ModArith.ExpandedMaster.openClaim_softmaxTransformer_jointAttentionGD` | Joint weight-decayed GD across all 9 trainable matrices of a finite-temperature RoPE SoftmaxTransformer on Task 1 without freezing attention. |
| `oc.ma.task1_deep_adamw_grokking` | `optimization` | `task-instance:ModArith` | `OpenTheory.Theorems.Instances.ModArith.Master.openClaim_task1_deepNonlinearAdamWGrokking` | Two-phase memorization-to-generalization grokking transition for unrestricted depth-L (L ≥ 2) smooth SiLU MLPs trained with exact full-parameter AdamW on Task 1. |
| `oc.ma.task1_sharp_group_law_ltg` | `bridge` | `task-instance:ModArith` | `OpenTheory.Theorems.Instances.ModArith.Master.openClaim_task1_sharpConstGroupLawLocalToGlobal` | Dimension-independent O(1) (c = 64) LocalToGlobal stability constant for the π-invariant abelian group-law tester (sharpening proved p³). |
| `oc.ma.task2_deep_compositional_grokking` | `representation` | `task-instance:ModArith` | `OpenTheory.Theorems.Instances.ModArith.Master.openClaim_task2_deepNonlinearCompositionalGrokking` | Compositional grokking and emergent linearly-decodable latent ZMod-p sum circuit for unrestricted depth-L SiLU MLPs trained with AdamW on Task 2. |
| `oc.ma.task2_tight_wor_upper` | `generalization` | `task-instance:ModArith` | `OpenTheory.Theorems.Instances.ModArith.ExpandedMaster.openClaim_task2_tightWorExactRecoveryUpper` | Matching O((p² / q) log(p / (q δ))) WithoutReplacement exact-recovery upper bound for Task 2 closing the gap to the Ω((p² / q) log(p / q)) minimax lower bound. |
| `oc.slt.aoyagi_watanabe_rrr_rlct` | `landscape` | `core-general` | `OpenTheory.Theorems.Generalization.PlateauEndToEnd.openClaim_aoyagiWatanabe_rrrRLCT` | Aoyagi–Watanabe (2005) RLCT lower bound λ ≥ r(M + N - r)/2 + 1/2 for overparameterized reduced-rank regression (r < min(M, N, H)). |
| `oc.slt.watanabe_rrr_bayes_sep` | `generalization` | `core-general` | `OpenTheory.Theorems.Generalization.PlateauEndToEnd.openClaim_watanabe_rrrBayesSeparation` | Watanabe (2009) asymptotic Bayes predictive-mean KL risk separation exceeding the proved GD-plateau risk r(M + N - r)/2 by at least 1/2. |
| `oc.sp.pure_sparse_parity_sgd` | `representation` | `task-instance:SparseParity` | `OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.openClaim_unrestrictedRandomInitSGD_pureSparseParity` | Whether unrestricted joint empirical GD from S-blind permutation-invariant random initialization on poly(d)-width smooth 2-layer MLPs learns pure k-sparse parity (k ≥ 2) in O(d^(k-1) log(d/δ) / ε) samples, strictly beating the Ω(d^k) CSQ barrier. |
