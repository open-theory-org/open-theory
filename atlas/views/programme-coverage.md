# OpenTheory Deep-Learning Programme Coverage

*Deterministic untrusted projection linking `atlas/programme/{scope,claims}.toml` onto Lean-certified `atlas/graph.json`.*

## Summary

- **Profiles mapped to formal L3 contexts:** 11 / 11
- **Programme targets (`claims.toml`):** 76
  - `lean-certified-in-graph`: 2
  - `published-external`: 5
  - `conjecture`: 1
  - `open-programme-target`: 68

## Profile → Formal L3 Context Mapping

| Profile | Title | Formal Contexts in `graph.json` |
|---|---|---|
| `conv-residual` | Convolutional and residual networks | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_feature_learning`, `ctx_sequence_icl`, `ctx_setting_bridge_near`, `ctx_setting_iid`, `ctx_training_dynamics` |
| `finite-mlp` | Finite-width nonlinear MLPs | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_feature_learning`, `ctx_sequence_icl`, `ctx_setting_bridge_near`, `ctx_setting_iid`, `ctx_training_dynamics` |
| `latent-variable` | Latent-variable generative models | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_expanded_assumptions`, `ctx_feature_learning`, `ctx_generative_dro`, `ctx_l3_contexts`, `ctx_sequence_icl`, `ctx_setting_iid`, `ctx_training_dynamics` |
| `linear-plateau` | Deep linear matrix regression | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_feature_learning`, `ctx_sequence_icl`, `ctx_singular_slt`, `ctx_training_dynamics` |
| `online-neural` | Neural policies with interactive feedback | `ctx_depth_hierarchy`, `ctx_expanded_assumptions`, `ctx_generative_dro`, `ctx_l3_contexts`, `ctx_sequence_icl` |
| `pretrained-adaptation` | Pretrained neural networks and low-rank adaptation | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_expanded_assumptions`, `ctx_feature_learning`, `ctx_generative_dro`, `ctx_l3_contexts`, `ctx_sequence_icl`, `ctx_setting_iid`, `ctx_training_dynamics` |
| `recurrent-state` | Recurrent and state-space sequence models | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_feature_learning`, `ctx_sequence_icl`, `ctx_training_dynamics` |
| `score-diffusion` | Neural score and diffusion models | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_expanded_assumptions`, `ctx_feature_learning`, `ctx_generative_dro`, `ctx_l3_contexts`, `ctx_sequence_icl`, `ctx_training_dynamics` |
| `structured-tasks` | Structured synthetic learning problems | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_feature_learning`, `ctx_folded_modadd`, `ctx_instance_foldedmodularaddition`, `ctx_instance_parity`, `ctx_instance_relabelledmodularaddition`, `ctx_relabelled_modadd`, `ctx_sequence_icl`, `ctx_setting_bridge_near`, `ctx_setting_iid`, `ctx_sota_architectures`, `ctx_training_dynamics` |
| `transformer-sequence` | Autoregressive attention and sequence models | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_feature_learning`, `ctx_sequence_icl`, `ctx_setting_bridge_near`, `ctx_training_dynamics` |
| `wide-feature` | Width limits and feature learning | `ctx_coupled_stability_robustness`, `ctx_depth_hierarchy`, `ctx_feature_learning`, `ctx_sequence_icl`, `ctx_training_dynamics` |

## Target Coverage Matrix

| Target | Profile | Form | Unified Status | Certified Sequents |
|---|---|---|---|---|
| `adapter-best-rank-approximation` | `pretrained-adaptation` | `approximation` | `open-programme-target` | — |
| `adapter-frozen-feature-risk` | `pretrained-adaptation` | `risk` | `open-programme-target` | — |
| `adapter-inference-operation-count` | `pretrained-adaptation` | `compute-frontier` | `open-programme-target` | — |
| `adapter-stationarity-certificate` | `pretrained-adaptation` | `training-rate` | `open-programme-target` | — |
| `adapter-zero-factor-comparison` | `pretrained-adaptation` | `comparison` | `open-programme-target` | — |
| `attention-ablation-output-change` | `transformer-sequence` | `internal-intervention` | `open-programme-target` | — |
| `autoregressive-rollout-tv` | `transformer-sequence` | `horizon` | `open-programme-target` | — |
| `bounded-attention-stability` | `transformer-sequence` | `robustness` | `open-programme-target` | — |
| `causal-prefix-realization` | `transformer-sequence` | `approximation` | `conjecture` | — |
| `conditional-context-value` | `transformer-sequence` | `comparison` | `open-programme-target` | — |
| `conv-frozen-feature-rate` | `conv-residual` | `training-rate` | `open-programme-target` | — |
| `conv-gd-replacement-stability` | `conv-residual` | `dataset-stability` | `open-programme-target` | — |
| `conv-invariant-linear-realization` | `conv-residual` | `approximation` | `open-programme-target` | — |
| `conv-receptive-field-budget` | `conv-residual` | `compute-frontier` | `open-programme-target` | — |
| `conv-shared-parameter-risk` | `conv-residual` | `risk` | `open-programme-target` | — |
| `convolution-fan-in-forward-scale` | `conv-residual` | `initialization-scale` | `open-programme-target` | — |
| `convolution-shift-conditional-risk` | `conv-residual` | `shift-risk` | `open-programme-target` | — |
| `diffusion-step-budget` | `score-diffusion` | `compute-frontier` | `open-programme-target` | — |
| `finite-impulse-response-realization` | `recurrent-state` | `approximation` | `open-programme-target` | — |
| `frozen-tangent-endpoint` | `wide-feature` | `endpoint` | `open-programme-target` | — |
| `language-model-compute-allocation` | `transformer-sequence` | `compute-frontier` | `published-external` | — |
| `latent-elbo-posterior-gap` | `latent-variable` | `generation` | `published-external` | — |
| `latent-representation-hardness` | `latent-variable` | `risk-lower` | `open-programme-target` | — |
| `latent-symmetry-identifiability` | `latent-variable` | `recover-law` | `open-programme-target` | — |
| `latent-validation-risk` | `latent-variable` | `risk` | `open-programme-target` | — |
| `latent-variational-stationarity` | `latent-variable` | `training-rate` | `open-programme-target` | — |
| `linear-balanced-endpoint` | `linear-plateau` | `endpoint` | `open-programme-target` | — |
| `linear-early-versus-late` | `linear-plateau` | `comparison` | `open-programme-target` | — |
| `linear-flow-descent` | `linear-plateau` | `training-rate` | `open-programme-target` | — |
| `linear-head-policy-regret` | `online-neural` | `regret` | `open-programme-target` | — |
| `linear-low-rank-tail` | `linear-plateau` | `risk` | `open-programme-target` | — |
| `linear-plateau-risk-limit` | `linear-plateau` | `risk-limit` | `lean-certified-in-graph` | `seq:OpenTheory_Plateau_good_event` |
| `linear-rank-approximation` | `linear-plateau` | `approximation` | `open-programme-target` | — |
| `linear-stopping-rule` | `linear-plateau` | `endpoint` | `open-programme-target` | — |
| `mlp-batch-variance` | `finite-mlp` | `comparison` | `open-programme-target` | — |
| `mlp-binned-calibration` | `finite-mlp` | `calibration` | `open-programme-target` | — |
| `mlp-coupled-sgd-stability` | `finite-mlp` | `dataset-stability` | `open-programme-target` | — |
| `mlp-covariate-shift-bound` | `finite-mlp` | `shift-risk` | `open-programme-target` | — |
| `mlp-depth-beyond-three` | `finite-mlp` | `separation` | `open-programme-target` | — |
| `mlp-depth-separation` | `finite-mlp` | `separation` | `published-external` | — |
| `mlp-finite-class-risk` | `finite-mlp` | `risk` | `open-programme-target` | — |
| `mlp-growing-class-uniform-gap` | `finite-mlp` | `sample-scaling` | `open-programme-target` | — |
| `mlp-heldout-law` | `finite-mlp` | `heldout-law` | `open-programme-target` | — |
| `mlp-label-margin-certificate` | `finite-mlp` | `robustness` | `open-programme-target` | — |
| `mlp-minimax-finite-family` | `finite-mlp` | `risk-lower` | `published-external` | — |
| `mlp-pl-rate` | `finite-mlp` | `training-rate` | `open-programme-target` | — |
| `mlp-universal-approximation` | `finite-mlp` | `approximation` | `published-external` | — |
| `mu-feature-motion` | `wide-feature` | `feature-learning` | `open-programme-target` | — |
| `parity-local-test` | `structured-tasks` | `structure-test` | `open-programme-target` | — |
| `policy-evaluation-sample-budget` | `online-neural` | `compute-frontier` | `open-programme-target` | — |
| `policy-feature-approximation-loss` | `online-neural` | `comparison` | `open-programme-target` | — |
| `recurrent-fading-memory` | `recurrent-state` | `horizon` | `open-programme-target` | — |
| `recurrent-frozen-head-convergence` | `recurrent-state` | `training-rate` | `open-programme-target` | — |
| `recurrent-heldout-mse` | `recurrent-state` | `risk` | `open-programme-target` | — |
| `recurrent-input-stability` | `recurrent-state` | `robustness` | `open-programme-target` | — |
| `residual-composition-robustness` | `conv-residual` | `robustness` | `open-programme-target` | — |
| `reverse-kernel-error-budget` | `score-diffusion` | `generation` | `open-programme-target` | — |
| `score-determines-positive-density` | `score-diffusion` | `recover-law` | `open-programme-target` | — |
| `score-head-normal-equations` | `score-diffusion` | `training-rate` | `open-programme-target` | — |
| `sequence-likelihood-shift` | `transformer-sequence` | `shift-risk` | `open-programme-target` | — |
| `sequence-log-risk` | `transformer-sequence` | `risk` | `open-programme-target` | — |
| `sequence-next-token-calibration` | `transformer-sequence` | `calibration` | `open-programme-target` | — |
| `state-space-operation-bound` | `recurrent-state` | `compute-frontier` | `open-programme-target` | — |
| `structured-heldout-law` | `structured-tasks` | `heldout-law` | `open-programme-target` | — |
| `structured-iid-identifies` | `structured-tasks` | `recover-law` | `lean-certified-in-graph` | `seq:OpenTheory_Regions_law_eq_of_sampling_eq` |
| `structured-orthogonal-head-descent` | `structured-tasks` | `training-rate` | `open-programme-target` | — |
| `structured-parity-realization` | `structured-tasks` | `approximation` | `open-programme-target` | — |
| `structured-parity-risk` | `structured-tasks` | `risk` | `open-programme-target` | — |
| `structured-parity-small-sample-limit` | `structured-tasks` | `risk-lower` | `open-programme-target` | — |
| `tangent-trajectory-width-limit` | `wide-feature` | `width-limit` | `open-programme-target` | — |
| `transformer-frozen-head-convergence` | `transformer-sequence` | `training-rate` | `open-programme-target` | — |
| `truncated-context-obstruction` | `transformer-sequence` | `separation` | `open-programme-target` | — |
| `uniform-tangent-conditioning-rate` | `wide-feature` | `training-rate` | `open-programme-target` | — |
| `wide-linearization-risk-transfer` | `wide-feature` | `risk` | `open-programme-target` | — |
| `wide-readout-initial-scale` | `wide-feature` | `initialization-scale` | `open-programme-target` | — |
| `width-one-step-matched-comparison` | `wide-feature` | `comparison` | `open-programme-target` | — |
