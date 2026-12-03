# OpenTheory Deep-Learning Programme Coverage

*Deterministic untrusted projection linking `atlas/programme/{scope,claims}.toml` onto Lean-certified `atlas/graph.json`.*

## Summary

- **Profiles mapped to formal L3 contexts:** 11 / 11
- **Programme targets (`claims.toml`):** 76
  - `lean-certified-in-graph`: 14
  - `published-external`: 1
  - `conjecture`: 1
  - `open-programme-target`: 60

## Profile → Formal L3 Context Mapping

| Profile | Title | Formal Contexts in `graph.json` |
|---|---|---|
| `conv-residual` | Convolutional and residual networks | `ctx_training_dynamics`, `ctx_sota_architectures`, `ctx_setting_bridge_near` |
| `finite-mlp` | Finite-width nonlinear MLPs | `ctx_training_dynamics`, `ctx_depth_hierarchy`, `ctx_setting_iid`, `ctx_coupled_stability_robustness` |
| `latent-variable` | Latent-variable generative models | `ctx_generative_dro`, `ctx_l3_contexts` |
| `linear-plateau` | Deep linear matrix regression | `ctx_singular_slt`, `ctx_coupled_stability_robustness` |
| `online-neural` | Neural policies with interactive feedback | `ctx_expanded_assumptions`, `ctx_l3_contexts` |
| `pretrained-adaptation` | Pretrained neural networks and low-rank adaptation | `ctx_expanded_assumptions`, `ctx_l3_contexts` |
| `recurrent-state` | Recurrent and state-space sequence models | `ctx_sequence_icl`, `ctx_relabelled_modadd` |
| `score-diffusion` | Neural score and diffusion models | `ctx_generative_dro`, `ctx_l3_contexts` |
| `structured-tasks` | Structured synthetic learning problems | `ctx_relabelled_modadd`, `ctx_folded_modadd`, `ctx_feature_learning`, `ctx_setting_bridge_near` |
| `transformer-sequence` | Autoregressive attention and sequence models | `ctx_sequence_icl`, `ctx_training_dynamics`, `ctx_sota_architectures` |
| `wide-feature` | Width limits and feature learning | `ctx_feature_learning`, `ctx_training_dynamics` |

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
| `conv-shared-parameter-risk` | `conv-residual` | `risk` | `lean-certified-in-graph` | `native_cnn_uniform_deviation_tail`, `native_cnn_vs_mlp_sample_ratio`, `native_cnn_covering_lt_mlp` |
| `convolution-fan-in-forward-scale` | `conv-residual` | `initialization-scale` | `open-programme-target` | — |
| `convolution-shift-conditional-risk` | `conv-residual` | `shift-risk` | `open-programme-target` | — |
| `diffusion-step-budget` | `score-diffusion` | `compute-frontier` | `open-programme-target` | — |
| `finite-impulse-response-realization` | `recurrent-state` | `approximation` | `open-programme-target` | — |
| `frozen-tangent-endpoint` | `wide-feature` | `endpoint` | `open-programme-target` | — |
| `language-model-compute-allocation` | `transformer-sequence` | `compute-frontier` | `published-external` | — |
| `latent-elbo-posterior-gap` | `latent-variable` | `generation` | `lean-certified-in-graph` | `native_r5_elbo_exact_decomposition` |
| `latent-representation-hardness` | `latent-variable` | `risk-lower` | `open-programme-target` | — |
| `latent-symmetry-identifiability` | `latent-variable` | `recover-law` | `open-programme-target` | — |
| `latent-validation-risk` | `latent-variable` | `risk` | `open-programme-target` | — |
| `latent-variational-stationarity` | `latent-variable` | `training-rate` | `open-programme-target` | — |
| `linear-balanced-endpoint` | `linear-plateau` | `endpoint` | `open-programme-target` | — |
| `linear-early-versus-late` | `linear-plateau` | `comparison` | `open-programme-target` | — |
| `linear-flow-descent` | `linear-plateau` | `training-rate` | `open-programme-target` | — |
| `linear-head-policy-regret` | `online-neural` | `regret` | `open-programme-target` | — |
| `linear-low-rank-tail` | `linear-plateau` | `risk` | `open-programme-target` | — |
| `linear-plateau-risk-limit` | `linear-plateau` | `risk-limit` | `lean-certified-in-graph` | `nseq_plateau_gd_end_to_end`, `nseq_singular_exists_isRLCT` |
| `linear-rank-approximation` | `linear-plateau` | `approximation` | `open-programme-target` | — |
| `linear-stopping-rule` | `linear-plateau` | `endpoint` | `lean-certified-in-graph` | `nseq_plateau_stopping_rule` |
| `mlp-batch-variance` | `finite-mlp` | `comparison` | `open-programme-target` | — |
| `mlp-binned-calibration` | `finite-mlp` | `calibration` | `open-programme-target` | — |
| `mlp-coupled-sgd-stability` | `finite-mlp` | `dataset-stability` | `open-programme-target` | — |
| `mlp-covariate-shift-bound` | `finite-mlp` | `shift-risk` | `open-programme-target` | — |
| `mlp-depth-beyond-three` | `finite-mlp` | `separation` | `open-programme-target` | — |
| `mlp-depth-separation` | `finite-mlp` | `separation` | `lean-certified-in-graph` | `native_r4_telgarsky_shallow_sep`, `native_r4_telgarsky_deep_sep`, `native_r4_telgarsky_grammar_mlp_lb` |
| `mlp-finite-class-risk` | `finite-mlp` | `risk` | `lean-certified-in-graph` | `nseq_uniformDeviation_le`, `native_trajGen_contractive_tail`, `native_finiteLearning_select_tail` |
| `mlp-growing-class-uniform-gap` | `finite-mlp` | `sample-scaling` | `open-programme-target` | — |
| `mlp-heldout-law` | `finite-mlp` | `heldout-law` | `lean-certified-in-graph` | `nseq_universal_heldout_errors`, `nseq_heldOut_sound_setting`, `native_bridgeDemo_realWorld_heldout` |
| `mlp-label-margin-certificate` | `finite-mlp` | `robustness` | `open-programme-target` | — |
| `mlp-minimax-finite-family` | `finite-mlp` | `risk-lower` | `open-programme-target` | — |
| `mlp-pl-rate` | `finite-mlp` | `training-rate` | `lean-certified-in-graph` | `native_jointPL_global_geometric_conv`, `native_jointPL_two_layer_pl`, `native_localSharpness_pl_geometric`, `native_precond_pl_geometric` |
| `mlp-universal-approximation` | `finite-mlp` | `approximation` | `open-programme-target` | — |
| `mu-feature-motion` | `wide-feature` | `feature-learning` | `lean-certified-in-graph` | `native_featureStep_fl_ge`, `native_r2_cont_mup_alignment_prob` |
| `parity-local-test` | `structured-tasks` | `structure-test` | `lean-certified-in-graph` | `native_bridge_locate_linearity`, `native_bridge_linearity_localToGlobal` |
| `policy-evaluation-sample-budget` | `online-neural` | `compute-frontier` | `open-programme-target` | — |
| `policy-feature-approximation-loss` | `online-neural` | `comparison` | `open-programme-target` | — |
| `recurrent-fading-memory` | `recurrent-state` | `horizon` | `open-programme-target` | — |
| `recurrent-frozen-head-convergence` | `recurrent-state` | `training-rate` | `open-programme-target` | — |
| `recurrent-heldout-mse` | `recurrent-state` | `risk` | `open-programme-target` | — |
| `recurrent-input-stability` | `recurrent-state` | `robustness` | `open-programme-target` | — |
| `residual-composition-robustness` | `conv-residual` | `robustness` | `lean-certified-in-graph` | `native_deepResidual_depth_indep_exp`, `native_resnet_step_contraction`, `native_resnet_rep_contraction` |
| `reverse-kernel-error-budget` | `score-diffusion` | `generation` | `open-programme-target` | — |
| `score-determines-positive-density` | `score-diffusion` | `recover-law` | `open-programme-target` | — |
| `score-head-normal-equations` | `score-diffusion` | `training-rate` | `open-programme-target` | — |
| `sequence-likelihood-shift` | `transformer-sequence` | `shift-risk` | `open-programme-target` | — |
| `sequence-log-risk` | `transformer-sequence` | `risk` | `open-programme-target` | — |
| `sequence-next-token-calibration` | `transformer-sequence` | `calibration` | `open-programme-target` | — |
| `state-space-operation-bound` | `recurrent-state` | `compute-frontier` | `open-programme-target` | — |
| `structured-heldout-law` | `structured-tasks` | `heldout-law` | `lean-certified-in-graph` | `nseq_universal_heldout_errors`, `nseq_heldOut_sound_setting`, `native_bridgeDemo_realWorld_heldout` |
| `structured-iid-identifies` | `structured-tasks` | `recover-law` | `lean-certified-in-graph` | `nseq_identifiable_law`, `native_instParity_junta`, `native_instModAdd_groupLaw` |
| `structured-orthogonal-head-descent` | `structured-tasks` | `training-rate` | `open-programme-target` | — |
| `structured-parity-realization` | `structured-tasks` | `approximation` | `open-programme-target` | — |
| `structured-parity-risk` | `structured-tasks` | `risk` | `lean-certified-in-graph` | `native_r2_staircase_sample_complexity`, `native_bridgeDemo_sparseParity_chain` |
| `structured-parity-small-sample-limit` | `structured-tasks` | `risk-lower` | `open-programme-target` | — |
| `tangent-trajectory-width-limit` | `wide-feature` | `width-limit` | `open-programme-target` | — |
| `transformer-frozen-head-convergence` | `transformer-sequence` | `training-rate` | `open-programme-target` | — |
| `truncated-context-obstruction` | `transformer-sequence` | `separation` | `open-programme-target` | — |
| `uniform-tangent-conditioning-rate` | `wide-feature` | `training-rate` | `open-programme-target` | — |
| `wide-linearization-risk-transfer` | `wide-feature` | `risk` | `open-programme-target` | — |
| `wide-readout-initial-scale` | `wide-feature` | `initialization-scale` | `open-programme-target` | — |
| `width-one-step-matched-comparison` | `wide-feature` | `comparison` | `open-programme-target` | — |
