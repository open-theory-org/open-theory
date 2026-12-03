# OpenTheory 3-View Audit Lens (Audit Toggle: ON)

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

## 1. CertifyGraph Provenance & Axiom Audit

- **Certifier Tool:** `tools/generative/CertifyGraph.lean` (`certified_by_lean=True`)
- **Kernel Modes:** reflective=`env.addDeclCore + Eq.refl true`, direct=`env.addDeclCore typed wrapper + MetaM Expr extraction & alignment`, native-compose=`MetaM multi-premise DAG abstractMVars + env.addDeclCore`
- **Audit Toggle Split:** 763 `substantive` leaves + 10 `audit`-only leaves = 773 total sequents (10 `inherited-true` collapsed in default frontier view)
- **Allowed Axioms:** `Classical.choice`, `Quot.sound`, `propext`
- **Observed Axioms:** `Classical.choice` (1547), `Quot.sound` (1548), `propext` (1552) (zero-axiom items: 0)
- **Unauthorized Axioms:** **NONE (0)**
- **Proof Kind Counts:** `direct-lean`=621, `formal-countermodel`=77, `native-composed`=53, `none`=11, `reflective-deriv`=11

## 2. `tier1-logical` Helpers

| Sequent ID | Context | Status | Statement | Lean Declaration | Axioms |
|---|---|---|---|---|---|
| `native_folded_ge17_implies_ge5` | `ctx_folded_modadd` | `proved-nonvacuous` | 17 ≤ k ⊢ 5 ≤ k | `OpenTheory.Specs.Generative.folded_ge17_implies_ge5` | `Classical.choice, Quot.sound, propext` |
| `native_folded_ge5_implies_ge2` | `ctx_folded_modadd` | `proved-nonvacuous` | 5 ≤ k ⊢ 2 ≤ k | `OpenTheory.Specs.Generative.folded_ge5_implies_ge2` | `Classical.choice, Quot.sound, propext` |
| `native_ge17_implies_ge5` | `ctx_relabelled_modadd` | `proved-nonvacuous` | 17 ≤ k ⊢ 5 ≤ k | `OpenTheory.Specs.Generative.ge17_implies_ge5` | `Classical.choice, Quot.sound, propext` |
| `native_ge1_implies_pos` | `ctx_setting_wellposed` | `proved-nonvacuous` | 1 ≤ k ⊢ 0 < k | `OpenTheory.Specs.Generative.ge1_implies_pos` | `Classical.choice, Quot.sound, propext` |
| `native_ge2_implies_ge1` | `ctx_relabelled_modadd` | `proved-nonvacuous` | 2 ≤ k ⊢ 1 ≤ k | `OpenTheory.Specs.Generative.ge2_implies_ge1` | `Classical.choice, Quot.sound, propext` |
| `native_ge5_implies_ge2` | `ctx_relabelled_modadd` | `proved-nonvacuous` | 5 ≤ k ⊢ 2 ≤ k | `OpenTheory.Specs.Generative.ge5_implies_ge2` | `Classical.choice, Quot.sound, propext` |
| `native_pos_real_implies_nonneg` | `ctx_setting_wellposed` | `proved-nonvacuous` | 0 < r ⊢ 0 ≤ r | `OpenTheory.Specs.Generative.pos_real_implies_nonneg` | `Classical.choice, Quot.sound, propext` |
| `native_prime_implies_ge2` | `ctx_relabelled_modadd` | `proved-nonvacuous` | Nat.Prime k ⊢ 2 ≤ k | `OpenTheory.Specs.Generative.prime_implies_ge2` | `Classical.choice, Quot.sound, propext` |
| `seq_vacuous_bot` | `ctx_full` | `proved-vacuous` | ⊥ ⊢ ContinuousXZ(compXYZ(g, f)) | `OpenTheory.Generative.valid_vacuousBot` | `Classical.choice, Quot.sound, propext` |
| `seq_vacuous_imp_contra` | `ctx_full` | `proved-antecedent-vacuous` | ∅ ⊢ ((LipschitzXY(L₁, f) ∧ ¬(LipschitzXY(L₁, f))) → Continu… | `OpenTheory.Generative.valid_vacuousImp` | `Classical.choice, Quot.sound, propext` |

## 3. Vacuity & Hereditary Non-Vacuity Checks

| Sequent ID | Context | Status | Vacuity / Inconsistency Certificate | Axioms |
|---|---|---|---|---|
| `seq_vacuous_bot` | `ctx_full` | `proved-vacuous` | `OpenTheory.Generative.inconsistent_bot` | `Classical.choice, Quot.sound, propext` |
| `seq_vacuous_imp_contra` | `ctx_full` | `proved-antecedent-vacuous` | `OpenTheory.Generative.not_nonVacuous_vacuousImp` | `Classical.choice, Quot.sound, propext` |

## 4. Drop-One Minimality Countermodels

| Countermodel Sequent | Context | Backs Minimal Theorem(s) | Lean Countermodel | Axioms |
|---|---|---|---|---|
| `nseq_disproved_adamW_eq_adam_drop_wd_zero` | `ctx_l3_contexts` | `nseq_adamW_zero_wd_eq_adam` | `OpenTheory.Generative.MinimalityCountermodels.cm_adamW_eq_adam_drop_wd_zero` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_arch_drop_width_ge_p` | `ctx_relabelled_modadd` | *(floor boundary)* | `OpenTheory.Generative.ModArithWitnesses.countermodel_arch_drop_width_ge_p` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_bayesRisk_drop_zeroOne` | `ctx_setting_iid` | `nseq_bayesRisk_le_zero` | `OpenTheory.Generative.MinimalityCountermodels.cm_bayesRisk_drop_zeroOne` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_bochner_junk_drop_wellposed` | `ctx_setting_iid` | `nseq_ennRisk_eq_ofReal_risk` | `OpenTheory.Generative.bochner_zero_junk_vs_ennRisk_top` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_bounded01_nonneg_drop_bounded01` | `ctx_setting_iid` | `nseq_bounded01_nonneg` | `OpenTheory.Generative.MinimalityCountermodels.cm_bounded01_nonneg_drop_bounded01` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_bridgeProp_wb_costVector_drop_chk` | `ctx_setting_bridge_near` | `native_bridgeProp_wb_costVector` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_costVector_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_bridgeProp_wb_finiteClass_drop_chk` | `ctx_setting_bridge_near` | `native_bridgeProp_wb_finiteClass` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_finiteClass_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_bridgeProp_wb_precond_drop_chk` | `ctx_setting_bridge_near` | `native_bridgeProp_wb_precond` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_precond_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_bridgeProp_wb_trajectoryBall_drop_chk` | `ctx_setting_bridge_near` | `native_bridgeProp_wb_trajectoryBall` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_trajectoryBall_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_bridge_bounded01_finite_wb_drop_chk` | `ctx_setting_bridge_near` | `native_bridge_bounded01_finite_whitebox` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridge_bounded01_finite_whitebox_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_circularConv_arbitrary_relabel` | `ctx_sota_architectures` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_known_group_circularConv` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_circularConv_relabel_drop_ge4` | `ctx_sota_architectures` | `nseq_sota_circularConv_cannot_relabel` | `OpenTheory.Generative.MinimalityCountermodels.cm_circularConv_relabel_drop_ge4` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_cnn_drop_locality` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_cnn_separation_drop_locality` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_cnn_sample_ratio_drop_C_axis_gt_one` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.MinimalityCountermodels.cm_cnn_sample_ratio_drop_C_axis_gt_one` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_cnn_sample_ratio_drop_c_pos` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.MinimalityCountermodels.cm_cnn_sample_ratio_drop_c_pos` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_covering_drop_bounded01` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_covering_drop_bounded01` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_degree_kernel_parity_drop_deg_lt` | `ctx_feature_learning` | `native_r2_degree_lt_kernel_parity_lb` | `OpenTheory.Generative.MinimalityCountermodels.cm_degree_kernel_parity_drop_deg_lt` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_descent_drop_safe_step` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_descent_drop_safe_step` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_certified_robust_radius` | `ctx_coupled_stability_robustness` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_certified_robust_radius` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_iid_blockCorrelated` | `ctx_expanded_assumptions` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_iid_blockCorrelated` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_lr_stability_bound` | `ctx_coupled_stability_robustness` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_lr_stability_bound` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_pretrained_backbone_task2` | `ctx_expanded_assumptions` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_pretrained_backbone_task2` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_supercritical_scaling` | `ctx_expanded_assumptions` | `nseq_scaling_supercritical_tendsto_zero` | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_supercritical_scaling` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_symLabelNoise_lt_one` | `ctx_expanded_assumptions` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_symLabelNoise_lt_one` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_task2_contamination_lt_4q` | `ctx_folded_modadd` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_task2_contamination_lt_4q_div_psq` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_weight_decay_positive` | `ctx_coupled_stability_robustness` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_weight_decay_positive` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_ennRisk_drop_nonneg` | `ctx_setting_iid` | `nseq_ennRisk_eq_ofReal_risk` | `OpenTheory.Generative.MinimalityCountermodels.cm_ennRisk_drop_nonneg` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_folded_aperiodic_drop_not_dvd` | `ctx_folded_modadd` | `nseq_folded_aperiodic` | `OpenTheory.Generative.MinimalityCountermodels.cm_folded_aperiodic_drop_not_dvd` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_folded_groupLaw_rejects_drop_q_lt_p` | `ctx_setting_bridge_near` | `nseq_folded_groupLawTester_rejects` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_folded_groupLawTester_rejects_drop_q_lt_p` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_folded_not_isAddHom_drop_q_lt_p` | `ctx_folded_modadd` | *(floor boundary)* | `OpenTheory.Generative.MinimalityCountermodels.cm_folded_not_isAddHom_drop_q_lt_p` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_gen_drop_iid` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.disproved_gen_drop_iid` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_grammar_mlp_posHom_drop_bias2` | `ctx_l3_contexts` | `native_grammar_mlp_posHom` | `OpenTheory.Generative.MinimalityCountermodels.cm_grammar_mlp_posHom_drop_bias2` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_grammar_mlp_posHom_drop_bias_zero` | `ctx_l3_contexts` | `native_grammar_mlp_posHom` | `OpenTheory.Generative.MinimalityCountermodels.cm_grammar_mlp_posHom_drop_bias_zero` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_guarded_contaminated_prob_drop_guard` | `ctx_l3_contexts` | `nseq_guarded_contaminated_prob` | `OpenTheory.Generative.MinimalityCountermodels.cm_guarded_contaminated_prob_drop_guard` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_hoeffding_drop_bounded01` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.disproved_hoeffding_drop_bounded01` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_iclPopMSE_gaussian_drop_kurtosis` | `ctx_sequence_icl` | `native_r3_iclPopMSE_gaussian_min` | `OpenTheory.Generative.MinimalityCountermodels.cm_iclPopMSE_gaussian_drop_kurtosis` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_identifiability_drop_fullSupport` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.disproved_identifiability_drop_fullSupport` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_identifiable_law_drop_n_pos` | `ctx_setting_iid` | `nseq_identifiable_law` | `OpenTheory.Generative.MinimalityCountermodels.cm_identifiable_law_drop_n_pos` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_identifiable_population_drop_n_pos` | `ctx_setting_iid` | `nseq_identifiable_population` | `OpenTheory.Generative.MinimalityCountermodels.cm_identifiable_population_drop_n_pos` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_identifiable_task_uniform_drop_n_pos` | `ctx_setting_iid` | `nseq_identifiable_task_of_uniform` | `OpenTheory.Generative.MinimalityCountermodels.cm_identifiable_task_uniform_drop_n_pos` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_law_prob_drop_markov` | `ctx_setting_wellposed` | `nseq_isProbabilityMeasure_law` | `OpenTheory.Generative.MinimalityCountermodels.cm_law_prob_drop_markov` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_law_prob_drop_pop_prob` | `ctx_setting_wellposed` | `nseq_isProbabilityMeasure_law` | `OpenTheory.Generative.MinimalityCountermodels.cm_law_prob_drop_pop_prob` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_lipschitz_continuous_drop_lip` | `ctx_setting_wellposed` | `native_lipschitz_implies_continuous` | `OpenTheory.Generative.MinimalityCountermodels.cm_lipschitz_continuous_drop_lip` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_localSharpness_descent_drop_quad` | `ctx_training_dynamics` | `native_localSharpness_descent` | `OpenTheory.Generative.MinimalityCountermodels.cm_localSharpness_descent_drop_quad` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_mlpContractive_drop_rate` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_mlpContractive_drop_rate_lt_one` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_multiDist_erm_vs_dro_drop_ge2` | `ctx_generative_dro` | `native_r5_multiDist_erm_vs_dro_sep` | `OpenTheory.Generative.MinimalityCountermodels.cm_multiDist_erm_vs_dro_drop_ge2` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_mvPolynomial_parity_drop_deg_lt` | `ctx_feature_learning` | `native_r2_mvPolynomial_lt_parity_lb` | `OpenTheory.Generative.MinimalityCountermodels.cm_mvPolynomial_parity_drop_deg_lt` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_not_identifiable_task_drop_uniform` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.not_identifiable_task_drop_uniform` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_opNorm_subGaussian_mono_drop_le` | `ctx_training_dynamics` | `native_opNorm_subGaussian_mono` | `OpenTheory.Generative.MinimalityCountermodels.cm_opNorm_subGaussian_mono_drop_le` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_opNorm_subGaussian_mono_drop_nonneg` | `ctx_training_dynamics` | `native_opNorm_subGaussian_mono` | `OpenTheory.Generative.MinimalityCountermodels.cm_opNorm_subGaussian_mono_drop_nonneg` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_pinsker_drop_prob_left` | `ctx_info_theory` | `nseq_pinsker_ineq` | `OpenTheory.Generative.MinimalityCountermodels.cm_pinsker_drop_prob_left` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_pinsker_drop_prob_right` | `ctx_info_theory` | `nseq_pinsker_ineq` | `OpenTheory.Generative.MinimalityCountermodels.cm_pinsker_drop_prob_right` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_precond_anisotropic_drop_quad` | `ctx_training_dynamics` | `native_precond_anisotropic_descent` | `OpenTheory.Generative.MinimalityCountermodels.cm_precond_anisotropic_drop_quad` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_precond_pl_drop_pl` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_preconditioned_pl_drop_pl` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_precond_signGD_beats_sgd_drop_ratio` | `ctx_training_dynamics` | `native_precond_signGD_beats_sgd` | `OpenTheory.Generative.MinimalityCountermodels.cm_precond_signGD_beats_sgd_drop_ratio` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_relabel_blr_fails_drop_ge2` | `ctx_setting_bridge_near` | `nseq_relabel_blr_fails` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_relabel_blr_fails_drop_ge2` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_relabel_not_identifiable_perm_drop_ge3` | `ctx_relabelled_modadd` | `nseq_relabel_not_identifiable_perm` | `OpenTheory.Generative.MinimalityCountermodels.cm_relabel_not_identifiable_perm_drop_ge3` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_risk_le_one_drop_prob` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.disproved_risk_le_one_drop_prob` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_softmaxCE_margin_drop_lt_log2` | `ctx_coupled_stability_robustness` | `native_softmaxCE_controls_margin` | `OpenTheory.Generative.MinimalityCountermodels.cm_softmaxCE_margin_drop_lt_log2` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_spectralBias_drop_gap` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_spectralBias_drop_gap_pos` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_statBridge_excessRisk_drop_dev` | `ctx_setting_iid` | `native_statBridge_excessRisk` | `OpenTheory.Generative.MinimalityCountermodels.cm_statBridge_excessRisk_drop_dev` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_statBridge_excessRisk_drop_erm` | `ctx_setting_iid` | `native_statBridge_excessRisk` | `OpenTheory.Generative.MinimalityCountermodels.cm_statBridge_excessRisk_drop_erm` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task1_drop_contamination_small` | `ctx_relabelled_modadd` | *(floor boundary)* | `OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_contamination_small` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task1_drop_oneHot` | `ctx_relabelled_modadd` | `nseq_relabel_all_four_optimizers_gauge` | `OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_oneHot` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task1_drop_withoutReplacement_le_card` | `ctx_l3_contexts` | *(floor boundary)* | `OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_withoutReplacement_le_card` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task2_drop_coprime` | `ctx_folded_modadd` | *(floor boundary)* | `OpenTheory.Generative.ModArithWitnesses.countermodel_task2_drop_coprime` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task2_drop_q_lt_p` | `ctx_folded_modadd` | `nseq_folded_not_left_cancel` | `OpenTheory.Generative.ModArithWitnesses.countermodel_task2_drop_q_lt_p` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_twoLayerAttn_causal_drop_lt` | `ctx_sequence_icl` | `native_r3_twoLayerAttn_strictly_causal` | `OpenTheory.Generative.MinimalityCountermodels.cm_twoLayerAttn_causal_drop_lt` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_zeroBayes_drop_deterministic` | `ctx_setting_iid` | `nseq_bayesRisk_le_zero` | `OpenTheory.Generative.disproved_zeroBayes_drop_deterministic` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_zeroOne_bounded01_drop_zeroOne` | `ctx_setting_iid` | `nseq_zeroOne_bounded01` | `OpenTheory.Generative.MinimalityCountermodels.cm_zeroOne_bounded01_drop_zeroOne` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cont_imp_lip` | `ctx_full` | *(floor boundary)* | `OpenTheory.Generative.disproved_contF_imp_lipF` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cost_comp_drop_f` | `ctx_full` | `seq_cost_comp` | `OpenTheory.Generative.disproved_costComp_drop_f` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cost_comp_drop_g` | `ctx_full` | `seq_cost_comp` | `OpenTheory.Generative.disproved_costComp_drop_g` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_lip_comp_drop_f` | `ctx_full` | `seq_lip_comp` | `OpenTheory.Generative.disproved_lipComp_drop_f` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_lip_comp_drop_g` | `ctx_full` | `seq_lip_comp` | `OpenTheory.Generative.disproved_lipComp_drop_g` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_prob_union_drop_e1` | `ctx_full` | `seq_prob_union` | `OpenTheory.Generative.disproved_probUnion_drop_e1` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_prob_union_drop_e2` | `ctx_full` | `seq_prob_union` | `OpenTheory.Generative.disproved_probUnion_drop_e2` | `Classical.choice, Quot.sound, propext` |

## 5. Isolation & Exact-Enumeration Kernel Certificates

- **Isolation Theorems:** 10
- **Enumeration & Soundness Theorems:** 12

## 6. Honest Scope Separation (General Core DL/SLT vs. M3 Modular-Arithmetic Lab vs. M1 Frozen Logic)

| Scope Bucket | Total Sequents | `proved-nonvacuous` | `native-composed` | `disproved` | `proved_subset_minimal` |
|---|---:|---:|---:|---:|---:|
| Core General DL / SLT (`Setting`, `Contexts`, `Bridge`, `Dynamics`, `Learning`) | 597 | 533 | 50 | 59 | 32 |
| M3 Modular-Arithmetic Case-Study Lab (`ctx_relabelled_modadd`, `ctx_folded_modadd`, `ctx_sota_architectures`) | 156 | 139 | 3 | 11 | 5 |
| M1 Frozen Logic & Isolation Foundation (`sig0`) | 20 | 9 | 0 | 7 | 3 |
