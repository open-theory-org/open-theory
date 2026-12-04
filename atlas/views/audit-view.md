# OpenTheory 3-View Audit Lens (Audit Toggle: ON)

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

## 1. CertifyGraph Provenance & Axiom Audit

- **Certifier Tool:** `tools/generative/CertifyGraph.lean` (`certified_by_lean=True`)
- **Kernel Modes:** reflective=`env.addDeclCore + Eq.refl true`, direct=`env.addDeclCore typed wrapper + MetaM Expr extraction`, native-compose=`MetaM multi-premise DAG abstractMVars + env.addDeclCore`
- **Audit Toggle Split:** 2231 `substantive` leaves + 49 `audit`-only leaves = 2280 total sequents (21 `inherited-true` collapsed in default frontier view)
- **Allowed Axioms:** `Classical.choice`, `Quot.sound`, `propext`
- **Observed Axioms:** `Classical.choice` (7133), `Quot.sound` (7155), `propext` (7161) (zero-axiom items: 36)
- **Unauthorized Axioms:** **NONE (0)**
- **Proof Kind Counts:** `direct-lean`=2184, `formal-countermodel`=53, `native-composed`=26, `none`=6, `reflective-deriv`=11

## 2. `tier1-logical` Helpers

| Sequent ID | Context | Status | Statement | Lean Declaration | Axioms |
|---|---|---|---|---|---|
| `seq:OpenTheory_Assumptions_Holds_and` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds v_Region f, OpenTheory.Assumpt… | `OpenTheory.Assumptions.Holds.and` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_and_iff` | `ctx_setting_wellposed` | `proved-unwitnessed` | ∅ ⊢ (OpenTheory.Assumptions.Holds v_Region fun s => f s ∧ g… | `OpenTheory.Assumptions.Holds.and_iff` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_compl_union` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds v_Region f, OpenTheory.Assumpt… | `OpenTheory.Assumptions.Holds.compl_union` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Assumptions_Holds_diff` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds v_Region f ⊢ OpenTheory.Assump… | `OpenTheory.Assumptions.Holds.diff` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Assumptions_Holds_diff_iff` | `ctx_setting_wellposed` | `proved-unwitnessed` | ∅ ⊢ OpenTheory.Assumptions.Holds (v_Region \ v_Region_1) f … | `OpenTheory.Assumptions.Holds.diff_iff` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_empty` | `ctx_setting_wellposed` | `proved-unwitnessed` | ∅ ⊢ OpenTheory.Assumptions.Holds ∅ f | `OpenTheory.Assumptions.Holds.empty` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_iInter_of` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds (g x) f ⊢ OpenTheory.Assumptio… | `OpenTheory.Assumptions.Holds.iInter_of` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Assumptions_Holds_iUnion` | `ctx_setting_wellposed` | `proved-unwitnessed` | ∅ ⊢ OpenTheory.Assumptions.Holds (⋃ a, g a) f ↔ ∀ (a : α_5)… | `OpenTheory.Assumptions.Holds.iUnion` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Assumptions_Holds_imp` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds v_Region f, ∀ (s : OpenTheory.… | `OpenTheory.Assumptions.Holds.imp` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_inter` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds v_Region f, OpenTheory.Assumpt… | `OpenTheory.Assumptions.Holds.inter` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_mono` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds v_Region_1 f, v_Region ⊆ v_Reg… | `OpenTheory.Assumptions.Holds.mono` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_mp` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds v_Region f, OpenTheory.Assumpt… | `OpenTheory.Assumptions.Holds.mp` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_of_diff` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds (v_Region \ v_Region_1) f, Ope… | `OpenTheory.Assumptions.Holds.of_diff` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Assumptions_Holds_of_diff_inter` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds (v_Region ∩ v_Region_1) f, Ope… | `OpenTheory.Assumptions.Holds.of_diff_inter` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Assumptions_Holds_pullback` | `ctx_setting_wellposed` | `proved-unwitnessed` | OpenTheory.Assumptions.Holds v_Region g ⊢ OpenTheory.Assump… | `OpenTheory.Assumptions.Holds.pullback` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_satisfies_iff` | `ctx_setting_wellposed` | `proved-unwitnessed` | ∅ ⊢ OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Re… | `OpenTheory.Assumptions.Holds.satisfies_iff` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_union` | `ctx_setting_wellposed` | `proved-unwitnessed` | ∅ ⊢ OpenTheory.Assumptions.Holds (v_Region ∪ v_Region_1) f … | `OpenTheory.Assumptions.Holds.union` | `∅` |
| `seq:OpenTheory_Assumptions_Holds_univ_iff` | `ctx_setting_wellposed` | `proved-unwitnessed` | ∅ ⊢ OpenTheory.Assumptions.Holds Set.univ f ↔ ∀ (s : OpenTh… | `OpenTheory.Assumptions.Holds.univ_iff` | `Quot.sound, propext` |
| `seq:OpenTheory_DeepResidualScaling_residualStep_zero_of_branchOutput_zero` | `ctx_training_dynamics` | `proved-unwitnessed` | (OpenTheory.DeepResidualScaling.branchOutput v_ResidualBran… | `OpenTheory.DeepResidualScaling.residualStep_zero_of_branchOutput_zero` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Generative_ContinuousFeatureLearning_blindZeroInitNet_forward_zero` | `ctx_feature_learning` | `proved-unwitnessed` | v_ActivationFunction.σ 0 = 0 ⊢ (OpenTheory.Generative.Conti… | `OpenTheory.Generative.ContinuousFeatureLearning.blindZeroInitNet_forward_zero` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Generative_ContinuousFeatureLearning_gramL_rankOneTeacher_apply` | `ctx_feature_learning` | `proved-unwitnessed` | OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq g… | `OpenTheory.Generative.ContinuousFeatureLearning.gramL_rankOneTeacher_apply` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Generative_ContinuousFeatureLearning_gramR_rankOneTeacher_apply` | `ctx_feature_learning` | `proved-unwitnessed` | OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq f… | `OpenTheory.Generative.ContinuousFeatureLearning.gramR_rankOneTeacher_apply` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Generative_ContinuousFeatureLearning_vecNormSq_sub_smul_pythagoras` | `ctx_feature_learning` | `proved-nonvacuous` | OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq g… | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq_sub_smul_pythagoras` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Generative_ContinuousFeatureLearning_vecNormSq_sub_unit_eq` | `ctx_feature_learning` | `proved-nonvacuous` | OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq g… | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq_sub_unit_eq` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Generative_SparseParityFeatureLearning_walshDegProj_orth_residual` | `ctx_feature_learning` | `proved-unwitnessed` | v_Finset.card = k_1 ⊢ (OpenTheory.Generative.SparseParityFe… | `OpenTheory.Generative.SparseParityFeatureLearning.walshDegProj_orth_residual` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Generative_adamWAlgorithm_zero_wd_eq_adam_params` | `ctx_setting_iid` | `proved-unwitnessed` | v_AdamWState.optimizerState.weightDecay = 0 ⊢ (OpenTheory.G… | `OpenTheory.Generative.adamWAlgorithm_zero_wd_eq_adam_params` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Generative_pmfCrossEntropy_one` | `ctx_setting_iid` | `proved-unwitnessed` | v_PMF x = 1 ⊢ OpenTheory.Generative.pmfCrossEntropy v_PMF x… | `OpenTheory.Generative.pmfCrossEntropy_one` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Generative_pmfCrossEntropy_zero` | `ctx_setting_iid` | `proved-unwitnessed` | v_PMF x = 0 ⊢ OpenTheory.Generative.pmfCrossEntropy v_PMF x… | `OpenTheory.Generative.pmfCrossEntropy_zero` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Grammar_Properties_linearSpec_smul_weights` | `ctx_l3_contexts` | `proved-unwitnessed` | v_LinearSpec.bias = 0 ⊢ Spec.linearSpec { weights := r • v_… | `OpenTheory.Grammar.Properties.linearSpec_smul_weights` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_MLPRisk_affine_noise_mse` | `ctx_setting_iid` | `proved-unwitnessed` | ∑ w, f w * g w = 0, ∑ w, f w * g w ^ 2 = r ^ 2, ∑ θ, f θ = … | `OpenTheory.MLPRisk.affine_noise_mse` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_Zmat_grad` | `ctx_singular_slt` | `proved-unwitnessed` | OpenTheory.Plateau.gap v_State = 0 ⊢ OpenTheory.Plateau.Zma… | `OpenTheory.Plateau.Zmat_grad` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_gap_rotate` | `ctx_singular_slt` | `proved-unwitnessed` | v_Matrix_1 * v_Matrix_1.transpose = 1, v_Matrix * v_Matrix.… | `OpenTheory.Plateau.gap_rotate` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_gradField_rotate` | `ctx_singular_slt` | `proved-unwitnessed` | v_Matrix_1 * v_Matrix_1.transpose = 1, v_Matrix * v_Matrix.… | `OpenTheory.Plateau.gradField_rotate` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_gramL_col` | `ctx_singular_slt` | `proved-unwitnessed` | v_Matrix_2 * v_Matrix_2.transpose = 1, v_Matrix_1 * v_Matri… | `OpenTheory.Plateau.gramL_col` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_inner_col` | `ctx_singular_slt` | `proved-unwitnessed` | v_Matrix * v_Matrix.transpose = 1 ⊢ inner ℝ (OpenTheory.Pla… | `OpenTheory.Plateau.inner_col` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_proj_col` | `ctx_singular_slt` | `proved-unwitnessed` | v_Matrix_2 * v_Matrix_2.transpose = 1, v_Matrix_1 * v_Matri… | `OpenTheory.Plateau.proj_col` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_sum_sq_conj` | `ctx_singular_slt` | `proved-unwitnessed` | v_Matrix_1 * v_Matrix_1.transpose = 1, v_Matrix * v_Matrix.… | `OpenTheory.Plateau.sum_sq_conj` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_trainLoss_rotate` | `ctx_singular_slt` | `proved-unwitnessed` | v_Matrix_1 * v_Matrix_1.transpose = 1, v_Matrix * v_Matrix.… | `OpenTheory.Plateau.trainLoss_rotate` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_transpose_mul_self_of_mul_transpose` | `ctx_singular_slt` | `proved-unwitnessed` | v_Matrix * v_Matrix.transpose = 1 ⊢ v_Matrix.transpose * v_… | `OpenTheory.Plateau.transpose_mul_self_of_mul_transpose` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Plateau_trunc_eq_svd` | `ctx_singular_slt` | `proved-unwitnessed` | v_Matrix_2 * v_Matrix_2.transpose = 1, v_Matrix_1 * v_Matri… | `OpenTheory.Plateau.trunc_eq_svd` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Probability_two_mul_tvDist_eq_etvDist` | `ctx_info_theory` | `proved-nonvacuous` | μ Set.univ = μ_1 Set.univ, MeasureTheory.IsFiniteMeasure μ,… | `OpenTheory.Probability.two_mul_tvDist_eq_etvDist` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Probability_two_mul_tvDist_eq_totalVariation` | `ctx_info_theory` | `proved-unwitnessed` | μ Set.univ = μ_1 Set.univ, MeasureTheory.IsFiniteMeasure μ,… | `OpenTheory.Probability.two_mul_tvDist_eq_totalVariation` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_QuantizedMLP_empiricalRisk_eq_errorCount_cast` | `ctx_setting_iid` | `proved-unwitnessed` | v_List.length = k ⊢ StatLean.StatisticalLearning.empRisk (O… | `OpenTheory.QuantizedMLP.empiricalRisk_eq_errorCount_cast` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_Riccati_Gm_apply` | `ctx_singular_slt` | `proved-unwitnessed` | v_ContinuousLinearMap = ContinuousLinearMap.id ℝ α + ∑ c, g… | `OpenTheory.Riccati.Gm_apply` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_TrainedRidge_sample_unbounded_measure_zero` | `ctx_training_dynamics` | `proved-unwitnessed` | v_Population.law (OpenTheory.TrainedRidge.boundedSet k r r_… | `OpenTheory.TrainedRidge.sample_unbounded_measure_zero` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_TruncationRank_hs_sq_tangent_rk` | `ctx_singular_slt` | `proved-unwitnessed` | ‖y‖ = 1, ‖x‖ = 1, Module.finrank ℝ α = k, Module.finrank ℝ … | `OpenTheory.TruncationRank.hs_sq_tangent_rk` | `Classical.choice, Quot.sound, propext` |
| `seq:OpenTheory_forward_zero_of_act_zero` | `ctx_training_dynamics` | `proved-unwitnessed` | v_TwoLayerNet.act.σ 0 = 0 ⊢ (v_TwoLayerNet.forward fun x =>… | `OpenTheory.forward_zero_of_act_zero` | `Classical.choice, Quot.sound, propext` |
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
| `seq_disproved_cm_bounded01_nonneg_drop_bounded01` | `ctx_setting_iid` | `auto_dag_0bc87816e2124d73`, `auto_dag_6303fe28173695d2`, `seq:OpenTheory_Generative_bounded01_nonneg_of_setting`, `seq:OpenTheory_Generative_zeroOne_nonneg_of_setting` | `OpenTheory.Generative.cm_bounded01_nonneg_drop_bounded01` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cm_det_unif_law_drop_det` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.cm_deterministic_uniform_law_drop_deterministic` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cm_det_unif_law_drop_uniform` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.cm_deterministic_uniform_law_drop_uniform` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cm_lip_cont_drop_lip` | `ctx_training_dynamics` | `seq:OpenTheory_Generative_lipschitz_implies_continuous` | `OpenTheory.Generative.cm_lipschitz_continuous_drop_lipschitz` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cm_uniform_probability_drop_uniform` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.cm_uniform_probability_drop_uniform` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cm_zeroOne_bounded01_drop_zeroOne` | `ctx_setting_iid` | `seq:OpenTheory_Generative_zeroOne_bounded01_of_setting` | `OpenTheory.Generative.cm_zeroOne_bounded01_drop_zeroOne` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cont_imp_lip` | `ctx_full` | *(floor boundary)* | `OpenTheory.Generative.disproved_contF_imp_lipF` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cost_comp_drop_f` | `ctx_full` | `seq_cost_comp` | `OpenTheory.Generative.disproved_costComp_drop_f` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_cost_comp_drop_g` | `ctx_full` | `seq_cost_comp` | `OpenTheory.Generative.disproved_costComp_drop_g` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_lip_comp_drop_f` | `ctx_full` | `seq_lip_comp` | `OpenTheory.Generative.disproved_lipComp_drop_f` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_lip_comp_drop_g` | `ctx_full` | `seq_lip_comp` | `OpenTheory.Generative.disproved_lipComp_drop_g` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_adamW_eq_adam_drop_wd_zero` | `ctx_setting_iid` | `seq:OpenTheory_Generative_adamWAlgorithm_zero_wd_eq_adam_params` | `OpenTheory.Generative.MinimalityCountermodels.cm_adamW_eq_adam_drop_wd_zero` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_bayesRisk_drop_zeroOne` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.MinimalityCountermodels.cm_bayesRisk_drop_zeroOne` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_bounded01_nonneg_drop_bounded01` | `ctx_setting_iid` | `auto_dag_1761cc02833ef223`, `seq:OpenTheory_Assumptions_Objective_Bounded01_nonneg`, `seq:OpenTheory_Assumptions_Objective_Squared_nonneg` | `OpenTheory.Generative.MinimalityCountermodels.cm_bounded01_nonneg_drop_bounded01` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_bridgeProp_wb_costVector_drop_chk` | `ctx_setting_bridge_near` | `seq:OpenTheory_Bridge_Generative_BridgePropagation_bridge_whitebox_nat_costVector_budget` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_costVector_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_bridgeProp_wb_finiteClass_drop_chk` | `ctx_setting_bridge_near` | `seq:OpenTheory_Bridge_Generative_BridgePropagation_bridge_whitebox_finite_class_card` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_finiteClass_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_bridgeProp_wb_precond_drop_chk` | `ctx_setting_bridge_near` | `seq:OpenTheory_Bridge_Generative_BridgePropagation_bridge_whitebox_rat_preconditioned_curvature` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_precond_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_bridgeProp_wb_trajectoryBall_drop_chk` | `ctx_setting_bridge_near` | `seq:OpenTheory_Bridge_Generative_BridgePropagation_bridge_whitebox_rat_trajectoryBall` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_trajectoryBall_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_bridge_bounded01_finite_wb_drop_chk` | `ctx_setting_bridge_near` | `seq:OpenTheory_Bridge_Generative_bridge_bounded01_finite_whitebox_checkable` | `OpenTheory.Bridge.Generative.BridgePropagation.cm_bridge_bounded01_finite_whitebox_drop_chk` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_cnn_drop_locality` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_cnn_separation_drop_locality` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_cnn_sample_ratio_drop_C_axis_gt_one` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.MinimalityCountermodels.cm_cnn_sample_ratio_drop_C_axis_gt_one` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_cnn_sample_ratio_drop_c_pos` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.MinimalityCountermodels.cm_cnn_sample_ratio_drop_c_pos` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_covering_drop_bounded01` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_covering_drop_bounded01` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_degree_kernel_parity_drop_deg_lt` | `ctx_feature_learning` | `seq:OpenTheory_Generative_SparseParityFeatureLearning_degree_lt_kernel_parity_mse_lower_bound` | `OpenTheory.Generative.MinimalityCountermodels.cm_degree_kernel_parity_drop_deg_lt` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_descent_drop_safe_step` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_descent_drop_safe_step` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_ennRisk_drop_nonneg` | `ctx_setting_wellposed` | *(floor boundary)* | `OpenTheory.Generative.MinimalityCountermodels.cm_ennRisk_drop_nonneg` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_grammar_mlp_posHom_drop_bias2` | `ctx_l3_contexts` | `seq:OpenTheory_Grammar_Properties_mlp_isPositivelyHomogeneous` | `OpenTheory.Generative.MinimalityCountermodels.cm_grammar_mlp_posHom_drop_bias2` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_grammar_mlp_posHom_drop_bias_zero` | `ctx_l3_contexts` | `seq:OpenTheory_Grammar_Properties_mlp_isPositivelyHomogeneous` | `OpenTheory.Generative.MinimalityCountermodels.cm_grammar_mlp_posHom_drop_bias_zero` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_guarded_contaminated_prob_drop_guard` | `ctx_l3_contexts` | `seq:OpenTheory_Generative_GuardedContaminated_isProbabilityMeasure`, `seq:OpenTheory_Generative_GuardedSelectionBiased_isProbabilityMeasure` | `OpenTheory.Generative.MinimalityCountermodels.cm_guarded_contaminated_prob_drop_guard` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_iclPopMSE_gaussian_drop_kurtosis` | `ctx_training_dynamics` | `seq:OpenTheory_Generative_ICLLinearAttentionGD_iclPopMSE_gaussian_kurtosis_minimizer` | `OpenTheory.Generative.MinimalityCountermodels.cm_iclPopMSE_gaussian_drop_kurtosis` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_identifiable_law_drop_n_pos` | `ctx_setting_iid` | `seq:OpenTheory_Regions_identifiable_law` | `OpenTheory.Generative.MinimalityCountermodels.cm_identifiable_law_drop_n_pos` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_identifiable_population_drop_n_pos` | `ctx_setting_iid` | `seq:OpenTheory_Regions_identifiable_population` | `OpenTheory.Generative.MinimalityCountermodels.cm_identifiable_population_drop_n_pos` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_identifiable_task_uniform_drop_n_pos` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.MinimalityCountermodels.cm_identifiable_task_uniform_drop_n_pos` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_law_prob_drop_markov` | `ctx_setting_wellposed` | `seq:OpenTheory_Regions_isProbabilityMeasure_law` | `OpenTheory.Generative.MinimalityCountermodels.cm_law_prob_drop_markov` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_law_prob_drop_pop_prob` | `ctx_setting_wellposed` | `seq:OpenTheory_Regions_isProbabilityMeasure_law` | `OpenTheory.Generative.MinimalityCountermodels.cm_law_prob_drop_pop_prob` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_localSharpness_descent_drop_quad` | `ctx_training_dynamics` | `seq:OpenTheory_LocalSharpnessDescent_local_sharpness_descent` | `OpenTheory.Generative.MinimalityCountermodels.cm_localSharpness_descent_drop_quad` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_mlpContractive_drop_rate` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_mlpContractive_drop_rate_lt_one` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_multiDist_erm_vs_dro_drop_ge2` | `ctx_generative_dro` | *(floor boundary)* | `OpenTheory.Generative.MinimalityCountermodels.cm_multiDist_erm_vs_dro_drop_ge2` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_mvPolynomial_parity_drop_deg_lt` | `ctx_feature_learning` | `seq:OpenTheory_Generative_SparseParityFeatureLearning_mvPolynomial_lt_parity_mse_lower_bound` | `OpenTheory.Generative.MinimalityCountermodels.cm_mvPolynomial_parity_drop_deg_lt` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_opNorm_subGaussian_mono_drop_le` | `ctx_setting_iid` | `seq:OpenTheory_subGaussianOpTail_mono` | `OpenTheory.Generative.MinimalityCountermodels.cm_opNorm_subGaussian_mono_drop_le` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_opNorm_subGaussian_mono_drop_nonneg` | `ctx_setting_iid` | `seq:OpenTheory_subGaussianOpTail_mono` | `OpenTheory.Generative.MinimalityCountermodels.cm_opNorm_subGaussian_mono_drop_nonneg` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_pinsker_drop_prob_left` | `ctx_info_theory` | `seq:OpenTheory_Probability_pinsker_ineq` | `OpenTheory.Generative.MinimalityCountermodels.cm_pinsker_drop_prob_left` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_pinsker_drop_prob_right` | `ctx_info_theory` | `seq:OpenTheory_Probability_pinsker_ineq` | `OpenTheory.Generative.MinimalityCountermodels.cm_pinsker_drop_prob_right` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_precond_anisotropic_drop_quad` | `ctx_training_dynamics` | `seq:OpenTheory_PreconditionedDescent_anisotropic_sharpness_descent` | `OpenTheory.Generative.MinimalityCountermodels.cm_precond_anisotropic_drop_quad` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_precond_pl_drop_pl` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_preconditioned_pl_drop_pl` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_precond_signGD_beats_sgd_drop_ratio` | `ctx_training_dynamics` | `seq:OpenTheory_PreconditionedDescent_signGD_strictly_beats_scalar_sgd` | `OpenTheory.Generative.MinimalityCountermodels.cm_precond_signGD_beats_sgd_drop_ratio` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_softmaxCE_margin_drop_lt_log2` | `ctx_coupled_stability_robustness` | `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_softmaxCE_controls_zeroOne_margin` | `OpenTheory.Generative.MinimalityCountermodels.cm_softmaxCE_margin_drop_lt_log2` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_statBridge_excessRisk_drop_dev` | `ctx_setting_iid` | `seq:OpenTheory_Population_supervised_excessRisk_le` | `OpenTheory.Generative.MinimalityCountermodels.cm_statBridge_excessRisk_drop_dev` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_statBridge_excessRisk_drop_erm` | `ctx_setting_iid` | `seq:OpenTheory_Population_supervised_excessRisk_le` | `OpenTheory.Generative.MinimalityCountermodels.cm_statBridge_excessRisk_drop_erm` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_twoLayerAttn_causal_drop_lt` | `ctx_training_dynamics` | `seq:OpenTheory_Generative_SequenceArchSeparation_twoLayerAttn_strictly_causal` | `OpenTheory.Generative.MinimalityCountermodels.cm_twoLayerAttn_causal_drop_lt` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_nseq_disproved_zeroOne_bounded01_drop_zeroOne` | `ctx_setting_iid` | `seq:OpenTheory_Assumptions_Objective_ZeroOne_bounded01` | `OpenTheory.Generative.MinimalityCountermodels.cm_zeroOne_bounded01_drop_zeroOne` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_prob_union_drop_e1` | `ctx_full` | `seq_prob_union` | `OpenTheory.Generative.disproved_probUnion_drop_e1` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_prob_union_drop_e2` | `ctx_full` | `seq_prob_union` | `OpenTheory.Generative.disproved_probUnion_drop_e2` | `Classical.choice, Quot.sound, propext` |

## 5. Isolation & Exact-Enumeration Kernel Certificates

- **Isolation Theorems:** 10
- **Enumeration & Soundness Theorems:** 12
- **Loaded Pure-Lean Manifests:** 4

## 6. Honest Scope Separation (Core General DL/SLT vs. Task-Instance Labs vs. M1 Frozen Logic)

| Scope Bucket | Total Sequents | `proved-nonvacuous` | `proved-unwitnessed` | `native-composed` | `disproved` | `proved_subset_minimal` |
|---|---:|---:|---:|---:|---:|---:|
| Core General DL / SLT (`Setting`, `Contexts`, `Bridge`, `Dynamics`, `Learning`) | 2250 | 575 | 1625 | 26 | 46 | 33 |
| Task-Instance Lab `modularaddition` (`ctx_instance_modularaddition`) | 6 | 5 | 1 | 0 | 0 | 0 |
| Task-Instance Lab `parity` (`ctx_instance_parity`) | 4 | 0 | 4 | 0 | 0 | 0 |
| M1 Frozen Logic & Isolation Foundation (`sig0`) | 20 | 9 | 0 | 0 | 7 | 3 |

## 7. Missing Minimality Countermodel Queue (Source: `lean-graph`)

- **Queued Drop-One Targets:** 510 (125 one countermodel away from sealing `proved_subset_minimal = true`)

| Remaining | Sequent ID | Context | Dropped Premise | Lean Declaration |
|---:|---|---|---|---|
| 1 | `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_uniformStability_hamming_telescoping` | `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStabilityAndRobustness… | `OpenTheory.Generative.CoupledStabilityAndRobustness.uniformStability_hamming_telescoping` |
| 1 | `seq:OpenTheory_Generative_MeasureStabilityTransfer_tvDist_unifInterval_shift_le` | `ctx_coupled_stability_robustness` | 0 ≤ r | `OpenTheory.Generative.MeasureStabilityTransfer.tvDist_unifInterval_shift_le` |
| 1 | `seq:OpenTheory_Generative_MeasureStabilityTransfer_wasserstein1_unifInterval_shift_le` | `ctx_coupled_stability_robustness` | 0 ≤ r | `OpenTheory.Generative.MeasureStabilityTransfer.wasserstein1_unifInterval_shift_le` |
| 1 | `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_additiveModel_isDegreeLtFullPoly` | `ctx_depth_hierarchy` | 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.additiveModel_isDegreeLtFullPoly` |
| 1 | `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_linearModel_isDegreeLtFullPoly` | `ctx_depth_hierarchy` | 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.linearModel_isDegreeLtFullPoly` |
| 1 | `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_sawtoothArch_eval_exact` | `ctx_depth_hierarchy` | 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_eval_exact` |
| 1 | `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_sawtoothArch_numParams_le` | `ctx_depth_hierarchy` | 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_numParams_le` |
| 1 | `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_sawtoothArch_zero_error_and_cost` | `ctx_depth_hierarchy` | 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_zero_error_and_cost` |
| 1 | `seq:OpenTheory_FeatureLearningAdvantage_ridgeWeights_objective_eq_minRidgeObj` | `ctx_feature_learning` | 0 < r_1 | `OpenTheory.FeatureLearningAdvantage.ridgeWeights_objective_eq_minRidgeObj` |
| 1 | `seq:OpenTheory_Generative_ContinuousFeatureLearning_cosSim_smul_left` | `ctx_feature_learning` | 0 < r | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim_smul_left` |
| 1 | `seq:OpenTheory_Generative_ContinuousFeatureLearning_vecNorm_smul_pos` | `ctx_feature_learning` | 0 < r | `OpenTheory.Generative.ContinuousFeatureLearning.vecNorm_smul_pos` |
| 1 | `seq:OpenTheory_Generative_SparseParityFeatureLearning_exp_neg_mul_le_inv_pow` | `ctx_feature_learning` | 0 ≤ r | `OpenTheory.Generative.SparseParityFeatureLearning.exp_neg_mul_le_inv_pow` |
| 1 | `seq:OpenTheory_Generative_SparseParityFeatureLearning_fixed_feature_parity_avg_mse_lower_bound` | `ctx_feature_learning` | k_2 ≤ k | `OpenTheory.Generative.SparseParityFeatureLearning.fixed_feature_parity_avg_mse_lower_bound` |
| 1 | `seq:OpenTheory_Generative_SparseParityFeatureLearning_fixed_feature_parity_worstCase_mse_lower_bound` | `ctx_feature_learning` | k_2 ≤ k | `OpenTheory.Generative.SparseParityFeatureLearning.fixed_feature_parity_worstCase_mse_lower_bound` |
| 1 | `seq_cont_meas_f` | `ctx_full` | ContinuousXY(f) | `OpenTheory.Generative.valid_contMeasF` |
| 1 | `seq_cont_meas_gf` | `ctx_full` | ContinuousXZ(compXYZ(g, f)) | `OpenTheory.Generative.valid_contMeasGF` |
| 1 | `seq_lip_cont_f` | `ctx_full` | LipschitzXY(L₁, f) | `OpenTheory.Generative.valid_lipContF` |
| 1 | `seq_lip_cont_gf` | `ctx_full` | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `OpenTheory.Generative.valid_lipContGF` |
| 1 | `seq:MeasureTheory_tvDist_triangle` | `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ_1 | `MeasureTheory.tvDist_triangle` |
| 1 | `seq:OpenTheory_Assumptions_Instances_ModularAddition_task_deterministic` | `ctx_instance_modularaddition` | NeZero p | `OpenTheory.Assumptions.Instances.ModularAddition.task_deterministic` |
| 1 | `auto_dag_3dcf61ac41b46c0a` | `ctx_setting_bridge_near` | NeZero p | `auto_dag_3dcf61ac41b46c0a` |
| 1 | `seq:OpenTheory_Bridge_Generative_BridgePropagation_bridge_untestable_wor_det_vs_mixture` | `ctx_setting_bridge_near` | 1 ≤ n | `OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_wor_det_vs_mixture` |
| 1 | `seq:OpenTheory_Bridge_Generative_BridgePropagation_bridge_whitebox_nat_arith_decidable` | `ctx_setting_bridge_near` | OpenTheory.Bridge.Generative.BridgePropagation.chec… | `OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_nat_arith_decidable` |
| 1 | `seq:OpenTheory_Bridge_LinearityZMod_modularAddition_complete` | `ctx_setting_bridge_near` | NeZero p | `OpenTheory.Bridge.LinearityZMod.modularAddition_complete` |
| 1 | `seq:OpenTheory_Assumptions_Architecture_FiniteClass_countableClass` | `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass f | `OpenTheory.Assumptions.Architecture.FiniteClass.countableClass` |
| 1 | `seq:OpenTheory_Assumptions_Architecture_isProbabilityMeasure_softmaxLaw` | `ctx_setting_iid` | Nonempty α | `OpenTheory.Assumptions.Architecture.isProbabilityMeasure_softmaxLaw` |
| 1 | `seq:OpenTheory_Assumptions_Architecture_softmaxLaw_cond_singleton` | `ctx_setting_iid` | Nonempty α | `OpenTheory.Assumptions.Architecture.softmaxLaw_cond_singleton` |
| 1 | `seq:OpenTheory_Assumptions_Architecture_softmaxLaw_singleton_ne_zero` | `ctx_setting_iid` | Nonempty α | `OpenTheory.Assumptions.Architecture.softmaxLaw_singleton_ne_zero` |
| 1 | `seq:OpenTheory_BallCover_radialProj_norm_le` | `ctx_setting_iid` | 0 ≤ r | `OpenTheory.BallCover.radialProj_norm_le` |
| 1 | `seq:OpenTheory_Generative_FiniteWithoutReplacement_pow_one_sub_le_exp` | `ctx_setting_iid` | r ≤ 1 | `OpenTheory.Generative.FiniteWithoutReplacement.pow_one_sub_le_exp` |
| 1 | `seq:OpenTheory_Generative_GenerativeModelingTheory_bernZMod2_one_toReal` | `ctx_setting_iid` | r ≤ 1 | `OpenTheory.Generative.GenerativeModelingTheory.bernZMod2_one_toReal` |
| 1 | `seq:OpenTheory_Generative_GenerativeModelingTheory_bernZMod2_zero_toReal` | `ctx_setting_iid` | 0 ≤ r | `OpenTheory.Generative.GenerativeModelingTheory.bernZMod2_zero_toReal` |
| 1 | `seq:OpenTheory_Generative_SequenceArchSeparation_canonicalDistinctKeys_injective` | `ctx_setting_iid` | k_1 ≤ k | `OpenTheory.Generative.SequenceArchSeparation.canonicalDistinctKeys_injective` |
| 1 | `seq:OpenTheory_Generative_finiteClass_countableClass_of_setting` | `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.m… | `OpenTheory.Generative.finiteClass_countableClass_of_setting` |
| 1 | `seq:OpenTheory_Generative_ge1_implies_pos` | `ctx_setting_iid` | 1 ≤ k | `OpenTheory.Generative.ge1_implies_pos` |
| 1 | `seq:OpenTheory_Generative_pos_real_implies_nonneg` | `ctx_setting_iid` | 0 < r | `OpenTheory.Generative.pos_real_implies_nonneg` |
| 1 | `seq:OpenTheory_Generative_probMeasure_implies_finiteMeasure` | `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Generative.probMeasure_implies_finiteMeasure` |
| 1 | `seq:OpenTheory_PoolRate_Claim_of_poolCheck` | `ctx_setting_iid` | OpenTheory.Checks.poolCheck k k_1 k_2 k_3 k_4 k_5 k… | `OpenTheory.PoolRate.Claim.of_poolCheck` |
| 1 | `seq:OpenTheory_PoolRate_lt_of_shiftRight_eq_zero` | `ctx_setting_iid` | k >>> k_1 = 0 | `OpenTheory.PoolRate.lt_of_shiftRight_eq_zero` |
| 1 | `seq:OpenTheory_PoolRate_tailFast_eq` | `ctx_setting_iid` | k_2 ≤ k_3 | `OpenTheory.PoolRate.tailFast_eq` |
| 1 | `seq:OpenTheory_TrajectoryGeneralization_clippedSqLoss_lipschitz` | `ctx_setting_iid` | 0 < r | `OpenTheory.TrajectoryGeneralization.clippedSqLoss_lipschitz` |
| 1 | `seq:OpenTheory_isRademacherVec_neg` | `ctx_setting_iid` | OpenTheory.IsRademacherVec f | `OpenTheory.isRademacherVec_neg` |
| 1 | `seq:OpenTheory_layer_lipschitz_of_lip` | `ctx_setting_iid` | ∀ (a b : ℝ), \|v_ActivationFunction.σ a - v_Activat… | `OpenTheory.layer_lipschitz_of_lip` |
| 1 | `seq:OpenTheory_lipschitz_const_nonneg` | `ctx_setting_iid` | ∀ (a b : ℝ), \|f a - f b\| ≤ r * \|a - b\| | `OpenTheory.lipschitz_const_nonneg` |
| 1 | `auto_dag_3b18a83452a174ab` | `ctx_setting_wellposed` | NeZero p | `auto_dag_3b18a83452a174ab` |
| 1 | `auto_dag_63b77edeb9eaff98` | `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting s | `auto_dag_63b77edeb9eaff98` |
| 1 | `auto_dag_7019a214af3e5671` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_7019a214af3e5671` |
| 1 | `auto_dag_73681987a8d473b7` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_73681987a8d473b7` |
| 1 | `auto_dag_745d573aa9cfb5b6` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_745d573aa9cfb5b6` |
| 1 | `auto_dag_775f2150c36417e0` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_775f2150c36417e0` |
| … | *(460 additional queued items in `audit-view.json`)* | — | — | — |

## 8. Missing Tier-A Kernel Witness Queue (Source: `lean-graph`)

- **`proved-unwitnessed` Theorems Awaiting Tier-A Kernel Witness:** 1630

| Sequent ID | Context | Lean Declaration | Unmet Carriers / Predicates / Bounds |
|---|---|---|---|
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_coupledContext_uniformStability_expected_genGap_le` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.coupledContext_uniformStability_expected_genGap_le` | carriers: Fintype α, Fintype α_5, Fintype β; preds: MeasureTheo… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_popZeroOneRisk_le_popSoftmaxCE_div_log2` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.popZeroOneRisk_le_popSoftmaxCE_div_log2` | carriers: Fintype β, MeasurableSpace α, MeasurableSpace β; pred… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype` | carriers: Fintype α, Fintype β, MeasurableSingletonClass α; pre… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_pureDP_expected_genGap_le` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_expected_genGap_le` | carriers: Fintype α, Fintype β, MeasurableSingletonClass α; pre… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_pureDP_expected_genGap_le_linear` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_expected_genGap_le_linear` | carriers: Fintype α, Fintype β, MeasurableSingletonClass α; pre… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_pureDP_implies_uniformLossStable` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_implies_uniformLossStable` | carriers: Fintype β, MeasurableSingletonClass β, MeasurableSpac… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_pureDP_trained_learner_near_transfer` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_trained_learner_near_transfer` | carriers: Fintype α, Fintype β, MeasurableSingletonClass α; pre… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_ridge_trained_learner_n_independent_near_transfer` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer` | carriers: Fintype α, MeasurableSingletonClass α, MeasurableSpac… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_softmaxCELoss_eq_neg_log_softmaxProb` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxCELoss_eq_neg_log_softmaxProb` | carriers: Fintype α |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_softmaxCELoss_nonneg` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxCELoss_nonneg` | carriers: Fintype α |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_softmaxCE_controls_zeroOne_margin` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxCE_controls_zeroOne_margin` | carriers: Fintype α; bounds: OpenTheory.Generative.CoupledStabi… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_trained_learner_stability_kl_transfer` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.trained_learner_stability_kl_transfer` | carriers: Fintype α, MeasurableSingletonClass α, MeasurableSpac… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_trained_learner_stability_near_transfer` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.trained_learner_stability_near_transfer` | carriers: Fintype α, MeasurableSingletonClass α, MeasurableSpac… |
| `seq:OpenTheory_Generative_CoupledStabilityAndRobustness_zeroOne_le_softmaxCE_div_log2` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.zeroOne_le_softmaxCE_div_log2` | carriers: Fintype α |
| `seq:OpenTheory_Generative_ICLLinearAttentionGD_empRidgeMinimizer_uniformLossStable` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ICLLinearAttentionGD.empRidgeMinimizer_uniformLossStable` | bounds: 0 < r, 1 ≤ k_2 |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_clampedSqLossOn_bounds` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn_bounds` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_clampedSqLossOn_lipschitz` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn_lipschitz` | carriers: PseudoMetricSpace α; preds: LipschitzWith |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_coupledContext_uniformStability_expected_genGap_le_general` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.coupledContext_uniformStability_expected_genGap_le_general` | carriers: MeasurableSpace α, MeasurableSpace α_4, MeasurableSpa… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_measurePreserving_productCoupling_marginals` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.measurePreserving_productCoupling_marginals` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_measurePreserving_swapCoordMeasEquiv` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.measurePreserving_swapCoordMeasEquiv` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_pureDPKernel_expected_genGap_le_general` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.pureDPKernel_expected_genGap_le_general` | carriers: MeasurableSpace α, MeasurableSpace β, MeasureTheory.I… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_pureDPKernel_expected_genGap_le_linear_general` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.pureDPKernel_expected_genGap_le_linear_general` | carriers: MeasurableSpace α, MeasurableSpace β, MeasureTheory.I… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_pureDPKernel_implies_uniformLossStable` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.pureDPKernel_implies_uniformLossStable` | carriers: MeasurableSpace α, MeasurableSpace β, ProbabilityTheo… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_pureDPKernel_trained_learner_near_transfer_general` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.pureDPKernel_trained_learner_near_transfer_general` | carriers: MeasurableSpace α, MeasurableSpace β, MeasureTheory.I… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_ridgeMeanLearnerOn_metricLipschitzStable` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.ridgeMeanLearnerOn_metricLipschitzStable` | carriers: PseudoMetricSpace α; preds: LipschitzWith; bounds: 0 … |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_ridgeMeanLearnerOn_uniformLossStable` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.ridgeMeanLearnerOn_uniformLossStable` | bounds: 0 < r, 1 ≤ k |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_ridge_trained_learner_n_independent_near_transfer_general` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_n_independent_near_transfer_general` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_ridge_trained_learner_wasserstein1_n_independent_transfer` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_wasserstein1_n_independent_transfer` | carriers: BorelSpace α, MeasurableSpace α, MeasureTheory.IsProb… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_swapCoordMeasEquiv_apply` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.swapCoordMeasEquiv_apply` | carriers: MeasurableSpace α |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_trained_learner_coupling_near_transfer_general` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.trained_learner_coupling_near_transfer_general` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_trained_learner_stability_kl_near_transfer_general` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.trained_learner_stability_kl_near_transfer_general` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_trained_learner_stability_tv_near_transfer_general` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.trained_learner_stability_tv_near_transfer_general` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_trained_learner_wasserstein1_near_transfer` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.trained_learner_wasserstein1_near_transfer` | carriers: BorelSpace α, MeasurableSpace α, MeasureTheory.IsProb… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_uniformStability_expected_genGap_le_bounded` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.uniformStability_expected_genGap_le_bounded` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_Generative_MeasureStabilityTransfer_uniformStability_expected_genGap_le_general` | `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.uniformStability_expected_genGap_le_general` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_DeepReLUNet1D_continuous` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.DeepReLUNet1D.continuous` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_DeepReLUNet1D_evalHidden_continuous` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.DeepReLUNet1D.evalHidden_continuous` | bounds: k_2 ≤ k |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_DeepReLUNet1D_evalHidden_hasBreakpoints` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.DeepReLUNet1D.evalHidden_hasBreakpoints` | bounds: k_2 ≤ k |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_DeepReLUNet1D_hasBreakpoints` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.DeepReLUNet1D.hasBreakpoints` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_evalReLU_eq_eval_on_pm1` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.evalReLU_eq_eval_on_pm1` | preds: OpenTheory.Generative.DepthSeparationAndHierarchy.HierTr… |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_eval_eq_weightProd_mul_prod` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.eval_eq_weightProd_mul_prod` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_heightNodePair_disjoint` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair_disjoint` | bounds: k_1 < k |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_heightNodePair_sign` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair_sign` | preds: OpenTheory.Generative.DepthSeparationAndHierarchy.HierTr… |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_heightState_branch_lt` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState_branch_lt` | bounds: k_1 ≤ k |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_heightState_eq_pair` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState_eq_pair` | bounds: k_1 < k |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_heightState_eq_pos_or_neg` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState_eq_pos_or_neg` | preds: OpenTheory.Generative.DepthSeparationAndHierarchy.HierTr… |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_heightState_top` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState_top` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_heightState_walsh_structure` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState_walsh_structure` | preds: OpenTheory.Generative.DepthSeparationAndHierarchy.HierTr… |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_paramCount_eq` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.paramCount_eq` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_Generative_DepthSeparationAndHierarchy_HierTreeSpec_weightProd_sign` | `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.weightProd_sign` | preds: OpenTheory.Generative.DepthSeparationAndHierarchy.HierTr… |
| *(1580 additional unwitnessed items in `audit-view.json`)* | — | — | — |
