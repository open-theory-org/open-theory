# OpenTheory 3-View Audit Lens (Audit Toggle: ON)

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

## 1. CertifyGraph Provenance & Axiom Audit

- **Certifier Tool:** `tools/generative/CertifyGraph.lean` (`certified_by_lean=True`)
- **Kernel Modes:** reflective=`env.addDeclCore + Eq.refl true`, direct=`env.addDeclCore typed wrapper + MetaM Expr extraction`, native-compose=`MetaM multi-premise DAG abstractMVars + env.addDeclCore`
- **Audit Toggle Split:** 1587 `substantive` leaves + 43 `audit`-only leaves = 1630 total sequents (17 `inherited-true` collapsed in default frontier view)
- **Allowed Axioms:** `Classical.choice`, `Quot.sound`, `propext`
- **Observed Axioms:** `Classical.choice` (2923), `Quot.sound` (2932), `propext` (2939) (zero-axiom items: 32)
- **Unauthorized Axioms:** **NONE (0)**
- **Proof Kind Counts:** `direct-lean`=1567, `formal-countermodel`=13, `native-composed`=37, `none`=2, `reflective-deriv`=11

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
| `seq_disproved_prob_union_drop_e1` | `ctx_full` | `seq_prob_union` | `OpenTheory.Generative.disproved_probUnion_drop_e1` | `Classical.choice, Quot.sound, propext` |
| `seq_disproved_prob_union_drop_e2` | `ctx_full` | `seq_prob_union` | `OpenTheory.Generative.disproved_probUnion_drop_e2` | `Classical.choice, Quot.sound, propext` |

## 5. Isolation & Exact-Enumeration Kernel Certificates

- **Isolation Theorems:** 10
- **Enumeration & Soundness Theorems:** 12
- **Loaded Pure-Lean Manifests:** 3

## 6. Honest Scope Separation (Core General DL/SLT vs. Task-Instance Labs vs. M1 Frozen Logic)

| Scope Bucket | Total Sequents | `proved-nonvacuous` | `proved-unwitnessed` | `native-composed` | `disproved` | `proved_subset_minimal` |
|---|---:|---:|---:|---:|---:|---:|
| Core General DL / SLT (`Setting`, `Contexts`, `Bridge`, `Dynamics`, `Learning`) | 1600 | 331 | 1263 | 37 | 6 | 6 |
| Task-Instance Lab `modularaddition` (`ctx_instance_modularaddition`) | 6 | 5 | 1 | 0 | 0 | 0 |
| Task-Instance Lab `parity` (`ctx_instance_parity`) | 4 | 0 | 4 | 0 | 0 | 0 |
| M1 Frozen Logic & Isolation Foundation (`sig0`) | 20 | 9 | 0 | 0 | 7 | 3 |

## 7. Missing Minimality Countermodel Queue (Source: `lean-graph`)

- **Queued Drop-One Targets:** 356 (102 one countermodel away from sealing `proved_subset_minimal = true`)

| Remaining | Sequent ID | Context | Dropped Premise | Lean Declaration |
|---:|---|---|---|---|
| 1 | `seq_cont_meas_f` | `ctx_full` | ContinuousXY(f) | `OpenTheory.Generative.valid_contMeasF` |
| 1 | `seq_cont_meas_gf` | `ctx_full` | ContinuousXZ(compXYZ(g, f)) | `OpenTheory.Generative.valid_contMeasGF` |
| 1 | `seq_lip_cont_f` | `ctx_full` | LipschitzXY(L₁, f) | `OpenTheory.Generative.valid_lipContF` |
| 1 | `seq_lip_cont_gf` | `ctx_full` | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `OpenTheory.Generative.valid_lipContGF` |
| 1 | `auto_dag_226165d28d95a3d3` | `ctx_generative_dro` | k ≤ Fintype.card Bool | `auto_dag_226165d28d95a3d3` |
| 1 | `seq:MeasureTheory_tvDist_triangle` | `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ_1 | `MeasureTheory.tvDist_triangle` |
| 1 | `seq:OpenTheory_Probability_tvDist_map_le` | `ctx_info_theory` | Measurable f | `OpenTheory.Probability.tvDist_map_le` |
| 1 | `seq:OpenTheory_Assumptions_Instances_ModularAddition_task_deterministic` | `ctx_instance_modularaddition` | NeZero p | `OpenTheory.Assumptions.Instances.ModularAddition.task_deterministic` |
| 1 | `auto_dag_3dcf61ac41b46c0a` | `ctx_setting_bridge_near` | NeZero p | `auto_dag_3dcf61ac41b46c0a` |
| 1 | `seq:OpenTheory_Bridge_Chain_isMarkovKernel_of_deterministic` | `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic κ f | `OpenTheory.Bridge.Chain.isMarkovKernel_of_deterministic` |
| 1 | `seq:OpenTheory_Bridge_LinearityZMod_modularAddition_complete` | `ctx_setting_bridge_near` | NeZero p | `OpenTheory.Bridge.LinearityZMod.modularAddition_complete` |
| 1 | `auto_dag_1761cc02833ef223` | `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne ℓ | `auto_dag_1761cc02833ef223` |
| 1 | `seq:OpenTheory_Assumptions_Architecture_FiniteClass_countableClass` | `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass f | `OpenTheory.Assumptions.Architecture.FiniteClass.countableClass` |
| 1 | `seq:OpenTheory_Assumptions_Architecture_isProbabilityMeasure_softmaxLaw` | `ctx_setting_iid` | Nonempty α | `OpenTheory.Assumptions.Architecture.isProbabilityMeasure_softmaxLaw` |
| 1 | `seq:OpenTheory_Assumptions_Architecture_softmaxLaw_cond_singleton` | `ctx_setting_iid` | Nonempty α | `OpenTheory.Assumptions.Architecture.softmaxLaw_cond_singleton` |
| 1 | `seq:OpenTheory_Assumptions_Architecture_softmaxLaw_singleton_ne_zero` | `ctx_setting_iid` | Nonempty α | `OpenTheory.Assumptions.Architecture.softmaxLaw_singleton_ne_zero` |
| 1 | `seq:OpenTheory_Assumptions_Objective_Bounded01_nonneg` | `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | `OpenTheory.Assumptions.Objective.Bounded01.nonneg` |
| 1 | `seq:OpenTheory_Assumptions_Objective_ZeroOne_bounded01` | `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne ℓ | `OpenTheory.Assumptions.Objective.ZeroOne.bounded01` |
| 1 | `seq:OpenTheory_Assumptions_Population_Uniform_finiteSupport` | `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform μ | `OpenTheory.Assumptions.Population.Uniform.finiteSupport` |
| 1 | `seq:OpenTheory_Generative_finiteClass_countableClass_of_setting` | `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.m… | `OpenTheory.Generative.finiteClass_countableClass_of_setting` |
| 1 | `seq:OpenTheory_Generative_ge1_implies_pos` | `ctx_setting_iid` | 1 ≤ k | `OpenTheory.Generative.ge1_implies_pos` |
| 1 | `seq:OpenTheory_Generative_ge2_implies_ge1` | `ctx_setting_iid` | 2 ≤ k | `OpenTheory.Generative.ge2_implies_ge1` |
| 1 | `seq:OpenTheory_Generative_ge5_implies_ge2` | `ctx_setting_iid` | 5 ≤ k | `OpenTheory.Generative.ge5_implies_ge2` |
| 1 | `seq:OpenTheory_Generative_integrable_implies_aestronglyMeasurable` | `ctx_setting_iid` | MeasureTheory.Integrable f μ | `OpenTheory.Generative.integrable_implies_aestronglyMeasurable` |
| 1 | `seq:OpenTheory_Generative_measurable_implies_aemeasurable` | `ctx_setting_iid` | Measurable f | `OpenTheory.Generative.measurable_implies_aemeasurable` |
| 1 | `seq:OpenTheory_Generative_pos_real_implies_nonneg` | `ctx_setting_iid` | 0 < r | `OpenTheory.Generative.pos_real_implies_nonneg` |
| 1 | `seq:OpenTheory_Generative_prime_implies_ge2` | `ctx_setting_iid` | Nat.Prime k | `OpenTheory.Generative.prime_implies_ge2` |
| 1 | `seq:OpenTheory_Generative_probMeasure_implies_finiteMeasure` | `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Generative.probMeasure_implies_finiteMeasure` |
| 1 | `seq:OpenTheory_PoolRate_Claim_of_poolCheck` | `ctx_setting_iid` | OpenTheory.Checks.poolCheck k k_1 k_2 k_3 k_4 k_5 k… | `OpenTheory.PoolRate.Claim.of_poolCheck` |
| 1 | `seq:OpenTheory_PoolRate_lt_of_shiftRight_eq_zero` | `ctx_setting_iid` | k >>> k_1 = 0 | `OpenTheory.PoolRate.lt_of_shiftRight_eq_zero` |
| 1 | `seq:OpenTheory_PoolRate_tailFast_eq` | `ctx_setting_iid` | k_2 ≤ k_3 | `OpenTheory.PoolRate.tailFast_eq` |
| 1 | `seq:OpenTheory_QuantizedMLP_centre_mass_pos` | `ctx_setting_iid` | 2 ≤ k | `OpenTheory.QuantizedMLP.centre_mass_pos` |
| 1 | `seq:OpenTheory_TrajectoryGeneralization_clippedSqLoss_lipschitz` | `ctx_setting_iid` | 0 < r | `OpenTheory.TrajectoryGeneralization.clippedSqLoss_lipschitz` |
| 1 | `auto_dag_3b18a83452a174ab` | `ctx_setting_wellposed` | NeZero p | `auto_dag_3b18a83452a174ab` |
| 1 | `auto_dag_63b77edeb9eaff98` | `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting s | `auto_dag_63b77edeb9eaff98` |
| 1 | `auto_dag_7019a214af3e5671` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_7019a214af3e5671` |
| 1 | `auto_dag_73681987a8d473b7` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_73681987a8d473b7` |
| 1 | `auto_dag_745d573aa9cfb5b6` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_745d573aa9cfb5b6` |
| 1 | `auto_dag_775f2150c36417e0` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_775f2150c36417e0` |
| 1 | `auto_dag_7967e2ef1483b697` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_7967e2ef1483b697` |
| 1 | `auto_dag_7fe0f0d70bc9ad5f` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_7fe0f0d70bc9ad5f` |
| 1 | `auto_dag_80a99dc03b9d543d` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_80a99dc03b9d543d` |
| 1 | `auto_dag_cfabc694b4d47ddb` | `ctx_setting_wellposed` | NeZero p | `auto_dag_cfabc694b4d47ddb` |
| 1 | `auto_dag_e74de8555e26f8b7` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_e74de8555e26f8b7` |
| 1 | `auto_dag_f96019ce07f5220e` | `ctx_setting_wellposed` | k ≤ Fintype.card Bool | `auto_dag_f96019ce07f5220e` |
| 1 | `auto_dag_fd921167f8f43c61` | `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting s | `auto_dag_fd921167f8f43c61` |
| 1 | `seq:OpenTheory_Assumptions_RandomSize_sizeLaw_ofFixed` | `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Assumptions.RandomSize.sizeLaw_ofFixed` |
| 1 | `seq:OpenTheory_Assumptions_Sampling_CovariateShift_shifted` | `ctx_setting_wellposed` | OpenTheory.Assumptions.Sampling.CovariateShift μ κ S | `OpenTheory.Assumptions.Sampling.CovariateShift.shifted` |
| 1 | `seq:OpenTheory_Assumptions_Setting_law_eq_map` | `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.task f | `OpenTheory.Assumptions.Setting.law_eq_map` |
| 1 | `seq:OpenTheory_Assumptions_Task_Deterministic_isMarkovKernel` | `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic κ f | `OpenTheory.Assumptions.Task.Deterministic.isMarkovKernel` |
| … | *(306 additional queued items in `audit-view.json`)* | — | — | — |

## 8. Missing Tier-A Kernel Witness Queue (Source: `lean-graph`)

- **`proved-unwitnessed` Theorems Awaiting Tier-A Kernel Witness:** 1268

| Sequent ID | Context | Lean Declaration | Unmet Carriers / Predicates / Bounds |
|---|---|---|---|
| `seq:OpenTheory_Generative_AdaptContext_zeroDelta_ennRisk_eq_pretrain` | `ctx_expanded_assumptions` | `OpenTheory.Generative.AdaptContext.zeroDelta_ennRisk_eq_pretrain` | carriers: MeasurableSpace α, MeasurableSpace α_5, MeasurableSpa… |
| `seq:OpenTheory_Generative_AdaptContext_zeroDelta_eq_pretrain` | `ctx_expanded_assumptions` | `OpenTheory.Generative.AdaptContext.zeroDelta_eq_pretrain` | carriers: MeasurableSpace α, MeasurableSpace α_5, MeasurableSpa… |
| `seq:OpenTheory_Generative_AdvOnlineContext_minimaxRegret_anti_learners` | `ctx_expanded_assumptions` | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret_anti_learners` | bounds: E ⊆ E_1 |
| `seq:OpenTheory_Generative_GuardedSymmetricLabelNoise_isMarkovKernel` | `ctx_expanded_assumptions` | `OpenTheory.Generative.GuardedSymmetricLabelNoise.isMarkovKernel` | carriers: Fintype β, MeasurableSpace α, MeasurableSpace β; pred… |
| `seq:OpenTheory_Generative_GuardedSymmetricLabelNoise_isProbabilityMeasure_apply` | `ctx_expanded_assumptions` | `OpenTheory.Generative.GuardedSymmetricLabelNoise.isProbabilityMeasure_apply` | carriers: Fintype β, MeasurableSpace α, MeasurableSpace β; pred… |
| `seq:OpenTheory_Generative_ScaleContext_const_tendsto_classRisk` | `ctx_expanded_assumptions` | `OpenTheory.Generative.ScaleContext.const_tendsto_classRisk` | carriers: MeasurableSpace α_5, MeasurableSpace β, MeasurableSpa… |
| `seq:OpenTheory_Generative_scaleContext_canonical` | `ctx_expanded_assumptions` | `OpenTheory.Generative.scaleContext_canonical` | carriers: MeasurableSpace β, MeasurableSpace γ, Nonempty β; pre… |
| `seq:OpenTheory_FeatureLearningAdvantage_biasSq_reduction_lower_bound` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq_reduction_lower_bound` | bounds: 0 < r_2, 0 < r_3, 0 ≤ r |
| `seq:OpenTheory_FeatureLearningAdvantage_biasSq_strict_anti` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq_strict_anti` | bounds: 0 < r_2, 0 ≤ r, r < r_1 |
| `seq:OpenTheory_FeatureLearningAdvantage_biasSq_sub_eq` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq_sub_eq` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_FeatureLearningAdvantage_endpoint_expected_mse_eq_ridgeExpectedMSE` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.endpoint_expected_mse_eq_ridgeExpectedMSE` | carriers: Fintype α; bounds: 0 < r_1 |
| `seq:OpenTheory_FeatureLearningAdvantage_feature_learning_preactivation_shift_exact` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.feature_learning_preactivation_shift_exact` | bounds: 0 < k_1 |
| `seq:OpenTheory_FeatureLearningAdvantage_feature_learning_preactivation_sq_strict_growth` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.feature_learning_preactivation_sq_strict_growth` | bounds: 0 < OpenTheory.FeatureStep.inputEnergy f, 0 < k_1, 0 < … |
| `seq:OpenTheory_FeatureLearningAdvantage_feature_learning_signed_preactivation_shift_exact` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.feature_learning_signed_preactivation_shift_exact` | bounds: 0 < k_1 |
| `seq:OpenTheory_FeatureLearningAdvantage_feature_learning_vs_standard_shift_ratio` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.feature_learning_vs_standard_shift_ratio` | bounds: 0 < k_1, 0 < ↑k |
| `seq:OpenTheory_FeatureLearningAdvantage_frobeniusSq_residual_eq_one_sub_alignment` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.frobeniusSq_residual_eq_one_sub_alignment` | preds: OpenTheory.IsOrthoProjector |
| `seq:OpenTheory_FeatureLearningAdvantage_kernel_strict_growth_of_slope_growth` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.kernel_strict_growth_of_slope_growth` | bounds: 0 < OpenTheory.FeatureStep.inputEnergy f, 0 < k_1 |
| `seq:OpenTheory_FeatureLearningAdvantage_minRidgeObj_strict_anti` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.minRidgeObj_strict_anti` | bounds: 0 < r_2, 0 ≤ r, r < r_1 |
| `seq:OpenTheory_FeatureLearningAdvantage_minRidgeObj_sub_eq` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.minRidgeObj_sub_eq` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_FeatureLearningAdvantage_residual_projection_gap_of_alignment_growth` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.residual_projection_gap_of_alignment_growth` | preds: OpenTheory.IsOrthoProjector |
| `seq:OpenTheory_FeatureLearningAdvantage_residual_projection_strict_decrease_of_alignment_growth` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.residual_projection_strict_decrease_of_alignment_growth` | preds: OpenTheory.IsOrthoProjector; bounds: 0 < OpenTheory.frob… |
| `seq:OpenTheory_FeatureLearningAdvantage_ridgeExpectedMSE_sub_eq` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE_sub_eq` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_FeatureLearningAdvantage_ridgeWeights_objective_eq_minRidgeObj` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridgeWeights_objective_eq_minRidgeObj` | bounds: 0 < r_1 |
| `seq:OpenTheory_FeatureLearningAdvantage_ridge_mse_strict_improvement_of_kernel_growth` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridge_mse_strict_improvement_of_kernel_growth` | bounds: 0 < r_2, 0 ≤ r, r * r_4 ^ 2 < r_2 * r_3 ^ 2 |
| `seq:OpenTheory_FeatureLearningAdvantage_ridge_mse_strict_improvement_of_weighted_snr` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridge_mse_strict_improvement_of_weighted_snr` | bounds: (r_1 * (r + r_2) + r * (r_1 + r_2)) * r_4 ^ 2 < r_2 * (… |
| `seq:OpenTheory_FeatureLearningAdvantage_standard_lr_preactivation_shift_suppressed` | `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.standard_lr_preactivation_shift_suppressed` | bounds: 0 < ↑k, 0 < ↑k_1 |
| `seq:OpenTheory_MultiStepSpectralBias_multistep_kernel_growth_improves_ridge_mse` | `ctx_feature_learning` | `OpenTheory.MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse` | bounds: (1 + r * v_SpectralGap.leading) ^ (2 * k) * r_1 ≤ r_2, … |
| `seq:OpenTheory_Generative_GenLatentContext_isProbabilityMeasure_marginalGen` | `ctx_generative_dro` | `OpenTheory.Generative.GenLatentContext.isProbabilityMeasure_marginalGen` | carriers: MeasurableSpace α, MeasurableSpace β, MeasureTheory.I… |
| `seq:OpenTheory_Generative_MultiDistContext_groupEnnRisk_le_worstGroupEnnRisk` | `ctx_generative_dro` | `OpenTheory.Generative.MultiDistContext.groupEnnRisk_le_worstGroupEnnRisk` | carriers: MeasurableSpace β, MeasurableSpace γ |
| `seq:OpenTheory_Generative_MultiDistContext_singleGroup_eq_setting` | `ctx_generative_dro` | `OpenTheory.Generative.MultiDistContext.singleGroup_eq_setting` | carriers: MeasurableSpace α, MeasurableSpace α_4, MeasurableSpa… |
| `seq:OpenTheory_Generative_genLatent_encoder_canonical` | `ctx_generative_dro` | `OpenTheory.Generative.genLatent_encoder_canonical` | carriers: MeasurableSpace α, MeasurableSpace β, Nonempty β; pre… |
| `seq:OpenTheory_Generative_genLatent_reparam_marginal` | `ctx_generative_dro` | `OpenTheory.Generative.genLatent_reparam_marginal` | carriers: MeasurableSpace α, MeasurableSpace β, MeasureTheory.I… |
| `seq:OpenTheory_Generative_genMeas_canonical` | `ctx_generative_dro` | `OpenTheory.Generative.genMeas_canonical` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_Generative_multiDist_canonical` | `ctx_generative_dro` | `OpenTheory.Generative.multiDist_canonical` | carriers: MeasurableSpace β, MeasurableSpace γ, Nonempty β; pre… |
| `seq:InformationTheory_klDiv_self` | `ctx_info_theory` | `InformationTheory.klDiv_self` | carriers: MeasureTheory.SigmaFinite μ |
| `seq:MeasureTheory_tvDist_nonneg` | `ctx_info_theory` | `MeasureTheory.tvDist_nonneg` | *(awaiting Tier-A instantiation)* |
| `seq:MeasureTheory_tvDist_self` | `ctx_info_theory` | `MeasureTheory.tvDist_self` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_BinomialTail_binomCdf_mono` | `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf_mono` | bounds: k_1 ≤ k_2 |
| `seq:OpenTheory_BinomialTail_binomCdf_nonneg` | `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf_nonneg` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_BinomialTail_clopperPearson` | `ctx_info_theory` | `OpenTheory.BinomialTail.clopperPearson` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_BinomialTail_count_clopperPearson` | `ctx_info_theory` | `OpenTheory.BinomialTail.count_clopperPearson` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_BinomialTail_count_le` | `ctx_info_theory` | `OpenTheory.BinomialTail.count_le` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_BinomialTail_count_le_eq_iUnion` | `ctx_info_theory` | `OpenTheory.BinomialTail.count_le_eq_iUnion` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_BinomialTail_count_testSet_bound` | `ctx_info_theory` | `OpenTheory.BinomialTail.count_testSet_bound` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_BinomialTail_loss_eq_indicator` | `ctx_info_theory` | `OpenTheory.BinomialTail.loss_eq_indicator` | *(awaiting Tier-A instantiation)* |
| `seq:OpenTheory_BinomialTail_measurableSet_errors` | `ctx_info_theory` | `OpenTheory.BinomialTail.measurableSet_errors` | carriers: MeasurableSpace α; preds: Measurable |
| `seq:OpenTheory_BinomialTail_measureReal_cylinder` | `ctx_info_theory` | `OpenTheory.BinomialTail.measureReal_cylinder` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_BinomialTail_measureReal_mem_Icc` | `ctx_info_theory` | `OpenTheory.BinomialTail.measureReal_mem_Icc` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_BinomialTail_mem_clopperPearson_event` | `ctx_info_theory` | `OpenTheory.BinomialTail.mem_clopperPearson_event` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| `seq:OpenTheory_BinomialTail_mem_count_clopperPearson_event` | `ctx_info_theory` | `OpenTheory.BinomialTail.mem_count_clopperPearson_event` | carriers: MeasurableSpace α, MeasureTheory.IsProbabilityMeasure… |
| *(1218 additional unwitnessed items in `audit-view.json`)* | — | — | — |
