# OpenTheory 3-View Audit Lens (Audit Toggle: ON)

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

## 1. CertifyGraph Provenance & Axiom Audit

- **Certifier Tool:** `tools/generative/CertifyGraph.lean` (`certified_by_lean=True`)
- **Kernel Modes:** reflective=`env.addDeclCore + Eq.refl true`, direct=`env.addDeclCore typed wrapper + MetaM Expr extraction & alignment`, native-compose=`MetaM multi-premise DAG abstractMVars + env.addDeclCore`
- **Audit Toggle Split:** 665 `substantive` leaves + 10 `audit`-only leaves = 675 total sequents (11 `inherited-true` collapsed in default frontier view)
- **Allowed Axioms:** `Classical.choice`, `Quot.sound`, `propext`
- **Observed Axioms:** `Classical.choice` (1238), `Quot.sound` (1239), `propext` (1240) (zero-axiom items: 0)
- **Unauthorized Axioms:** **NONE (0)**
- **Proof Kind Counts:** `direct-lean`=618, `formal-countermodel`=35, `none`=11, `reflective-deriv`=11

## 2. `tier1-logical` Helpers

| Sequent ID | Context | Status | Statement | Lean Declaration | Axioms |
|---|---|---|---|---|---|
| `native_folded_ge17_implies_ge5` | `ctx_folded_modadd` | `proved-nonvacuous` | 17 ≤ p ⊢ 5 ≤ p | `OpenTheory.Specs.Generative.folded_ge17_implies_ge5` | `Classical.choice, Quot.sound, propext` |
| `native_folded_ge5_implies_ge2` | `ctx_folded_modadd` | `proved-nonvacuous` | 5 ≤ p ⊢ 2 ≤ p | `OpenTheory.Specs.Generative.folded_ge5_implies_ge2` | `Classical.choice, Quot.sound, propext` |
| `native_ge17_implies_ge5` | `ctx_relabelled_modadd` | `proved-nonvacuous` | 17 ≤ p ⊢ 5 ≤ p | `OpenTheory.Specs.Generative.ge17_implies_ge5` | `Classical.choice, Quot.sound, propext` |
| `native_ge1_implies_pos` | `ctx_setting_wellposed` | `proved-nonvacuous` | 1 ≤ n ⊢ 0 < n | `OpenTheory.Specs.Generative.ge1_implies_pos` | `Classical.choice, Quot.sound, propext` |
| `native_ge2_implies_ge1` | `ctx_relabelled_modadd` | `proved-nonvacuous` | 2 ≤ p ⊢ 1 ≤ n | `OpenTheory.Specs.Generative.ge2_implies_ge1` | `Classical.choice, Quot.sound, propext` |
| `native_ge5_implies_ge2` | `ctx_relabelled_modadd` | `proved-nonvacuous` | 5 ≤ p ⊢ 2 ≤ p | `OpenTheory.Specs.Generative.ge5_implies_ge2` | `Classical.choice, Quot.sound, propext` |
| `native_pos_real_implies_nonneg` | `ctx_setting_wellposed` | `proved-nonvacuous` | 0 < ε ⊢ 0 ≤ δ | `OpenTheory.Specs.Generative.pos_real_implies_nonneg` | `Classical.choice, Quot.sound, propext` |
| `native_prime_implies_ge2` | `ctx_relabelled_modadd` | `proved-nonvacuous` | Nat.Prime p ⊢ 2 ≤ p | `OpenTheory.Specs.Generative.prime_implies_ge2` | `Classical.choice, Quot.sound, propext` |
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
| `nseq_disproved_arch_drop_width_ge_p` | `ctx_relabelled_modadd` | *(floor boundary)* | `OpenTheory.Generative.ModArithWitnesses.countermodel_arch_drop_width_ge_p` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_bochner_junk_drop_wellposed` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.bochner_zero_junk_vs_ennRisk_top` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_circularConv_arbitrary_relabel` | `ctx_sota_architectures` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_known_group_circularConv` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_cnn_drop_locality` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_cnn_separation_drop_locality` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_covering_drop_bounded01` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_covering_drop_bounded01` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_descent_drop_safe_step` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_descent_drop_safe_step` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_certified_robust_radius` | `ctx_coupled_stability_robustness` | `nseq_adv_certified_robust_task1` | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_certified_robust_radius` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_iid_blockCorrelated` | `ctx_expanded_assumptions` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_iid_blockCorrelated` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_lr_stability_bound` | `ctx_coupled_stability_robustness` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_lr_stability_bound` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_pretrained_backbone_task2` | `ctx_expanded_assumptions` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_pretrained_backbone_task2` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_supercritical_scaling` | `ctx_expanded_assumptions` | `nseq_scaling_supercritical_tendsto_zero` | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_supercritical_scaling` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_symLabelNoise_lt_one` | `ctx_expanded_assumptions` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_symLabelNoise_lt_one` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_task2_contamination_lt_4q` | `ctx_folded_modadd` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_task2_contamination_lt_4q_div_psq` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_drop_weight_decay_positive` | `ctx_coupled_stability_robustness` | *(floor boundary)* | `OpenTheory.Generative.ExpandedWitnesses.countermodel_drop_weight_decay_positive` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_gen_drop_iid` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.disproved_gen_drop_iid` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_hoeffding_drop_bounded01` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.disproved_hoeffding_drop_bounded01` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_identifiability_drop_fullSupport` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.disproved_identifiability_drop_fullSupport` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_mlpContractive_drop_rate` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_mlpContractive_drop_rate_lt_one` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_not_identifiable_task_drop_uniform` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.not_identifiable_task_drop_uniform` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_precond_pl_drop_pl` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_preconditioned_pl_drop_pl` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_risk_le_one_drop_prob` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.disproved_risk_le_one_drop_prob` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_spectralBias_drop_gap` | `ctx_training_dynamics` | *(floor boundary)* | `OpenTheory.Generative.CoreDLWitnesses.disproved_spectralBias_drop_gap_pos` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task1_drop_contamination_small` | `ctx_relabelled_modadd` | *(floor boundary)* | `OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_contamination_small` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task1_drop_oneHot` | `ctx_relabelled_modadd` | `nseq_relabel_all_four_optimizers_gauge` | `OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_oneHot` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task1_drop_withoutReplacement_le_card` | `ctx_l3_contexts` | *(floor boundary)* | `OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_withoutReplacement_le_card` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task2_drop_coprime` | `ctx_folded_modadd` | *(floor boundary)* | `OpenTheory.Generative.ModArithWitnesses.countermodel_task2_drop_coprime` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_task2_drop_q_lt_p` | `ctx_folded_modadd` | `nseq_folded_not_left_cancel` | `OpenTheory.Generative.ModArithWitnesses.countermodel_task2_drop_q_lt_p` | `Classical.choice, Quot.sound, propext` |
| `nseq_disproved_zeroBayes_drop_deterministic` | `ctx_setting_iid` | *(floor boundary)* | `OpenTheory.Generative.disproved_zeroBayes_drop_deterministic` | `Classical.choice, Quot.sound, propext` |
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
