# OpenTheory Structural Composition Recipes vs. Logical Nesting (`R₂ ⊂ R₁`)

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

> **Separation Principle:** **Structural composition** builds new composed architectures and tasks from atomic primitives using closed combinators (`seq`, `par`, `scan`, `reparam`, `comp`) plus Lean-proved preservation rules. **Logical nesting** (`R₂ ⊂ R₁`) adds assumptions to restrict an assumption region so ceilings inherit downward without constructing a new object.

- **Recipes Source:** `lean-graph` · **Structural Recipes:** 28 (algorithm-optimizer=1, architecture=14, bridge-transfer=1, computational-cost=1, depth-composition=1, dynamics-composition=1, empirical-bridge=1, functional-analysis=1, generative-and-dro=1, hierarchical-learning=1, objective-loss=1, sampling-protocol=1, sequence-attention=1, stability-transfer=1, transfer-composition=1)
- **Logical Nesting Edges (`R₂ ⊂ R₁`):** 1831 Hasse cover inclusions across 17 contexts

## 1. Closed Structural Combinators & Preservation Rules

| Combinator | Lean Syntax Anchor | Recipes | Semantics |
|---|---|---|---|
| `seq` | `Models.Grammar.Arch.seq` | 17 | Sequential layer/block composition (f₂ ∘ f₁ with concatenated parameter ABI `ps ++ qs`) |
| `par` | `Models.Grammar.Arch.par` | 8 | Parallel branch/residual composition (`par`, `fork`, `residual`) |
| `scan` | `Models.Grammar.Arch.scan` | 3 | Fixed-horizon unrolled recurrence / trajectory scan |
| `reparam` | `Models.Grammar.Arch.reparam` | 5 | Closed parameter reindexing / weight tying / gauge reindexing (`ParamMap`) |
| `comp` | `Function.comp` | 4 | Task / map functional composition (`g ∘ f` preserving Lipschitz, continuity, measurability, sub… |
| `union` | `MeasureTheory.measure_union_le` | 0 | Shared-measure failure event union composition (`δ₁ + δ₂`) |
| `kernel-comp` | `ProbabilityTheory.Kernel.comp` | 0 | Markov kernel / pushforward data-processing composition (`klDiv` / `dataLaw`) |
| `product-coupling` | `OpenTheory.Bridge.Holds.near` | 0 | Quantitative Near-ball & coupled localization-plus-training transfer composition |

## 2. Clickable Composition Recipes (Architectures, Tasks & Multi-Step Derivations)

<details><summary><strong>[algorithm-optimizer]</strong>  (`reparam` · <code>ctx_training_dynamics</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_optimizer_weight_decay_det` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Assumptions.Grammar.OptimizerSpec.withWeightDecay_preserves_isDeterministic`

</details>

<details><summary><strong>[architecture]</strong>  (`seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_deepReLUMLP_grammar_seq` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_exact_relabelTarget`

</details>

<details><summary><strong>[architecture]</strong>  (`comp`, `seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_quadMLP_foldMod_comp` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithArchitectures.quadMLP_exact_relabelTarget`

</details>

<details><summary><strong>[architecture]</strong>  (`scan`, `seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_ssm_scan_foldMod_comp` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithArchitectures.selectiveSSM_exact_relabelTarget`

</details>

<details><summary><strong>[architecture]</strong>  (`par`, `seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_transformer_foldMod_comp` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithArchitectures.transformer_exact_relabelTarget`

</details>

<details><summary><strong>[architecture]</strong>  (`par` · <code>ctx_l3_contexts</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_arch_par_residual_piecewise_affine` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Grammar.Arch.eval_par_append`

</details>

<details><summary><strong>[architecture]</strong>  (`reparam`, `scan` · <code>ctx_l3_contexts</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_arch_scan_reparam` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Grammar.Arch.eval_scan`

</details>

<details><summary><strong>[architecture]</strong>  (`seq` · <code>ctx_l3_contexts</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_arch_seq_piecewise_affine` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Grammar.Arch.eval_seq_append`

</details>

<details><summary><strong>[architecture]</strong>  (`seq` · <code>ctx_l3_contexts</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_grammar_mlp_lipschitz_homogeneous` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Grammar.Properties.grammarMlp_piecewiseAffine`

</details>

<details><summary><strong>[architecture]</strong>  (`par`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_cayleyGNN_msg_passing` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_permutation_symmetric`

</details>

<details><summary><strong>[architecture]</strong>  (`reparam`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_circularConv_dft_comp` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.circularConv_fourier_diagonalization`

</details>

<details><summary><strong>[architecture]</strong>  (`par`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_glu_swiglu_gating` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.gluNet_half_width_of_quadMLP`

</details>

<details><summary><strong>[architecture]</strong>  (`par`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_scaledResNet_depth_comp` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_active`

</details>

<details><summary><strong>[architecture]</strong>  (`par`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_softmaxTransformer_rope_ffn` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D_orthogonal_and_relative`

</details>

<details><summary><strong>[architecture]</strong>  (`par`, `reparam` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_sparseMoE_top1_routing` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_valid_top1`

</details>

<details><summary><strong>[bridge-transfer]</strong>  (`bridge_coupling`, `par` · <code>ctx_setting_bridge_near</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_bridge_coupled_transfer` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Bridge.Generative.bridge_coupled_union_bound`

</details>

<details><summary><strong>[computational-cost]</strong>  (`cost`, `seq` · <code>ctx_cost</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_subadditive_cost_whitebox` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ruleCostComp_sound`

</details>

<details><summary><strong>[depth-composition]</strong>  (`seq`, `weight_sharing` · <code>ctx_depth_hierarchy</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_telgarsky_deep_relu_composition` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_zero_error_and_cost`

</details>

<details><summary><strong>[dynamics-composition]</strong>  (`comp`, `seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_twoStage_rep_emergence` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ModArithDynamics.nonUniform_internal_fourier_rep_emergence_task1`

</details>

<details><summary><strong>[empirical-bridge]</strong>  (`ipm_transfer`, `mcdiarmid`, `prod_coupling` · <code>ctx_setting_bridge_near</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_coupled_empirical_bridge_mcdiarmid_ipm` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee`

</details>

<details><summary><strong>[functional-analysis]</strong>  (`comp`, `seq` · <code>ctx_borel_prob</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_lipschitz_comp_borel_chain` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ruleLipComp_sound`

</details>

<details><summary><strong>[generative-and-dro]</strong>  (`dro_duality`, `markov_chain`, `pinsker` · <code>ctx_generative_dro</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_reverse_diffusion_and_group_dro` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.GenerativeModelingTheory.elbo_exact_decomposition`

</details>

<details><summary><strong>[hierarchical-learning]</strong>  (`layerwise_gd`, `residual_error_prop`, `tree_comp` · <code>ctx_depth_hierarchy</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_hierarchical_tree_layerwise_gd` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_compositional_upper_bound`

</details>

<details><summary><strong>[objective-loss]</strong>  (`comp` · <code>ctx_setting_wellposed</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_objective_regularized_nonneg` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Assumptions.Grammar.ObjectiveExpr.regularized_loss_nonneg`

</details>

<details><summary><strong>[sampling-protocol]</strong>  (`scan` · <code>ctx_expanded_assumptions</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_protocol_extensions_embedding` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Assumptions.Grammar.stream_prefix_recovers_fixed_iid`

</details>

<details><summary><strong>[sequence-attention]</strong>  (`causal_softmax_attn`, `seq` · <code>ctx_sequence_icl</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_two_layer_induction_head_composition` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn_params_independent_of_M`

</details>

<details><summary><strong>[stability-transfer]</strong>  (`bridge_transfer`, `maximal_coupling`, `stability` · <code>ctx_coupled_stability_robustness</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_empRidge_stability_maximal_coupling` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.empRidge_uniform_replaceOne_stability`

</details>

<details><summary><strong>[transfer-composition]</strong>  (`reparam`, `seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_adaptContext_task1_to_task2_transfer` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_adaptContext_zero_risk`

</details>

## 3. Logical Nesting (`R₂ ⊂ R₁`, Strictly Separate from Structural Composition)

| Context | Outer Region (`R₁`, weaker) | Inner Region (`R₂`, stronger) | Added Closure Props | Tree Edge |
|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (ω : α_5), Measurable fun p => ctx.setting.p… [0f0046] | +8 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [9fcec8] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [732f74] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | 0 < r ∧ 1 ≤ k_2 | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | 0 ≤ r | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ ∀ (… [03fda0] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure P | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | LipschitzWith 1 f | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [86b24a] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (ω : α_5), OpenTheory.Generative.CoupledStab… [9f517e] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | 0 < r ∧ 1 ≤ k | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | MeasureTheory.Integrable (fun xy => OpenTheory… [b8ed2b] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [23d5d3] | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [edc52f] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [f27a67] | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [cd61e0] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [21be0f] | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [ad1957] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | LipschitzWith 1 f | LipschitzWith 1 f ∧ 0 < r ∧ 1 ≤ k | +4 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [75f7b8] | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [9370a9] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | OpenTheory.Probability.IsCoupling μ μ_1 P ∧ Me… [4fb433] | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [8b440d] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [23d5d3] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [cc171c] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [f27a67] | +5 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [21be0f] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [75d16f] | +8 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Generative.CoupledStabilityAndRobus… [5b8cae] | +5 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [75f7b8] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Probability.IsCoupling μ μ_1 P ∧ Me… [4fb433] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [df5f88] | +9 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Generative.CoupledStabilityAndRobus… [5e0335] | +8 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Generative.CoupledStabilityAndRobus… [bbef68] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [d450d3] | +11 | `yes` |
| `ctx_coupled_stability_robustness` | 0 < r ∧ 1 ≤ k | LipschitzWith 1 f ∧ 0 < r ∧ 1 ≤ k | +3 | `non-tree` |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStabilityAndRobus… [5e0335] | OpenTheory.Generative.CoupledStabilityAndRobus… [158e93] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStabilityAndRobus… [bbef68] | OpenTheory.Generative.CoupledStabilityAndRobus… [5cb727] | +2 | `yes` |
| `ctx_depth_hierarchy` | 1 ≤ k | v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | +6 | `yes` |
| `ctx_depth_hierarchy` | 1 ≤ k | OpenTheory.Generative.DepthSeparationAndHierar… [d26fb6] | +6 | `yes` |
| `ctx_depth_hierarchy` | k_1 < k | v_HierTreeSpec.IsSignTree ∧ k_1 < k | +5 | `yes` |
| `ctx_depth_hierarchy` | r ∈ Set.Icc 0 1 | r ∈ Set.Icc 0 1 ∧ k_1 < 2 ^ k | +2 | `yes` |
| `ctx_depth_hierarchy` | k_1 ≤ k | v_HierTreeSpec.IsSignTree ∧ k_1 ≤ k | +6 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ k_1 < k | v_HierTreeSpec.IsSignTree ∧ v_Fin_1 ≠ v_Fin_2 ∧ k_1 < k | +3 | `yes` |
| `ctx_depth_hierarchy` | ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [71009a] | ∀ j < k, f_4 j ≤ 1 ∧ ∀ (ℓ : ℕ) (u v w : f ℓ),… [fc86f5] | +4 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | 1 ≤ k | +6 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | +3 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | r_2 ∈ v_Finset ∧ OpenTheory.Generative.DepthSe… [dda5e3] | +4 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | k_1 < k | +3 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | r ∈ Set.Icc 0 1 | +3 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | k_1 ≤ k | +2 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [273774] | +7 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [7910ae] | +9 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [71009a] | +6 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | r = 1 ∨ r = -1 ∧ r_1 = 1 ∨ r_1 = -1 | +3 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | +4 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | v_HierTreeSpec.IsSignTree | +4 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | OpenTheory.Generative.DepthSeparationAndHierar… [96c5b2] | +4 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | k_2 ≤ k | +3 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | v_Finset ≠ v_Finset_1 | +2 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ (x : Fin k → Bool), 0 ≤ f x | +2 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [3a6d32] | +2 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | r_1 ∈ E ∧ r_3 ∈ E ∧ r_2 ∈ E ∧ OpenTheory.Gener… [f7191f] | +7 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | v_Finset.Nonempty | +2 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [5e2633] | +5 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8b7342] | +8 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ ∀ (i : Fin (2 ^ k)… [914d62] | +2 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ k_1 < k | +4 | `non-tree` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | +8 | `non-tree` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [95def2] | +2 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ v_Fin_1 ≠ v_Fin_2 | +2 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ k_1 ≤ k | +4 | `non-tree` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f160af] | +4 | `yes` |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationAndHierar… [96c5b2] | OpenTheory.Generative.DepthSeparationAndHierar… [816bde] | +2 | `yes` |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationAndHierar… [96c5b2] | OpenTheory.Generative.DepthSeparationAndHierar… [6ebe87] | +2 | `yes` |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationAndHierar… [96c5b2] | OpenTheory.Generative.DepthSeparationAndHierar… [d26fb6] | +8 | `non-tree` |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationAndHierar… [96c5b2] | OpenTheory.Generative.DepthSeparationAndHierar… [11b0fc] | +3 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ v_Fin_1 ≠ v_Fin_2 | v_HierTreeSpec.IsSignTree ∧ v_Fin_1 ≠ v_Fin_2 ∧ k_1 < k | +5 | `non-tree` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | E ⊆ E_1 | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSymmetricLabelNoi… [661ea7] | +4 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | NeZero p | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∀ (b : Fin k → Bool), ∃ h ∈ v_Finset, ∀ (i : F… [591e95] | +3 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.ExpandedAssumptionsTheor… [03724b] | +6 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [23bfaf] | +6 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ctx.adaptLaw = ctx.pretrainSetting.law | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | v_Finset.Nonempty | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | NeZero k | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure P | +2 | `yes` |
| `ctx_expanded_assumptions` | NeZero p | NeZero q ∧ NeZero p | +2 | `yes` |
| `ctx_expanded_assumptions` | MeasureTheory.IsProbabilityMeasure P | MeasureTheory.IsProbabilityMeasure P ∧ 1 ≤ k_1 | +2 | `yes` |
| `ctx_expanded_assumptions` | MeasureTheory.IsProbabilityMeasure P | ∀ (j : Fin (n / k)), MeasureTheory.Measure.map… [686132] | +5 | `yes` |
| `ctx_expanded_assumptions` | MeasureTheory.IsProbabilityMeasure P | OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [0d623f] | +3 | `yes` |
| `ctx_feature_learning` | 0 ≤ r | (OpenTheory.Generative.ContinuousFeatureLearni… [d05380] | +10 | `yes` |
| `ctx_feature_learning` | 0 ≤ r | \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a7bff4] | +5 | `yes` |
| `ctx_feature_learning` | 0 ≤ r | 0 < r_2 ∧ r + r_2 ≤ r_1 ∧ 0 ≤ r ∧ 0 < r_3 | +4 | `yes` |
| `ctx_feature_learning` | 0 ≤ r | 0 < r_2 ∧ r * r_4 ^ 2 < r_2 * r_3 ^ 2 ∧ 0 ≤ r… [0b503b] | +5 | `yes` |
| `ctx_feature_learning` | 0 ≤ r | 0 < r_2 ∧ 0 ≤ r ∧ r < r_1 ∧ r_3 ≠ 0 | +5 | `yes` |
| `ctx_feature_learning` | 0 ≤ r | 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [f12644] | +4 | `yes` |
| `ctx_feature_learning` | 0 ≤ r | OpenTheory.Generative.ContinuousFeatureLearnin… [26bdff] | +14 | `yes` |
| `ctx_feature_learning` | 0 ≤ r | (StatLean.StatisticalLearning.sampleLaw (OpenT… [2bcb31] | +3 | `yes` |
| `ctx_feature_learning` | 0 < r | OpenTheory.Generative.ContinuousFeatureLearnin… [dc419a] | +11 | `yes` |
| `ctx_feature_learning` | 0 < r | ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [0e1945] | +6 | `yes` |
| `ctx_feature_learning` | 0 < r | (1 + r * v_SpectralGap.leading) ^ (2 * k) * r_… [0d2cdc] | +9 | `yes` |
| `ctx_feature_learning` | 0 < r | ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [ca6878] | +8 | `yes` |
| `ctx_feature_learning` | 0 < r | ∀ h ∈ v_Finset, Measurable (ℓ h) ∧ ∀ h ∈ v_Fin… [00e7ad] | +7 | `yes` |
| `ctx_feature_learning` | 0 < r | ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [7284d8] | +12 | `yes` |
| `ctx_feature_learning` | 0 < r | ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [483494] | +23 | `yes` |
| `ctx_feature_learning` | 0 < r | (OpenTheory.Generative.ContinuousFeatureLearni… [ccc4fd] | +8 | `yes` |
| `ctx_feature_learning` | 0 < r | ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [6ce646] | +3 | `yes` |
| `ctx_feature_learning` | k_2 ≤ k_1 | OpenTheory.Generative.ContinuousFeatureLearnin… [dc419a] | +12 | `non-tree` |
| `ctx_feature_learning` | ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [73c516] | ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [b8a638] | +3 | `yes` |
| `ctx_feature_learning` | 0 < r_2 ∧ r * r_4 ^ 2 < r_2 * r_3 ^ 2 ∧ 0 ≤ r… [0b503b] | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [04430a] | +7 | `yes` |
| `ctx_feature_learning` | ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [ca6878] | ∀ (x : Fin k → ZMod 2), r_4 ≤ \|OpenTheory.Gen… [2d43c8] | +5 | `yes` |
| `ctx_feature_learning` | v_ActivationFunction.σ 0 = 0 | deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [48401e] | +3 | `yes` |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatureLearnin… [ed8ce0] | OpenTheory.Generative.ContinuousFeatureLearnin… [e05479] | +3 | `yes` |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatureLearnin… [ed8ce0] | ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [483494] | +23 | `non-tree` |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatureLearnin… [ed8ce0] | (OpenTheory.Generative.ContinuousFeatureLearni… [ccc4fd] | +8 | `non-tree` |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatureLearnin… [ed8ce0] | OpenTheory.Generative.ContinuousFeatureLearnin… [97c182] | +8 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∫ (z : α), f z ∂μ = 0 ∧ v_Fin ≠ v_Fin_1 ∧ Meas… [60e26a] | +4 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | 0 ≤ r | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | 0 < r | +3 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | k_2 ≤ k_1 | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [73c516] | +7 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (r_1 : Fin k_1), OpenTheory.Generative.Spars… [8512f0] | +3 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | v_EuclideanSpace ∈ v_Submodule | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | v_ActivationFunction.σ 0 = 0 | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | Odd k_1 | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (r : Fin k_1) (j : Fin k), \|(↑k_2)⁻¹ * ∑ i,… [5dc473] | +5 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | v_Finset.card < k_1 | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (x : Fin k → ZMod 2), 0 ≤ f x | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.Generative.ContinuousFeatureLearnin… [ed8ce0] | +3 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (x : Fin k → ZMod 2), \|f x - g x\| < r ∧ ∀… [0b378c] | +3 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | r + r_2 ≠ 0 ∧ r_1 + r_2 ≠ 0 | +5 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | v_Fin ∈ v_Finset | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | v_Finset.card = k_1 | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | v_Fin_1 ∉ OpenTheory.Generative.SparseParityFe… [636c01] | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [740ebb] | +6 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | 0 < OpenTheory.Generative.ContinuousFeatureLea… [510e4c] | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (x : Fin k → ZMod 2), f x ≤ g x | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∃ i₀, v_TwoLayerNet.W₂ 0 i₀ ≠ 0 ∧ deriv v_TwoL… [c3ac9c] | +5 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [bf729f] | +5 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | 0 < r_1 | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | k_2 ≤ k | +3 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | v_MvPolynomial.totalDegree < v_Finset.card | +3 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∫ (z : α), f z ∂μ = 0 ∧ MeasureTheory.Integrab… [09b047] | +6 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | 2 ≤ v_Finset.card | +4 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [395fd5] | +3 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [b5234d] | +4 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.Generative.ContinuousFeatureLearnin… [0d33fc] | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.IsOrthoProjector v_Matrix_1 | +2 | `yes` |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatureLearnin… [e05479] | OpenTheory.Generative.ContinuousFeatureLearnin… [26bdff] | +10 | `non-tree` |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [375557] | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [2709fc] | +6 | `yes` |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [bf729f] | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [375557] | +2 | `yes` |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [bf729f] | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [eec51b] | +2 | `yes` |
| `ctx_feature_learning` | 0 < r_1 | ∑ w, g w = 1 ∧ ∑ w, g w * f_2 w ^ 2 = r_2 ^ 2… [fa8605] | +4 | `yes` |
| `ctx_feature_learning` | 0 < r_1 | (1 + r * v_SpectralGap.leading) ^ (2 * k) * r_… [0d2cdc] | +10 | `non-tree` |
| `ctx_feature_learning` | 0 < r_1 | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [2709fc] | +11 | `non-tree` |
| `ctx_feature_learning` | 0 < r_1 | ∀ h ∈ v_Finset, Measurable (ℓ h) ∧ ∀ h ∈ v_Fin… [00e7ad] | +8 | `non-tree` |
| `ctx_feature_learning` | 0 < r_1 | ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [7284d8] | +13 | `non-tree` |
| `ctx_feature_learning` | 0 < r_1 | ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [483494] | +24 | `non-tree` |
| `ctx_feature_learning` | 0 < r_1 | (OpenTheory.Generative.ContinuousFeatureLearni… [ccc4fd] | +9 | `non-tree` |
| `ctx_feature_learning` | k_2 ≤ k | OpenTheory.Generative.ContinuousFeatureLearnin… [dc419a] | +11 | `non-tree` |
| `ctx_feature_learning` | k_2 ≤ k | k_2 ≤ k ∧ 1 ≤ k_2 | +2 | `yes` |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [395fd5] | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [cd5fc0] | +3 | `yes` |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [cd5fc0] | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [04430a] | +8 | `non-tree` |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatureLearnin… [0d33fc] | OpenTheory.Generative.ContinuousFeatureLearnin… [e05479] | +4 | `non-tree` |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatureLearnin… [0d33fc] | ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [34cdac] | +12 | `yes` |
| `ctx_feature_learning` | deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [48401e] | ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [483494] | +21 | `non-tree` |
| `ctx_feature_learning` | deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [48401e] | deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [9b2f0f] | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 2 ≤ k ∧ 5… [ee3d1b] | +8 | `yes` |
| `ctx_full` | ContinuousXY(f) | ContinuousYZ(g) ∧ ContinuousXY(f) | +3 | `yes` |
| `ctx_full` | ContinuousXY(f) | LipschitzXY(L₁, f) | +1 | `yes` |
| `ctx_full` | CostLeYZ(g, B₂) | CostLeYZ(g, B₂) ∧ CostLeXY(f, B₁) | +2 | `yes` |
| `ctx_full` | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | +4 | `yes` |
| `ctx_full` | ProbLeX(E₂, δ₂) | ProbLeX(E₁, δ₁) ∧ ProbLeX(E₂, δ₂) | +2 | `yes` |
| `ctx_full` | ContinuousXZ(compXYZ(g, f)) | ContinuousYZ(g) ∧ ContinuousXY(f) | +3 | `non-tree` |
| `ctx_full` | ContinuousXZ(compXYZ(g, f)) | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | +1 | `yes` |
| `ctx_full` | MeasurableXY(f) | ContinuousXY(f) | +1 | `yes` |
| `ctx_full` | CostLeXY(f, B₁) | CostLeYZ(g, B₂) ∧ CostLeXY(f, B₁) | +2 | `non-tree` |
| `ctx_full` | LipschitzYZ(L₂, g) | LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | +6 | `non-tree` |
| `ctx_full` | LipschitzXY(L₁, f) | LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | +4 | `non-tree` |
| `ctx_full` | LipschitzXY(L₁, f) | LipschitzXY(L₁, f) ∧ ¬(LipschitzXY(L₁, f)) | +1 | `yes` |
| `ctx_full` | ⊤ (empty assumptions) | ⊥ | +1 | `yes` |
| `ctx_full` | ⊤ (empty assumptions) | CostLeYZ(g, B₂) | +1 | `yes` |
| `ctx_full` | ⊤ (empty assumptions) | ProbLeX(E₂, δ₂) | +1 | `yes` |
| `ctx_full` | ⊤ (empty assumptions) | (LipschitzXY(L₁, f) ∧ ¬(LipschitzXY(L₁, f))) | +1 | `yes` |
| `ctx_full` | ⊤ (empty assumptions) | ContinuousXZ(compXYZ(g, f)) | +2 | `yes` |
| `ctx_full` | ⊤ (empty assumptions) | MeasurableXY(f) | +1 | `yes` |
| `ctx_full` | ⊤ (empty assumptions) | CostLeXY(f, B₁) | +1 | `yes` |
| `ctx_full` | ⊤ (empty assumptions) | LipschitzYZ(L₂, g) | +1 | `yes` |
| `ctx_full` | ⊤ (empty assumptions) | ProbLeX(E₁, δ₁) | +1 | `yes` |
| `ctx_full` | ProbLeX(E₁, δ₁) | ProbLeX(E₁, δ₁) ∧ ProbLeX(E₂, δ₂) | +2 | `non-tree` |
| `ctx_generative_dro` | ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [52a53e] | ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [042c7f] | +7 | `yes` |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [40914d] | ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [042c7f] | +5 | `non-tree` |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [40914d] | InformationTheory.klDiv (OpenTheory.Generative… [d3d26f] | +5 | `yes` |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [d82318] | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [a3cbf5] | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [52a53e] | +2 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [40914d] | +4 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [d82318] | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure (ctx.toMeas… [925b45] | +6 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | Nonempty β | +2 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx.toMeas.… [19c830] | +9 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel (ctx.encoder x) | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | Nonempty α | +4 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | NeZero k | +1 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [b5c131] | +6 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [f36c7a] | +5 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [bb1ce9] | +10 | `yes` |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [a3cbf5] | (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [8de569] | +3 | `yes` |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [a3cbf5] | Nonempty β ∧ ProbabilityTheory.IsMarkovKernel… [d781da] | +3 | `yes` |
| `ctx_generative_dro` | Nonempty β | Nonempty γ ∧ Nonempty β | +2 | `yes` |
| `ctx_generative_dro` | Nonempty β | Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [3a62e9] | +6 | `yes` |
| `ctx_generative_dro` | Nonempty β | Nonempty β ∧ ProbabilityTheory.IsMarkovKernel… [d781da] | +7 | `non-tree` |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.encoder x) | MeasureTheory.IsFiniteMeasure ctx.dataLaw ∧ Pr… [51f089] | +2 | `yes` |
| `ctx_generative_dro` | Nonempty α | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [1a8515] | +9 | `yes` |
| `ctx_generative_dro` | Nonempty α | Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [3a62e9] | +4 | `non-tree` |
| `ctx_generative_dro` | Nonempty α | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [b1ae84] | +7 | `yes` |
| `ctx_generative_dro` | Nonempty α | Nonempty α ∧ MeasureTheory.IsProbabilityMeasur… [d426da] | +2 | `yes` |
| `ctx_generative_dro` | NeZero k | NeZero k ∧ 2 ≤ k | +2 | `yes` |
| `ctx_generative_dro` | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [b5c131] | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [b1ae84] | +5 | `non-tree` |
| `ctx_info_theory` | Measurable f ∧ Measurable g | ∀ (z : α), edist (f z) (g z) ≤ e ∧ Measurable… [5a148a] | +4 | `yes` |
| `ctx_info_theory` | Measurable f ∧ Measurable g | ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheory.IsPro… [624bb4] | +16 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | μ Set.univ = μ_1 Set.univ ∧ MeasureTheory.IsPr… [6c3c00] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | +11 | `yes` |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [5ca786] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [462377] | +5 | `yes` |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [5ca786] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [9fd876] | +8 | `yes` |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [5ca786] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [07c32f] | +9 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [e1ba94] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [9fd876] | +5 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.population ∧… [88211a] | MeasureTheory.IsFiniteMeasure s_1.population ∧… [99d87b] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.population ∧… [88211a] | MeasureTheory.IsFiniteMeasure s_1.population ∧… [c28bf0] | +3 | `yes` |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Measurable (ℓ x) | +3 | `yes` |
| `ctx_info_theory` | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [fd00f9] | LipschitzWith c f ∧ OpenTheory.Probability.was… [5b7388] | +2 | `yes` |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Measurable (ℓ x) | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | +3 | `yes` |
| `ctx_info_theory` | ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun ω =>… [e9ff43] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [462377] | +5 | `non-tree` |
| `ctx_info_theory` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ_1 | +1 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | Function.Injective f | +2 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure s_1.population ∧… [88211a] | +3 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | k ≤ k_1 | +2 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 | +3 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | 0 < k_3 ∧ k_2 ≤ k_3 | +3 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | Measurable (ℓ x) | +2 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | r ∈ Set.Icc 0 1 | +2 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | MeasurableSet E | +2 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure μ_1 | +2 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ | +2 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | OpenTheory.Probability.IsCoupling μ μ_1 P | +4 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | NeZero k | +7 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | Measurable f | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ ProbabilityT… [89253e] | ProbabilityTheory.IsMarkovKernel κ_1 ∧ Measure… [ffbbb0] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | MeasureTheory.IsFiniteMeasure μ ∧ ProbabilityT… [89253e] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | MeasureTheory.IsFiniteMeasure μ ∧ Measurable f… [4919b7] | +3 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | μ Set.univ = μ_1 Set.univ ∧ MeasureTheory.IsFi… [38d6cf] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | MeasurableSet E ∧ MeasureTheory.IsFiniteMeasur… [663d56] | +3 | `yes` |
| `ctx_info_theory` | Measurable (ℓ x) | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Measurable (ℓ x) | +4 | `non-tree` |
| `ctx_info_theory` | MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [e1ba94] | +12 | `yes` |
| `ctx_info_theory` | MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 ∧… [ed0982] | +3 | `yes` |
| `ctx_info_theory` | r ∈ Set.Icc 0 1 | r ∈ Set.Icc 0 1 ∧ k_1 ≤ k_2 | +2 | `yes` |
| `ctx_info_theory` | MeasurableSet E | MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | +5 | `yes` |
| `ctx_info_theory` | MeasurableSet E | MeasurableSet E ∧ MeasureTheory.IsFiniteMeasur… [663d56] | +8 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ_1 | MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | +6 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ_1 | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | +5 | `yes` |
| `ctx_info_theory` | ∀ (z : α), edist (f z) (g z) ≤ e ∧ Measurable… [5a148a] | ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [2d1527] | +13 | `yes` |
| `ctx_info_theory` | ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheory.IsPro… [624bb4] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [07c32f] | +5 | `non-tree` |
| `ctx_info_theory` | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [c1a14b] | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [fd00f9] | +3 | `yes` |
| `ctx_info_theory` | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [c1a14b] | ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [2d1527] | +5 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | +6 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Probability.IsCoupling μ μ_1 P ∧ Me… [67492f] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | +5 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Probability.tvDist (MeasureTheory.M… [d85e0e] | +6 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | ∀ (z : α), edist (f z) (g z) ≤ e ∧ Measurable… [5a148a] | +6 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.BinomialTail.count E v_Sample ≤ k ∧… [cb43c7] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | +10 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | +7 | `non-tree` |
| `ctx_info_theory` | OpenTheory.Probability.IsCoupling μ μ_1 P | OpenTheory.Probability.IsCoupling μ μ_1 P ∧ Me… [67492f] | +3 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Proba… [55b6cc] | ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheory.IsPro… [624bb4] | +6 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [3674d9] | +3 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | ∀ (x_2 y : α), edist x_2 y ≤ e ∧ MeasureTheory… [b5d5e2] | +3 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | ∀ t < k, InformationTheory.klDiv ((OpenTheory.… [793ebc] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [5ca786] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | ∀ (x : α), μ {x} ≠ 0 → μ_1 {x} ≠ 0 ∧ MeasureTh… [87301c] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | Measurable fun p => edist p.1 p.2 ∧ MeasureThe… [2975f1] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [e1ba94] | +7 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun ω =>… [e9ff43] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | ∀ (x : α), f x ≤ 1 ∧ ∀ (x : α), 0 ≤ f x ∧ Meas… [2a9787] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | ∀ (ω : α), e ≤ f ω + g ω ∧ MeasureTheory.IsPro… [f2514e] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | LipschitzWith c f ∧ ∀ (x : α), \|f x\| ≤ r ∧ M… [5f49b8] | +3 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [c1a14b] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Proba… [55b6cc] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | ∀ (x : α), 0 ≤ f x ∧ f x ≤ r ∧ MeasureTheory.I… [15db36] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | ∀ (x : α), f x ≤ r ∧ ∀ (x : α), 0 ≤ f x ∧ Meas… [4f4d5e] | +6 | `yes` |
| `ctx_info_theory` | NeZero k | NeZero k ∧ ∀ (j : Fin k_3), 0 ≤ g j | +2 | `yes` |
| `ctx_info_theory` | NeZero k | NeZero k ∧ 0 ≤ r | +3 | `yes` |
| `ctx_info_theory` | Measurable f | Measurable f ∧ Measurable g | +2 | `yes` |
| `ctx_info_theory` | Measurable f | ∀ (x : α), f x ≤ 1 ∧ ∀ (x : α), 0 ≤ f x ∧ Meas… [2a9787] | +15 | `non-tree` |
| `ctx_info_theory` | Measurable f | MeasureTheory.IsFiniteMeasure s_1.population ∧… [c28bf0] | +4 | `non-tree` |
| `ctx_info_theory` | Measurable f | MeasureTheory.IsFiniteMeasure μ ∧ Measurable f… [4919b7] | +8 | `non-tree` |
| `ctx_info_theory` | Measurable f | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [c1a14b] | +14 | `non-tree` |
| `ctx_info_theory` | Measurable f | ∀ (x : α), 0 ≤ f x ∧ f x ≤ r ∧ MeasureTheory.I… [15db36] | +14 | `non-tree` |
| `ctx_info_theory` | Measurable f | ∀ (x : α), f x ≤ r ∧ ∀ (x : α), 0 ≤ f x ∧ Meas… [4f4d5e] | +16 | `non-tree` |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ OpenTheory.… [c53ef2] | +4 | `yes` |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ r < StatLea… [d73887] | +5 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p ∧ ¬q ∣ p | NeZero q ∧ NeZero p ∧ ¬q ∣ p ∧ 1 < p | +3 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 5 ≤ p ∧ Na… [766190] | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [5a0e3d] | +6 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ OpenTheory.Assumptions.Instances.Fo… [a52fc9] | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero p | NeZero p ∧ OpenTheory.Assumptions.Population.Uniform P | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero p | NeZero p ∧ OpenTheory.Assumptions.Instances.Fo… [d699e7] | +4 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero p | NeZero q ∧ NeZero p | +24 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p ∧ p ≤ q | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.I… [b19d10] | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ ¬q ∣ p | +6 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ q ≤ p | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p | Odd p ∧ NeZero q ∧ NeZero p | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ p ≤ q | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ 1 ≤ k | +5 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p | OpenTheory.Assumptions.Instances.FoldedModular… [bee126] | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ q < p | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | +12 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | +13 | `non-tree` |
| `ctx_instance_foldedmodularaddition` | ⊤ (empty assumptions) | 3 ≤ p | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | ⊤ (empty assumptions) | NeZero p | +2 | `yes` |
| `ctx_instance_foldedmodularaddition` | ⊤ (empty assumptions) | Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | +4 | `yes` |
| `ctx_instance_foldedmodularaddition` | NeZero q ∧ NeZero p ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime q ∧ q < p | +1 | `yes` |
| `ctx_instance_relabelledmodularaddition` | ⊤ (empty assumptions) | NeZero p | +12 | `yes` |
| `ctx_instance_relabelledmodularaddition` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Instances.RelabelledMod… [016fd0] | +2 | `yes` |
| `ctx_instance_relabelledmodularaddition` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Instances.RelabelledMod… [b6ecc0] | +2 | `yes` |
| `ctx_instance_relabelledmodularaddition` | ⊤ (empty assumptions) | ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [f91e3e] | +3 | `yes` |
| `ctx_instance_relabelledmodularaddition` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Instances.RelabelledMod… [4d87cd] | +2 | `yes` |
| `ctx_instance_relabelledmodularaddition` | NeZero p | NeZero p ∧ s_1 ∈ OpenTheory.Assumptions.Instan… [f95056] | +9 | `yes` |
| `ctx_instance_relabelledmodularaddition` | NeZero p | NeZero p ∧ 3 ≤ p | +2 | `yes` |
| `ctx_instance_relabelledmodularaddition` | NeZero p | NeZero p ∧ k ≤ p * p ∧ 1 ≤ k | +3 | `yes` |
| `ctx_instance_relabelledmodularaddition` | NeZero p | ∀ (b : ZMod p), b ≠ z_1 → OpenTheory.Assumptio… [edf974] | +3 | `yes` |
| `ctx_instance_relabelledmodularaddition` | NeZero p | ∀ (b : ZMod p), OpenTheory.Assumptions.Instanc… [6c3da5] | +3 | `yes` |
| `ctx_instance_relabelledmodularaddition` | OpenTheory.Assumptions.Instances.RelabelledMod… [b6ecc0] | OpenTheory.Assumptions.Instances.RelabelledMod… [1c80fe] | +2 | `yes` |
| `ctx_instance_relabelledmodularaddition` | OpenTheory.Assumptions.Instances.RelabelledMod… [b6ecc0] | NeZero p ∧ s_1 ∈ OpenTheory.Assumptions.Instan… [f95056] | +19 | `non-tree` |
| `ctx_l3_contexts` | v_MLP.first.bias = 0 ∧ v_MLP.second.bias = 0 [e2a7b1] | v_MLP.first.bias = 0 ∧ v_MLP.second.bias = 0 ∧ 0 < r | +2 | `yes` |
| `ctx_l3_contexts` | v_List.length = k | OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [a6f8c4] | +3 | `yes` |
| `ctx_l3_contexts` | v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k), (f i).bias = 0 | v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k), (f i).b… [4b2c4e] | +3 | `yes` |
| `ctx_l3_contexts` | ∀ (i : Fin k), (f i).bias = 0 | v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k), (f i).bias = 0 | +2 | `yes` |
| `ctx_l3_contexts` | ∀ (i : Fin k), (f i).bias = 0 | ∀ (i : Fin k), (f i).bias = 0 ∧ 0 < r | +2 | `yes` |
| `ctx_l3_contexts` | ∀ (i : Fin k), (f i).bias = 0 ∧ 0 < r | v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k), (f i).b… [4b2c4e] | +3 | `non-tree` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Activation… [0dc0ca] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_MLP.first.bias = 0 ∧ v_MLP.second.bias = 0 [e2a7b1] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.GrammarMLP… [cbc8f0] | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.GatedMLP v… [1a164a] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Transforme… [abf608] | +6 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.DeepMLP v_… [9d7960] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | k_2 > 0 ∧ k > 0 ∧ OpenTheory.Assumptions.Archi… [64b17f] | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.SingleHead v_Arch f | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [dc4087] | +7 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∃ decode, ∀ (θ : α), f θ = (OpenTheory.Grammar… [5af2a7] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_List.length = k | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.LSTM k k_1 k_2 f | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [d73839] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∃ decode, ∀ (θ : α), f θ = (OpenTheory.Grammar… [f85a73] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (t : ℕ) (h : Fin t → α × β), ctx.learner t h = x | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | k_1 > 0 ∧ k_3 > 0 ∧ OpenTheory.Assumptions.Arc… [b58b9f] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Grammar.Properties.IsPiecewiseAffin… [d78bbf] | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_LinearSpec.bias = 0 | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.HeadsEq k v_Arch f | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedContaminated P Q e S | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (i : Fin k), (f i).bias = 0 | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.ResidualMLP k k_1 f | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | k_1 > 0 ∧ OpenTheory.Assumptions.Architecture.… [bd8cf6] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel κ | +1 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.CausalAtte… [8819ed] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (θ : α), (g θ).second.bias = 0 ∧ ∀ (θ : α),… [002029] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSelectionBiased P f S | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∃ decode, ∀ (θ : α), f θ = (OpenTheory.Grammar… [120546] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.CausalAtte… [1281ba] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_Tensor_3 = 0 | +1 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.coupledDatasets | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Grammar.Properties.IsPositivelyHomo… [efc118] | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Activation… [c8900e] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [962d84] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Exact.InBox v_Box v_Tensor ∧ OpenTh… [298b22] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∃ hstar ∈ v_Finset, ∀ (t : Fin k), hstar (f ↑t… [48aae3] | +6 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (θ : α), (g θ).first.bias = 0 ∧ ∀ (θ : α), f… [fd658c] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [63a507] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.HeadsEqPac… [9fd40c] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.GRU k k_1 k_2 f | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_MLP.first.bias = 0 ∧ v_MLP.second.bias = 0 [07a478] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_Tensor_1 = 0 | +1 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.stream | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.RNN k k_1… [c8630d] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (θ : α), (f_2 θ).bias = 0 ∧ ∀ (θ : α), f θ =… [79d9a3] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.SingleHead… [56aee4] | +2 | `yes` |
| `ctx_l3_contexts` | ProbabilityTheory.IsMarkovKernel κ | OpenTheory.Generative.GuardedWithoutReplacemen… [1147a8] | +2 | `yes` |
| `ctx_l3_contexts` | v_Tensor_3 = 0 | v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | +2 | `yes` |
| `ctx_l3_contexts` | v_Tensor_1 = 0 | v_Tensor_1 = 0 ∧ v_Tensor_3 = 0 | +3 | `yes` |
| `ctx_l3_contexts` | v_Tensor_1 = 0 | v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | +2 | `non-tree` |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.RNN k k_1… [c8630d] | OpenTheory.Assumptions.Architecture.RNN k k_1… [9a58af] | +2 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Assumptions.Sampling.WithoutReplace… [ce2806] | OpenTheory.Assumptions.Sampling.WithoutReplace… [b9ace2] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ q ≤ p | NeZero q ∧ NeZero p ∧ q ≤ p ∧ ↑q * ↑q * Real.l… [8894cc] | +7 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ q ≤ p | NeZero q ∧ NeZero p ∧ q ≤ p ∧ 0 < r ∧ ↑q * Rea… [67d82b] | +6 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ q ≤ p | NeZero q ∧ NeZero p ∧ q ≤ p ∧ 2 ≤ q | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ q ≤ p | NeZero q ∧ NeZero p ∧ q ≤ p ∧ π_1 ≠ π_2 | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | s ∈ OpenTheory.Bridge.RetaskBound (OpenTheory.… [779d17] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ f ∈ OpenTheory.Assumptio… [1bc08e] | NeZero q ∧ NeZero p ∧ f ∈ OpenTheory.Assumptio… [08a565] | +15 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Assumptions.Sampling.WithoutReplace… [47ea0e] | OpenTheory.Assumptions.Sampling.WithoutReplace… [ce2806] | +16 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Assumptions.Sampling.WithoutReplace… [47ea0e] | OpenTheory.Assumptions.Sampling.WithoutReplace… [2a00e0] | +2 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Assumptions.Sampling.WithoutReplace… [47ea0e] | OpenTheory.Assumptions.Sampling.WithoutReplace… [6780a1] | +4 | `yes` |
| `ctx_relabelled_modadd` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [6b8b7c] | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [40c57f] | +4 | `yes` |
| `ctx_relabelled_modadd` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [6b8b7c] | MeasureTheory.IsProbabilityMeasure μ_1 ∧ e ≤ 1… [bc646c] | +2 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Assumptions.Sampling.WithoutReplace… [2a00e0] | OpenTheory.Assumptions.Sampling.WithoutReplace… [5f688c] | +9 | `yes` |
| `ctx_relabelled_modadd` | 0 ≤ r | NeZero p ∧ f ∈ OpenTheory.Assumptions.Instance… [f47a6d] | +156 | `yes` |
| `ctx_relabelled_modadd` | 0 ≤ r | 0 ≤ r ∧ r ≤ 1 | +2 | `yes` |
| `ctx_relabelled_modadd` | 0 ≤ r | NeZero q ∧ NeZero p ∧ f ∈ OpenTheory.Assumptio… [08a565] | +222 | `non-tree` |
| `ctx_relabelled_modadd` | 0 ≤ r | NeZero p ∧ OpenTheory.Instances.ModArith.Robus… [09977e] | +156 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ OpenTheory.Generative.RelabelledMod… [b53092] | NeZero q ∧ NeZero p ∧ OpenTheory.Generative.Re… [488a21] | +53 | `yes` |
| `ctx_relabelled_modadd` | Real.log ((∑ c, ∑ j, (0 - 1 / (1 + r_1) * Open… [11db30] | Real.log ((∑ c, ∑ j, (0 - 1 / (1 + r_1) * Open… [3d1b22] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ z ≠ z_1 | NeZero p ∧ 6 ≤ p ∧ z ≠ z_1 | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ z ≠ z_1 | OpenTheory.Assumptions.Sampling.WithoutReplace… [5f688c] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ z ≠ z_1 | NeZero p ∧ z ≠ z_1 ∧ 5 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r… [f6ece6] | NeZero q ∧ NeZero p ∧ r ≤ 1 / 2 ∧ r_3 < 1 / 2… [89067b] | +63 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ 0… [26d566] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [607a45] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ 0… [26d566] | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ r… [730213] | +12 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 1 ≤ q ∧ 2 ≤ p | NeZero q ∧ NeZero p ∧ r ≤ 1 / 2 ∧ 0 < r_2 ∧ 1… [761f05] | +13 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 1 ≤ q ∧ 2 ≤ p | NeZero q ∧ NeZero p ∧ 0 < r * (1 + r_1) ∧ 0 <… [72baff] | +12 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | NeZero p ∧ 2 ≤ p | +159 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 3 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [6b8b7c] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 0 ≤ r | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | Nonempty β ∧ e ≤ 1 | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 2 ≤ p | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | Nat.Prime k ∧ k < p | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 1 ≤ r ∧ MeasurableSet E ∧ MeasureTheory.IsProb… [236d68] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | v_String ∈ OpenTheory.Bridge.Instances.ModArit… [5ca419] | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [6f9fe9] | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedContaminated P Q e S | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSymmetricLabelNoi… [e8cdaf] | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | v_TwoLayerFactorState.b x = √(f x) ∧ v_TwoLaye… [414e28] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | NeZero p | +153 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | NeZero k | +9 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 5 ≤ k ∧ Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | +5 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | MeasurableSet {x \| ∀ (i : Fin n), f (x i) = g… [9c1709] | +5 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 0 ≤ r_1 | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ᶠ (p : ℕ) in Filter.atTop, ↑(f p) ≤ ↑p / 24 *… [51320e] | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 1 ≤ k | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 0 < k ∧ k_1 ≤ k ∧ k_2 ≤ k | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 2 ≤ k | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 2 * k_1 ≤ k * k ∧ 8 ≤ k | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 12 ≤ k ∧ 2 * k_1 ≤ k * k | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | NeZero q ∧ Differentiable ℝ f | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | k_2 ≤ k * k ∧ 2 * (3 * k - 3) - 6 ≤ k_2 ∧ 6 ≤ k | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 0 < r | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ q ≤ p ∧ 2 ≤ q | ∀ (a b : ZMod p), OpenTheory.Generative.Couple… [2288fe] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ q ≤ p ∧ 2 ≤ q | NeZero q ∧ NeZero p ∧ q ≤ p ∧ 2 ≤ p ∧ 2 ≤ q | +12 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ OpenTheory.Generative.GuardedSymmet… [641c63] | NeZero q ∧ OpenTheory.Generative.GuardedSymmet… [a7fe13] | +25 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ OpenTheory.Generative.GuardedSymmet… [641c63] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [dd6925] | +24 | `yes` |
| `ctx_relabelled_modadd` | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod p), (∀… [f95923] | OpenTheory.Assumptions.Sampling.WithoutReplace… [b9ace2] | +5 | `non-tree` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSelectionBiased (… [d5f084] | OpenTheory.Generative.GuardedSelectionBiased (… [7f1921] | +16 | `yes` |
| `ctx_relabelled_modadd` | ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [6f9fe9] | ∀ᶠ (p : ℕ) in Filter.atTop, ↑(g p) ≤ ↑p / 24 *… [2ffdfb] | +2 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSelectionBiased (… [d3496b] | OpenTheory.Generative.GuardedSelectionBiased (… [e61d85] | +13 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedContaminated (Ope… [b2ef18] | OpenTheory.Generative.GuardedContaminated (Ope… [8b60cd] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 2 ≤ p ∧ 2 ≤ q ∧ q < p | NeZero q ∧ NeZero p ∧ r ≤ 1 / 2 ∧ r_3 < 1 / 2… [89067b] | +13 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [a9c579] | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [1d9cec] | +36 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [e8cdaf] | OpenTheory.Generative.GuardedSymmetricLabelNoi… [6bf783] | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ ↑… [9bcf30] | +66 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ 0… [26d566] | +71 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [4b857b] | +72 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ ↑n ≤ ↑p /… [ef034b] | +68 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [30b8cc] | +68 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1… [ef9d7d] | +15 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p | ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [cb9c42] | +68 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 1 ≤ k | ∀ (i : Fin k), ∑ c, (f i).2 c ^ 2 ≤ 1 ∧ ∀ (c :… [9dadb8] | +11 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 1 ≤ k | OpenTheory.Generative.ExpandedAssumptionsTheor… [4fff8e] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 1 ≤ k | NeZero p ∧ 2 * p ≤ k_1 ∧ 1 ≤ k | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 1 ≤ k | NeZero q ∧ NeZero p ∧ 1 ≤ k | +53 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r * (1 + r_1) ∧ 0 < r_2 ∧ r * (… [3c7d4d] | NeZero q ∧ NeZero p ∧ 0 < r * (1 + r_1) ∧ 0 <… [72baff] | +65 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r * (1 + r_1) ∧ 0 < r_2 ∧ r * (… [3c7d4d] | Real.log ((∑ c, ∑ j, (0 - 1 / (1 + r_1) * Open… [11db30] | +9 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r * (1 + r_1) ∧ 0 < r_2 ∧ r * (… [3c7d4d] | NeZero q ∧ Real.log ((∑ y, ∑ j, (0 - 1 / (1 +… [814c11] | +60 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 17 ≤ p ∧ 0 < r ∧ r ≤ 1 | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ 0… [26d566] | +69 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 17 ≤ p ∧ 0 < r ∧ r ≤ 1 | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1… [ef9d7d] | +13 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ ∀ (a b c : ZMod p), OpenTheory.Gene… [a3a0d7] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | OpenTheory.Assumptions.Sampling.WithoutReplace… [47ea0e] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ k_1 ≤ k | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 8 * OpenTheory.Generative.FiniteWit… [d07afc] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ ∀ (s : Fin (4 * p)), ↑s < 2 * p → f… [c31247] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ OpenTheory.Generative.RelabelledMod… [b53092] | +8 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ z ≠ z_1 | +8 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ ↑k * (6 / ↑p) ≤ Real.log ↑(Nat.card… [3c3859] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (a b : ZMod p), OpenTheory.Generative.Relabe… [f6d686] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 1 ≤ k | +8 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [851a59] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [3daa0c] | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | OpenTheory.Generative.RelabelledModAddNeural.P… [9f5e5e] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 2 ≤ p | +9 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ ∀ (a b c : ZMod p), ∑ j, ℓ c j * ℓ_… [995d33] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ OpenTheory.Generative.GuardedSymmet… [0aabb4] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | OpenTheory.Assumptions.Sampling.WithoutReplace… [168d61] | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 4 ≤ p | +6 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | OpenTheory.Generative.GuardedSelectionBiased (… [2ce606] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (b : ZMod p), v_SparseMoE.route (z, b) = {v_… [6c9870] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (k : Fin p), v_TwoLayerFactorState.b (OpenTh… [eb2e23] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (i : Fin k), f i ∉ OpenTheory.Generative.Rel… [8500c5] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero q ∧ NeZero p | +51 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ f ∈ OpenTheory.Assumptions.Instance… [6b626e] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (π : Equiv.Perm (ZMod p)), e ≤ (f π) {d \| 2… [4ae4a0] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ r + (↑p - 1) * r_1 ≠ 0 ∧ r ≠ r_1 | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (i : ZMod p), \|g i\| ≤ 1 / (50 * ↑p) ∧ NeZe… [5c3c0a] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 2 * 3 ^ 14 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 0 < r | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 0 ≤ r_1 | +7 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (u : ℝ), HasDerivAt f (g u) u ∧ NeZero p | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ ↑v_Fin ≠ 0 | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero k ∧ NeZero p | +11 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [54ecb2] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 6 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ z ≠ π 0 | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ r_1 ≠ 0 | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ Nat.Prime p | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | OpenTheory.Instances.ModArith.Robustness.l2Nor… [6eb016] | +1 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [16862f] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ ∀ (i : Fin k), v_LTISSM.A_diag i =… [57eeca] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ OpenTheory.Instances.ModArith.Robus… [09977e] | +5 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p | ∀ (a b c : ZMod p), ∑ j, ℓ c j * ℓ_1 (a, b) j… [9b0977] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ ∀ (a b c : ZMod p), OpenTheory.Gene… [0efe57] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | OpenTheory.Bridge.Instances.ModArith.TransferA… [33921a] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ 2 ≤ k ∧ 2 * p ≤ k_1 | +8 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ ∃ f_1 ∈ OpenTheory.Assumptions.Inst… [fa8fb8] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p | NeZero p ∧ Nat.Prime p ∧ 5 ≤ p | +1 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.RelabelledModAddNeural.P… [9f5e5e] | NeZero q ∧ OpenTheory.Generative.RelabelledMod… [0c3973] | +52 | `yes` |
| `ctx_relabelled_modadd` | NeZero k | NeZero k ∧ NeZero p | +155 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero k | NeZero k ∧ 2 ≤ k | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | NeZero p ∧ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r… [f6ece6] | +10 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | OpenTheory.Generative.ExpandedAssumptionsTheor… [9c846c] | +16 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | OpenTheory.Generative.GuardedContaminated (Ope… [b2ef18] | +6 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | NeZero p ∧ r ≤ 1 / 2 ∧ 0 < r_2 ∧ r * (1 + r_1)… [a77907] | +12 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | OpenTheory.Generative.GuardedSelectionBiased (… [e61d85] | +11 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | NeZero p ∧ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (… [05bad3] | +6 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | NeZero p ∧ r ≠ 0 ∧ 2 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | NeZero q ∧ NeZero p ∧ 2 ≤ p | +53 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | NeZero p ∧ 8 * ↑p * Real.log (4 * ↑p / r) ≤ r_… [e56cb9] | +6 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | NeZero p ∧ 2 ≤ p ∧ 0 < r ∧ r < r_1 | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p | ∀ (a b : ZMod p), OpenTheory.Generative.Couple… [a6e444] | +2 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.ExpandedAssumptionsTheor… [4fff8e] | OpenTheory.Generative.ExpandedAssumptionsTheor… [9c846c] | +15 | `non-tree` |
| `ctx_relabelled_modadd` | 2 ≤ k ∧ k_2 ≤ k * k ∧ 2 * (2 * k - 1) - 2 ≤ k_2 | 2 ≤ k ∧ k_2 ≤ k * k ∧ 2 * (2 * k - 1) - 2 ≤ k_… [bae114] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 2 ≤ q ∧ q < p | NeZero q ∧ NeZero p ∧ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 2 ≤ q ∧ q < p | NeZero q ∧ NeZero p ∧ 2 ≤ p ∧ 2 ≤ q ∧ q < p | +12 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r * (1 + r_1) ∧ r * (1 + r_1) <… [249826] | Real.log ((∑ c, ∑ j, (0 - 1 / (1 + r_1) * Open… [11db30] | +9 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r * (1 + r_1) ∧ r * (1 + r_1) <… [249826] | NeZero q ∧ Real.log ((∑ y, ∑ j, (0 - 1 / (1 +… [814c11] | +60 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ ∀ (a b c : ZMod p), ∑ j, ℓ c j * ℓ_… [995d33] | NeZero p ∧ ∀ (a b c : ZMod p), ∑ j, ℓ c j * ℓ_… [aced21] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ OpenTheory.Generative.GuardedSymmet… [0aabb4] | OpenTheory.Generative.GuardedSymmetricLabelNoi… [65d685] | +14 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ OpenTheory.Generative.GuardedSymmet… [0aabb4] | NeZero p ∧ ∀ (d : StatLean.StatisticalLearning… [d7f1c7] | +8 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (… [05bad3] | OpenTheory.Assumptions.Sampling.WithoutReplace… [ce2806] | +4 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (… [05bad3] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod p), (∀… [f95923] | +3 | `yes` |
| `ctx_relabelled_modadd` | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [607a45] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [8df7a8] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ q ≤ p ∧ ↑q * ↑q * Real.l… [8894cc] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ r ≤ 1 / 2 ∧ r_3 < 1 / 2… [89067b] | +27 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 0 < r ∧ Na… [ebeaec] | +18 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 0 < r ∧ Na… [424598] | +17 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ q ≤ p ∧ 0 < r ∧ ↑q * Rea… [67d82b] | +5 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ r ≤ 1 / 2 ∧ 0 < r_2 ∧ 1… [761f05] | +22 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ 0… [26d566] | +20 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | OpenTheory.Generative.GuardedContaminated (Ope… [8c39d7] | +24 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [4b857b] | +21 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | OpenTheory.Generative.GuardedSelectionBiased (… [d5f084] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ 144 * q < p ∧ Nat.Prime… [7f7896] | +7 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | OpenTheory.Generative.GuardedWithoutReplacemen… [b69f1d] | +17 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | ∀ (y : ZMod q) (j : Fin (2 * p)), OpenTheory.G… [09cadf] | +18 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ r * (1 + r_1) < 1 ∧ Real… [0406e8] | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [2678f5] | +19 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [dd6925] | +22 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | ∀ (k : Fin p), v_TwoLayerFactorState.a k ≤ r_2… [b92c5e] | +17 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ (OpenTheory.Probability.… [b99aa5] | +6 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | OpenTheory.Generative.GuardedContaminated (Ope… [cc1b07] | +22 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ ∀ (a b s : ZMod p), ℓ (a… [f6dd62] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 4 ≤ p | NeZero p ∧ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 4 ≤ p | NeZero q ∧ NeZero p ∧ 4 ≤ p | +52 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSelectionBiased (… [2ce606] | OpenTheory.Generative.GuardedSelectionBiased (… [61923b] | +11 | `yes` |
| `ctx_relabelled_modadd` | 0 ≤ r_1 | NeZero p ∧ 0 ≤ r_1 | +157 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ π_1 ≠ π_2 | NeZero q ∧ NeZero p ∧ q ≤ p ∧ π_1 ≠ π_2 | +4 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ z ≠ z_1 ∧… [0352d5] | OpenTheory.Generative.GuardedSelectionBiased (… [421ec7] | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ z ≠ z_1 ∧… [0352d5] | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [1d9cec] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 2 ≤ p | NeZero q ∧ NeZero p ∧ 1 ≤ q ∧ 2 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 2 ≤ p | NeZero q ∧ NeZero p ∧ 2 ≤ p ∧ 2 ≤ q ∧ q < p | +7 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 2 ≤ p | NeZero q ∧ NeZero p ∧ q ≤ p ∧ 2 ≤ p ∧ 2 ≤ q | +8 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 2 ≤ p | NeZero q ∧ NeZero p ∧ f ∈ OpenTheory.Assumptio… [91186a] | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ ↑n ≤ ↑p *… [609267] | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [c09f56] | +3 | `yes` |
| `ctx_relabelled_modadd` | 1 ≤ k | NeZero p ∧ 1 ≤ k | +159 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ q ≤ p | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | +9 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ OpenTheory.Generative.Re… [488a21] | +10 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ Real.log ((∑ y, ∑ s, (0… [ae1b17] | +13 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ OpenTheory.Generative.GuardedSymmet… [641c63] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ OpenTheory.Bridge.Instances.ModArit… [8303d9] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ r + r_1 ≤ (OpenTheory.Br… [8af140] | +9 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ OpenTheory.Generative.RelabelledMod… [0c3973] | +3 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ 0 < r | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | ∀ (f : ZMod p × ZMod p → ZMod q) (π_in : Equiv… [2d5a57] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | v_Prod ∉ OpenTheory.Generative.FoldedModAdd.in… [2122dc] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ π_1 ≠ π_2 | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ 2 ≤ p | +11 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | Real.log ((∑ y, ∑ j, (0 - 1 / ↑p ^ 2 / (1 / ↑p… [cdb4ad] | +13 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ 4 ≤ p | +7 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ ↑n ≤ ↑p *… [93d0c6] | +7 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [111146] | +7 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ q < p | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ ∀ (a b s : ZMod p), ℓ (a… [9f2ed7] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ 2 ≤ q | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤ p | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [be9fef] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | OpenTheory.Assumptions.Architecture.Architectu… [a873f1] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ OpenTheory.Instances.ModArith.Robus… [38bb2f] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | OpenTheory.Generative.GuardedSelectionBiased (… [693e35] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [b33328] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ Real.log ((∑ y, ∑ j, (0 - 1 / (1 +… [814c11] | +20 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | OpenTheory.Generative.GuardedContaminated (Ope… [071840] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ 1 ≤ k | +10 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p | NeZero q ∧ NeZero p ∧ 2 ≤ k ∧ 2 * p ≤ k_1 | +9 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [6bf783] | OpenTheory.Generative.GuardedSymmetricLabelNoi… [e60126] | +3 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [6bf783] | ∀ (d : StatLean.StatisticalLearning.Sample (α… [54c590] | +8 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedContaminated (Ope… [2e6e77] | OpenTheory.Generative.GuardedContaminated (Ope… [1708ce] | +2 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedWithoutReplacemen… [8bbd2b] | OpenTheory.Generative.GuardedWithoutReplacemen… [2790ef] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ f ∈ OpenTheory.Assumptions.Instance… [6b626e] | NeZero p ∧ f ∈ OpenTheory.Assumptions.Instance… [f47a6d] | +3 | `non-tree` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [e60126] | OpenTheory.Generative.GuardedSymmetricLabelNoi… [a1f522] | +4 | `yes` |
| `ctx_relabelled_modadd` | ∀ (d : StatLean.StatisticalLearning.Sample (α… [54c590] | ∀ (d : StatLean.StatisticalLearning.Sample (α… [b63e39] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ r + (↑p - 1) * r_1 ≠ 0 ∧ r ≠ r_1 | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [29c86f] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ r + (↑p - 1) * r_1 ≠ 0 ∧ r ≠ r_1 | NeZero p ∧ ∀ (a b c : ZMod p), ∑ j, ℓ c j * ℓ_… [aced21] | +3 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ r + (↑p - 1) * r_1 ≠ 0 ∧ r ≠ r_1 | NeZero p ∧ ∀ (a b c : ZMod p), OpenTheory.Gene… [f5abaa] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ r + (↑p - 1) * r_1 ≠ 0 ∧ r ≠ r_1 | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [c90f80] | +2 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedWithoutReplacemen… [b69f1d] | OpenTheory.Generative.GuardedWithoutReplacemen… [059b68] | +3 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ k | 2 ≤ k ∧ 0 < r ∧ r ≤ 1 | +4 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ k | 2 ≤ k ∧ k_2 ≤ k * k ∧ 2 * (2 * k - 1) - 2 ≤ k_2 | +3 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ k | NeZero k ∧ 2 ≤ k | +10 | `non-tree` |
| `ctx_relabelled_modadd` | 2 ≤ k | NeZero p ∧ Nat.Prime p ∧ 2 ≤ k ∧ 5 ≤ p ∧ 4 * p ≤ k_1 | +157 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ k | NeZero p ∧ 2 ≤ k ∧ 2 * p ≤ k_1 | +157 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | ∀ (k : Fin p), v_TwoLayerFactorState.a k ≤ r_2… [6443d9] | +9 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero p ∧ Real.log (1 / r_1) / (8 * r ^ 2) ≤… [1be4d3] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero p ∧ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r… [f6ece6] | +16 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | OpenTheory.Generative.GuardedSelectionBiased (… [d3496b] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | OpenTheory.Generative.ExpandedAssumptionsTheor… [9c846c] | +22 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | OpenTheory.Generative.GuardedContaminated (Ope… [b2ef18] | +12 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | ∀ (i : Fin k), ∑ c, (f i).2 c ^ 2 ≤ 1 ∧ ∀ (c :… [9dadb8] | +16 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero p ∧ 17 ≤ p ∧ 0 < r ∧ r ≤ 1 | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero p ∧ r ≤ 1 / 2 ∧ 0 < r_2 ∧ r * (1 + r_1)… [a77907] | +18 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero p ∧ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (… [05bad3] | +12 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero q ∧ NeZero p ∧ 0 < r | +52 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero p ∧ 8 * ↑p * Real.log (4 * ↑p / r) ≤ r_… [e56cb9] | +12 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero p ∧ ∀ (d : StatLean.StatisticalLearning… [d7f1c7] | +7 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero p ∧ (OpenTheory.Probability.tvDist P Q)… [da4e14] | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 < r | NeZero p ∧ 2 ≤ p ∧ 0 < r ∧ r < r_1 | +11 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | NeZero q ∧ NeZero p ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | +53 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | NeZero q ∧ NeZero p ∧ Real.log ((∑ y, ∑ s, (0… [ae1b17] | +57 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | NeZero p ∧ s ∈ OpenTheory.Assumptions.Near e (… [2ed8a0] | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | Real.log ((∑ c, ∑ j, (0 - 1 / ↑p ^ 2 / (1 / ↑p… [e66699] | +6 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | NeZero p ∧ 0 < r * (1 + r_1) ∧ 0 < r_2 ∧ r * (… [3c7d4d] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | NeZero p ∧ 0 < r * (1 + r_1) ∧ r * (1 + r_1) <… [249826] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | NeZero q ∧ NeZero p ∧ r + r_1 ≤ (OpenTheory.Br… [8af140] | +53 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | Real.log ((∑ y, ∑ j, (0 - 1 / ↑p ^ 2 / (1 / ↑p… [cdb4ad] | +57 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | NeZero q ∧ NeZero p ∧ 0 < r * (1 + r_1) ∧ Real… [3caf7c] | +65 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | NeZero p ∧ r + r_1 ≤ (OpenTheory.Bridge.rej (P… [7b4b29] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 0 ≤ r_1 | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime… [667ca6] | +68 | `yes` |
| `ctx_relabelled_modadd` | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [111146] | OpenTheory.Assumptions.Architecture.Architectu… [79ca4e] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ q < p | NeZero q ∧ NeZero p ∧ f ∈ OpenTheory.Assumptio… [1bc08e] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ q < p | NeZero q ∧ NeZero p ∧ 2 ≤ q ∧ q < p | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | +12 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ ∀ (a b s : ZMod p), ℓ (a… [9f2ed7] | NeZero q ∧ NeZero p ∧ ∀ (a b s : ZMod p), ℓ (a… [f6dd62] | +5 | `non-tree` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedWithoutReplacemen… [059b68] | OpenTheory.Generative.GuardedWithoutReplacemen… [8bbd2b] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero k ∧ NeZero p | NeZero k ∧ NeZero p ∧ k < p | +2 | `yes` |
| `ctx_relabelled_modadd` | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [2678f5] | OpenTheory.Generative.GuardedWithoutReplacemen… [8bbd2b] | +4 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 2 ≤ q | NeZero q ∧ NeZero p ∧ q ≤ p ∧ 2 ≤ q | +5 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 2 ≤ q | NeZero q ∧ NeZero p ∧ 2 ≤ q ∧ q < p | +4 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ (OpenTheory.Probability.tvDist P Q)… [da4e14] | NeZero q ∧ NeZero p ∧ (OpenTheory.Probability.… [b99aa5] | +53 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤ p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ ↑n ≤ ↑p /… [ef034b] | +18 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ 6 ≤ p | NeZero p ∧ 6 ≤ p ∧ z ≠ z_1 | +9 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [be9fef] | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [ac7708] | +17 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [be9fef] | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [a9c579] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [be9fef] | NeZero q ∧ NeZero p ∧ 1 ≤ OpenTheory.Generativ… [b87949] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [ac7708] | +5 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 0 < r ∧ Na… [ebeaec] | +7 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 0 < r ∧ Na… [424598] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ ↑… [9bcf30] | +4 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 17 ≤ p ∧ 0… [26d566] | +9 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | OpenTheory.Generative.GuardedContaminated (Ope… [8c39d7] | +13 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [4b857b] | +10 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ ↑n ≤ ↑p /… [ef034b] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ ∃ f_1 ∈ OpenTheory.Assum… [7a8cee] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [30b8cc] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ f ∈ OpenTheory.Assumptio… [08a565] | +5 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [cb9c42] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | OpenTheory.Generative.GuardedContaminated (Ope… [2e6e77] | +5 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | OpenTheory.Generative.GuardedWithoutReplacemen… [b69f1d] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [2678f5] | +8 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | OpenTheory.Generative.ExpandedAssumptionsTheor… [1741a8] | +12 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | OpenTheory.Generative.GuardedSelectionBiased (… [7f1921] | +9 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 5 ≤ p ∧ Na… [da3691] | +6 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [dd6925] | +11 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | OpenTheory.Generative.GuardedContaminated (Ope… [cc1b07] | +11 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime… [667ca6] | +9 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ z ≠ z_1 ∧ 5 ≤ p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ z ≠ z_1 ∧… [0352d5] | +76 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ z ≠ z_1 ∧ 5 ≤ p | OpenTheory.Generative.GuardedSelectionBiased (… [61923b] | +5 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ z ≠ z_1 ∧ 5 ≤ p | OpenTheory.Generative.GuardedSymmetricLabelNoi… [65d685] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSelectionBiased (… [7f1921] | OpenTheory.Generative.GuardedSelectionBiased (… [6a677c] | +5 | `yes` |
| `ctx_relabelled_modadd` | k_2 ≤ k * k ∧ 2 * (3 * k - 3) - 6 ≤ k_2 ∧ 6 ≤ k | k_2 ≤ k * k ∧ k_1 ≤ k * k ∧ 2 * (3 * k - 3) -… [cfda4f] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p | NeZero p ∧ Nat.Prime p ∧ 17 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p | NeZero q ∧ NeZero p ∧ 144 * q < p ∧ Nat.Prime… [7f7896] | +60 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ ↑n ≤ ↑p *… [93d0c6] | +56 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ Nat.Prime q ∧ q < p | +64 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ Nat.Prime p | NeZero p ∧ Nat.Prime p ∧ 2 ≤ k ∧ 5 ≤ p ∧ 4 * p ≤ k_1 | +6 | `non-tree` |
| `ctx_relabelled_modadd` | OpenTheory.Instances.ModArith.Robustness.l2Nor… [6eb016] | OpenTheory.Instances.ModArith.Robustness.l2Nor… [fdffe8] | +2 | `yes` |
| `ctx_relabelled_modadd` | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [16862f] | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1a1ac4] | +4 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [a1f522] | ↑n * (↑(Fintype.card β) / e.toReal) * (1 - e.t… [6bc1df] | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 5 ≤ p ∧ Na… [da3691] | OpenTheory.Generative.GuardedContaminated (Ope… [b53ffc] | +7 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 5 ≤ p ∧ Na… [da3691] | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ e ≤ 1 ∧ 5… [ea4c62] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 5 ≤ p ∧ Na… [da3691] | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ z ≠ z_1 ∧… [0352d5] | +14 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 5 ≤ p ∧ Na… [da3691] | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ e ≤ 1 ∧ 5… [7cbb10] | +4 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 5 ≤ p ∧ Na… [da3691] | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ ↑n ≤ ↑p *… [609267] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 5 ≤ p ∧ Na… [da3691] | NeZero q ∧ OpenTheory.Generative.GuardedSymmet… [a7fe13] | +6 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ Nat.Prime p ∧ 5 ≤ p ∧ Na… [da3691] | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [164158] | +3 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedContaminated (Ope… [8b60cd] | OpenTheory.Generative.GuardedContaminated (Ope… [0fbd25] | +3 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedSelectionBiased (… [693e35] | OpenTheory.Generative.GuardedSelectionBiased (… [421ec7] | +36 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [b33328] | NeZero q ∧ NeZero p ∧ OpenTheory.Assumptions.S… [30b8cc] | +17 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ Real.log ((∑ y, ∑ j, (0 - 1 / (1 +… [814c11] | NeZero q ∧ ℓ = OpenTheory.Generative.ModArithD… [726d34] | +2 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 * p ≤ k_1 ∧ 1 ≤ k | NeZero q ∧ NeZero p ∧ 2 * p ≤ k_1 ∧ 1 ≤ k | +54 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedContaminated (Ope… [071840] | OpenTheory.Generative.GuardedContaminated (Ope… [b53ffc] | +26 | `non-tree` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedContaminated (Ope… [071840] | OpenTheory.Generative.GuardedContaminated (Ope… [8c39d7] | +26 | `non-tree` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedContaminated (Ope… [071840] | OpenTheory.Generative.GuardedContaminated (Ope… [2e6e77] | +18 | `non-tree` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedContaminated (Ope… [071840] | OpenTheory.Generative.GuardedContaminated (Ope… [cc1b07] | +24 | `non-tree` |
| `ctx_relabelled_modadd` | 0 < r | v_Fin ≠ v_Fin_1 ∧ r_1 ≤ f v_Fin - f v_Fin_1 ∧ 0 < r | +3 | `yes` |
| `ctx_relabelled_modadd` | 0 < r | 2 ≤ k ∧ 0 < r ∧ r ≤ 1 | +6 | `non-tree` |
| `ctx_relabelled_modadd` | 0 < r | ∀ (d : StatLean.StatisticalLearning.Sample (α… [54c590] | +14 | `non-tree` |
| `ctx_relabelled_modadd` | 0 < r | NeZero p ∧ 0 < r | +154 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 1 ≤ k | NeZero q ∧ NeZero p ∧ 2 * p ≤ k_1 ∧ 1 ≤ k | +5 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 1 ≤ k | NeZero q ∧ NeZero p ∧ 0 < r * (1 + r_1) ∧ Real… [3caf7c] | +11 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 1 ≤ k | ∀ (y : ZMod q) (j : Fin (2 * p)), OpenTheory.G… [09cadf] | +12 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 1 ≤ k | OpenTheory.Generative.ExpandedAssumptionsTheor… [1741a8] | +17 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero q ∧ NeZero p ∧ 1 ≤ k | NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ 1 ≤ k | +3 | `yes` |
| `ctx_relabelled_modadd` | NeZero p ∧ 2 ≤ k ∧ 2 * p ≤ k_1 | NeZero q ∧ NeZero p ∧ 2 ≤ k ∧ 2 * p ≤ k_1 | +52 | `non-tree` |
| `ctx_relabelled_modadd` | NeZero p ∧ ∃ f_1 ∈ OpenTheory.Assumptions.Inst… [fa8fb8] | NeZero p ∧ OpenTheory.Bridge.Instances.ModArit… [d54db1] | +1 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | OpenTheory.Bridge.LinearityZMod.voteRate f v_P… [936670] | +3 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [e1eb08] | +4 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | NeZero p ∧ OpenTheory.Bridge.LinearityZMod.rej… [b9c7d0] | +5 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | OpenTheory.Assumptions.Task.IsAddHom f ∧ NeZero p | +6 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | +4 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ Measura… [b95ab3] | +3 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [568544] | +6 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | 0 ≤ r_1 ∧ MeasureTheory.IsProbabilityMeasure S… [c3c122] | +3 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | Measurable f ∧ MeasureTheory.IsProbabilityMeas… [032042] | +5 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [b80020] | +3 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | f ∈ E ∧ Measurable f | +2 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | ∫⁻ (p : StatLean.StatisticalLearning.Sample α… [d80f8f] | +8 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | ∀ (d : (Fin n → Bool) × (Fin n → Bool)), f d ≤… [f8bb06] | +4 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | ∀ (d : (Fin n → ℝ) × (Fin n → ℝ)), f d ≤ 1 ∧ ∀… [0e2b26] | +4 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | +3 | `yes` |
| `ctx_setting_bridge_near` | ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLoss θ z ∧… [9fdcc5] | ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLoss θ z ∧… [5591af] | +2 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [568544] | OpenTheory.Assumptions.taskDist μ f g ≤ ENNRea… [83727e] | +9 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [9a7bcf] | +24 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [7890fb] | +19 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [edcc9d] | +13 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.los… [6cec38] | +5 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [f43619] | +13 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [6e4bdd] | +20 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [efc7ab] | +13 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [af87db] | +23 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [45554e] | +5 | `yes` |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [892d3c] | +8 | `yes` |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | ∀ g ∈ E, ∫ (S : StatLean.StatisticalLearning.S… [d71eba] | +8 | `yes` |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | s ∈ OpenTheory.Assumptions.Near e E ∧ E.Finite ∧ e ≠ ⊤ | +2 | `yes` |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | s ∈ OpenTheory.Bridge.RiskRegular r_1 y ∧ ∀ g… [36a889] | +9 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure P | Nonempty β ∧ MeasureTheory.IsFiniteMeasure P | +2 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [70224c] | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [9a7bcf] | +23 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [70224c] | s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [7890fb] | +18 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [70224c] | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [af87db] | +22 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LinearityZMod.rej f < 1 / 6 | NeZero p ∧ OpenTheory.Bridge.LinearityZMod.rej… [b9c7d0] | +6 | `non-tree` |
| `ctx_setting_bridge_near` | e ≤ e_1 | e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [16371e] | +4 | `yes` |
| `ctx_setting_bridge_near` | e ≤ e_1 | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ e ≤ e_1 | +2 | `yes` |
| `ctx_setting_bridge_near` | ∀ (q : γ), f g q | ∀ (q : γ), f g q ∧ 0 ≤ r | +2 | `yes` |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [f43619] | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [20ae7a] | +2 | `yes` |
| `ctx_setting_bridge_near` | Measurable f ∧ MeasureTheory.IsProbabilityMeas… [032042] | OpenTheory.Assumptions.taskDist μ f g ≤ ENNRea… [83727e] | +10 | `non-tree` |
| `ctx_setting_bridge_near` | ∀ (x_2 : α), x_2 + x_2 = 0 | ∀ (x_2 : α), x_2 + x_2 = 0 ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_setting_bridge_near` | r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | +4 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.IsAddHom f | OpenTheory.Assumptions.Task.IsAddHom f ∧ NeZero p | +4 | `non-tree` |
| `ctx_setting_bridge_near` | 0 < k | v_EmpiricalDatasetLocalizationCert.loss x ∈ v_… [d51a77] | +6 | `yes` |
| `ctx_setting_bridge_near` | 0 < k | ∀ (s : Fin n → OpenTheory.Parameters k), A s ≤… [cfd586] | +4 | `yes` |
| `ctx_setting_bridge_near` | 0 < k | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [78c934] | +10 | `yes` |
| `ctx_setting_bridge_near` | 0 < k | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [3a59d3] | +10 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.taskDist μ f g ≤ ENNRea… [814f5a] | OpenTheory.Assumptions.taskDist μ f g ≤ ENNRea… [83727e] | +19 | `non-tree` |
| `ctx_setting_bridge_near` | 1 ≤ n | ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLoss θ z ∧… [9fdcc5] | +12 | `yes` |
| `ctx_setting_bridge_near` | 1 ≤ n | ∀ (S : Fin n → α) (i : Fin n) (z' : α), \|A S… [495dea] | +7 | `yes` |
| `ctx_setting_bridge_near` | 1 ≤ n | OpenTheory.Generative.CoupledStabilityAndRobus… [75651d] | +8 | `yes` |
| `ctx_setting_bridge_near` | 1 ≤ n | ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLoss θ z ∧… [3ce0ad] | +12 | `yes` |
| `ctx_setting_bridge_near` | 1 ≤ n | OpenTheory.Generative.CoupledStabilityAndRobus… [7efff8] | +7 | `yes` |
| `ctx_setting_bridge_near` | 1 ≤ n | 0 ≤ r ∧ 1 ≤ n | +2 | `yes` |
| `ctx_setting_bridge_near` | 1 ≤ n | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ MeasureTheor… [39a4c5] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [9a7bcf] | +23 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Bridge.rej μ f g < e_1 → OpenTheory… [378157] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Bridge.LocalToGlobal μ_1 μ f E e ∧… [d10571] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [7890fb] | +18 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [568544] | +16 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | MeasurableSet E ∧ 0 ≤ r ∧ MeasureTheory.IsProb… [439b41] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ (S : Fin n → α) (i : Fin n) (z' : α), \|A S… [495dea] | +6 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ℓ x ∈ v_Finset ∧ ∀ t ∈ v_Finset, Measurable t… [d8c9be] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ (S : Fin n → α) (i : Fin n) (z' : α), \|A S… [0f135b] | +3 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Generative.CoupledStabilityAndRobus… [75651d] | +7 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | v_Prop → E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1… [cf5c13] | +7 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | r + r_1 ≤ (OpenTheory.Bridge.rej μ f g).toReal… [b19906] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1 ∧ Measur… [ee3673] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | Measurable f ∧ MeasureTheory.IsProbabilityMeas… [032042] | +15 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | μ {ω₁ \| f ω₁ ∧ s ∉ OpenTheory.Assumptions.Nea… [8e902f] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | Nonempty α ∧ MeasureTheory.IsProbabilityMeasure μ | +2 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Assumptions.distToSet μ_1 g E ≤ e *… [90a928] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [cdd5da] | +6 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [19287e] | +6 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Assumptions.taskDist μ f g ≤ ENNRea… [814f5a] | +6 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | (OpenTheory.Bridge.rej μ f g).toReal ≤ r - r_1… [741371] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Generative.CoupledStabilityAndRobus… [7efff8] | +6 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Bridge.rej μ f g = 0 ∧ 0 ≤ r ∧ Meas… [9d9b6f] | +3 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | 0 < (μ {x}).toReal ∧ MeasureTheory.IsProbabili… [d3de86] | +6 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [78c934] | +9 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | MeasureTheory.IsProbabilityMeasure μ_1 ∧ 0 ≤ r… [17eb68] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [3a59d3] | +9 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∫⁻ (p : StatLean.StatisticalLearning.Sample α… [d80f8f] | +18 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [af87db] | +22 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [be23c3] | +6 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ (d : Fin n → α), A d ≤ 1 ∧ ∫⁻ (d : StatLean.… [d03562] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r ∧ 1 ≤ n | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [9a7bcf] | +22 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ r ∧ 1 ≤ n | s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [edcc9d] | +11 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ r ∧ 1 ≤ n | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [f43619] | +11 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ r ∧ 1 ≤ n | s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [6e4bdd] | +18 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ r ∧ 1 ≤ n | s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [efc7ab] | +11 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ r ∧ 1 ≤ n | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [af87db] | +21 | `non-tree` |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧ E.Finite ∧ e ≠ ⊤ | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [46737c] | +2 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [a12365] | OpenTheory.Assumptions.Objective.ZeroOne s.los… [6cec38] | +4 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [a12365] | s_1.model = s.model ∧ ∀ (o : γ) (y : β), 0 ≤ s… [4207a3] | +7 | `yes` |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [892d3c] | +5 | `non-tree` |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | s ∈ OpenTheory.Bridge.RiskRegular r_1 y ∧ ∀ g… [36a889] | +6 | `non-tree` |
| `ctx_setting_bridge_near` | ∀ (z : α × β), s.pointLoss x z = 0 ∨ s.pointLo… [ae16a6] | OpenTheory.BinomialTail.binomCdf n k r ≤ r_2 ∧… [f75296] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [45554e] | v_TestClass.tests ⊆ v_TestClass_1.tests ∧ Meas… [0c462b] | +3 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [45554e] | (fun x => 1) ∈ v_TestClass.tests ∧ MeasureTheo… [a7fd0a] | +2 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [45554e] | ∀ t ∈ v_TestClass.tests, ∀ (x : α), \|t x\| ≤… [77b091] | +2 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [45554e] | E.indicator 1 ∈ v_TestClass.tests ∧ Measurable… [0b7367] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [45554e] | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [60c86c] | +2 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [45554e] | f ∈ v_TestClass.tests ∧ MeasureTheory.IsFinite… [7fbe63] | +2 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [45554e] | μ E ≤ e ∧ MeasureTheory.IsFiniteMeasure μ ∧ EN… [104598] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | NeZero p | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [10eacc] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty α ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∃ y, ∀ (y' : α), f y' ≤ f y | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 0 < r_2 ∧ (r_3 - r) / (r_1 * r_2) - 1 ≤ ↑k ∧ 0 < r_1 | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | v_CostVector_1 ≤ v_CostVector_3 ∧ v_CostVector… [03dc7e] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∃ f_1 g_1, Measurable f_1 ∧ Measurable g_1 ∧ (… [162693] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | g ∈ E | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Measurable f | +13 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | u = true → v_Prop ∧ u_1 = true → v_Prop_1 ∧ (u… [38c5ef] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (f_1 : β → γ), ∃ g ∈ E, ↑{x \| f_1 x ≠ g x}.… [715dde] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [690447] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (d : Fin n → ℝ), A d ≤ 1 ∧ ∀ (μ : MeasureThe… [765e26] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.ZeroOne s.loss | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure μ | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ℓ x ∈ v_Finset ∧ ∀ (z : α × β), ℓ x z = 0 ∨ ℓ… [0fa493] | +8 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 0 < r_2 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_1 | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure P | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.distToSet μ f E < e | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [b1bb68] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (s : Fin n → OpenTheory.Parameters k × ℝ), A… [ce80dc] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty α ∧ MeasureTheory.IsProbabilityMeasure S | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic s.ta… [70224c] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.LinearityZMod.rej f < 1 / 6 | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.StdGaussian μ | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [b13070] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | e ≤ e_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | v_Finsetᶜ.Nonempty ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (q : γ), f g q | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [7bae0a] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Lipschitz c f | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty γ ∧ Nonempty α ∧ Nonempty β ∧ Measure… [b32593] | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | r_4 < (r_5 - r) / (r_1 + r_2 / r_3) ∧ 0 < r_4… [66e69c] | +6 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (x_2 : α), x_2 + x_2 = 0 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (f : ℝ → ℝ) (hf : Measurable f), LipschitzWi… [72ae0d] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [470649] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (f_1 : α → β) (hf : Measurable f_1), f f_1 →… [4f8c53] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.IsAddHom f | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 0 < k | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 1 ≤ n | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | s ∈ OpenTheory.Assumptions.Instances.Parity.re… [8fa2be] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | v_Prop → v_Prop_1 ∧ u = true → v_Prop ∧ u = true | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Invariant (fun σ x… [dc10e1] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 2 ≤ n | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Invariant f g | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty β ∧ ProbabilityTheory.IsMarkovKernel κ | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic s.ta… [a12365] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ g ∈ E, ∀ (hg : Measurable g), OpenTheory.Bri… [79ca76] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (s : Fin n_1 → Fin n → ℝ), A s ≤ 1 ∧ ∫⁻ (s :… [5e5df0] | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.rej μ_1 f g < ENNReal.ofReal… [d780ba] | +6 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Junta v_Finset f | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | v_String ∈ OpenTheory.Bridge.Generative.indexe… [0bf64c] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (k : ℕ), ∃ y, ¬g k y [719ad8] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic κ f | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (z : α × β), s.pointLoss x z = 0 ∨ s.pointLo… [ae16a6] | +6 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | decide (Fintype.card α ≤ k) = true | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | (decide (v_SubadditiveCost.costXY f ≤ k) && de… [59ed4c] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [6bc6bf] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [975016] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | E ⊆ E_1 | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [5d063b] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (i : Fin k_1), v_TwoLayerNet.W₂ 0 i = ↑(f i)… [1112e3] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (k : ℕ), ∃ y, ¬g k y [be15bf] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [7cc6d4] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [c99c34] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty β ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | v_TestClass.tests ⊆ v_TestClass_1.tests | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p… [ef1661] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 2 ≤ n / k ∧ 1 ≤ k | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (g : β), MeasurableSet (f g) | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 0 < r ∧ 1 ≤ k | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | e ≠ ⊤ ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | s.sampling E ≤ e ∧ ENNReal.ofReal \|(s.samplin… [a12dd2] | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [6ff1ec] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (k : Fin k), ENNReal.ofReal (f_2 k + r) ≤ e_… [9e0e80] | +6 | `yes` |
| `ctx_setting_bridge_near` | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | NeZero p ∧ 1 / 2 < OpenTheory.Bridge.Linearity… [90351b] | +3 | `yes` |
| `ctx_setting_bridge_near` | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [6e4bdd] | +15 | `non-tree` |
| `ctx_setting_bridge_near` | E ⊆ E_1 | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ E ⊆ E_1 | +2 | `yes` |
| `ctx_setting_bridge_near` | E ⊆ E_1 | e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [16371e] | +5 | `non-tree` |
| `ctx_setting_bridge_near` | E ⊆ E_1 | ∀ ρ ∈ E_1, MeasureTheory.IsProbabilityMeasure… [edfa5d] | +7 | `yes` |
| `ctx_setting_bridge_near` | ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [5d063b] | ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [4ae798] | +1 | `yes` |
| `ctx_setting_bridge_near` | v_TestClass.tests ⊆ v_TestClass_1.tests | v_TestClass.tests ⊆ v_TestClass_1.tests ∧ Meas… [0c462b] | +8 | `non-tree` |
| `ctx_setting_bridge_near` | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ MeasureTheor… [39a4c5] | (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [eb6cc7] | +5 | `yes` |
| `ctx_setting_bridge_near` | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ MeasureTheor… [39a4c5] | ∀ (W W' : β → γ → ℝ) (z : α × β), \|ℓ_2 W z -… [6a75b7] | +8 | `yes` |
| `ctx_setting_bridge_near` | 0 < r ∧ 1 ≤ k | ∀ (y : β), ∑ c, ℓ_1 y c ^ 2 ≤ r_1 ^ 2 ∧ 0 < r… [16b137] | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 < r ∧ 1 ≤ k | ∀ (y : β), ∑ c, ℓ_1 y c ^ 2 ≤ r_2 ^ 2 ∧ ∀ (x :… [868d57] | +5 | `yes` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [9a7bcf] | +23 | `non-tree` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLoss θ z ∧… [9fdcc5] | +11 | `non-tree` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ g ∈ E, ∫ (S : StatLean.StatisticalLearning.S… [d71eba] | +8 | `non-tree` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | ∀ (i : Fin n), (MeasureTheory.Measure.map (fun… [dce883] | +2 | `yes` |
| `ctx_setting_iid` | ∑ j, ℓ x j ^ 2 ≤ r | ∑ j, ℓ x j ^ 2 ≤ r ∧ 0 ≤ r | +4 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | OpenTheory.Assumptions.Objective.ZeroOne ℓ | +1 | `yes` |
| `ctx_setting_iid` | v_Matrix.transpose * v_Matrix = 1 ∧ v_Matrix_1… [d2af92] | ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [f506c6] | +16 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r ∧ 1 ≤ k_1 | NeZero k ∧ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 *… [101d6c] | +3 | `yes` |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t ∧ 0 ≤ r | +4 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ r ≤ 1 | 0 < r_2 ∧ Real.log (r_1 / r_2) / r ≤ ↑k ∧ 0 <… [7bd277] | +7 | `yes` |
| `ctx_setting_iid` | k_2 ≤ k_3 | k_4 * OpenTheory.BinomialTail.tailNumerator k… [811c25] | +4 | `yes` |
| `ctx_setting_iid` | v_VecAdamState.m1 x = 0 ∧ v_VecAdamState.v2 x… [786a07] | v_VecAdamState.m1 x = 0 ∧ v_VecAdamState.v2 x… [174eae] | +3 | `yes` |
| `ctx_setting_iid` | k_1 ≤ k | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [12cd45] | +2 | `yes` |
| `ctx_setting_iid` | k_1 ≤ k | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [1d1747] | +13 | `yes` |
| `ctx_setting_iid` | k_1 ≤ k | 0 < k ∧ k_1 ≤ k ∧ k_2 ≤ k | +6 | `yes` |
| `ctx_setting_iid` | k_1 ≤ k | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [82c53f] | +12 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | NeZero k ∧ k_1 ≤ k_2 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +8 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | ∀ (i : Fin k), ∑ c, (f i).2 c ^ 2 ≤ r_2 ^ 2 ∧… [063f0d] | +17 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | r_2 < 1 ∧ 0 < r ∧ 0 ≤ r_2 ∧ r * r_1 < 1 ∧ 0 ≤… [aaa944] | +6 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +11 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [a51fdd] | +16 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [c487f6] | +17 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f9df49] | +14 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8d8475] | +14 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [14a92a] | +10 | `yes` |
| `ctx_setting_iid` | ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [f506c6] | ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [2b992e] | +3 | `yes` |
| `ctx_setting_iid` | r ≤ 1 | 0 ≤ r ∧ r ≤ 1 | +4 | `yes` |
| `ctx_setting_iid` | Measurable f | ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [ead5e2] | +8 | `yes` |
| `ctx_setting_iid` | 2 ≤ k | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | +10 | `yes` |
| `ctx_setting_iid` | 2 ≤ k | 2 ≤ k ∧ 0 < P E ∧ MeasurableSet E ∧ P E < 1 ∧… [5fce77] | +8 | `yes` |
| `ctx_setting_iid` | 2 ≤ k | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [1d1747] | +5 | `non-tree` |
| `ctx_setting_iid` | 2 ≤ k | NeZero k ∧ 2 ≤ k | +5 | `yes` |
| `ctx_setting_iid` | 2 ≤ k | ∀ (vals : Fin k_1 → Fin k) (q : Fin k_1) (v :… [81d517] | +2 | `yes` |
| `ctx_setting_iid` | 2 ≤ k | Nat.Prime k | +1 | `yes` |
| `ctx_setting_iid` | 2 ≤ k | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [82c53f] | +4 | `non-tree` |
| `ctx_setting_iid` | 2 ≤ k | 5 ≤ k | +1 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform s.population | OpenTheory.Assumptions.Population.Uniform s.po… [04f8e6] | +1 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform s.population | OpenTheory.Assumptions.Population.Uniform s.po… [15b77c] | +6 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_2 ∧ ∀ (y : β), ℓ… [c95c48] | +14 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | 2 ≤ k | +6 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | ∀ (vals : Fin k_1 → Fin k) (q : Fin k_1), v_In… [ec34ea] | +2 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | Real.log (8 * ↑k) ≤ r ∧ 1 ≤ k | +2 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | 0 ≤ r ∧ \|r_1\| ≤ r ∧ 1 ≤ k | +5 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | k_1 ≤ k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ k ∧ 0 ≤ r_4 | +5 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | 0 < r ∧ 1 ≤ k | +6 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | ∀ (z : α), \|ℓ x z - ℓ y z\| ≤ r ∧ 1 ≤ k | +2 | `yes` |
| `ctx_setting_iid` | ∀ (h : β) (z : α), ℓ h z ∈ Set.Icc 0 1 | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [c70063] | +8 | `yes` |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t ∧ 0 ≤ r | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f… [1a55a3] | +8 | `yes` |
| `ctx_setting_iid` | ∀ (x : α) (y : β), ℓ_2 x y = OpenTheory.Genera… [c45a80] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [947bb6] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∑ j, ℓ x j ^ 2 ≤ r | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∑ w, f w * g w = 0 ∧ ∑ w, f w * g w ^ 2 = r ^… [79d663] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : OpenTheory.QuantizedMLP.Code 118 4) (z… [7c3a51] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Bounded01 ℓ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_Matrix.transpose * v_Matrix = 1 ∧ v_Matrix_1… [d2af92] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (a b : ℝ), \|v_ActivationFunction.σ a - v_Ac… [fb4a7a] | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k_3 * OpenTheory.BinomialTail.tailNumerator v_… [3812d0] | +7 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k_2 ≤ k_3 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_VecAdamState.m1 x = 0 ∧ v_VecAdamState.v2 x… [786a07] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k_1 ≤ k | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_List.length = k | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.FiniteClass f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.FiniteClass s.model | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | r ≤ 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.PACBayes.prodDist ℓ f ≠ 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | Measurable f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Uniform s.population | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_Algorithm.GradientDescent r f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ᵐ (z : α) ∂v_Population.law, 0 ≤ f z ∧ f z ≤… [78c829] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (θ : α), 0 ≤ f θ ∧ ∑ h, f h = 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : β) (z : α), ℓ h z ∈ Set.Icc 0 1 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k_1 ≤ k_2 ∧ k < 2 ^ k_1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (x : α) (y : β), ℓ_2 x y = OpenTheory.Genera… [c45a80] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b966c7] | +6 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure S | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | r ≤ r_1 | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_Finset.Nonempty | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [df1443] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (z : α), \|f z - g z\| ≤ r ∧ MeasureTheory.I… [6063a8] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [da672b] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | A (fun x => true) () ∧ r < 1 | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 2 ≤ Fintype.card (AddAut α) | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 0 ≤ r | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Nonneg s.loss… [7808ff] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k), ∑ v, ℓ i v = 1 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | n ≤ Fintype.card α | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Uniform μ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k >>> k_1 = 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | LipschitzWith c f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (a : ZMod 2), 0 ≤ f a ∧ ∀ (a : ZMod 2), f a ≤ 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : β), v_Dataset.empiricalRisk (ℓ x) ℓ_1 ≤… [bae698] | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.initMem | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∃ g, g + g ≠ 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [71bd8d] | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Checks.poolCheck k k_1 k_2 k_3 k_4… [9948f9] | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 0 < k | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ↑k_1 * r_3 * r_4 ≥ Real.log ((↑k - 1) * r_1 /… [ad7716] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (z : α), \|ℓ x z\| ≤ r ∧ Measurable (ℓ x) | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [0d58ac] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (t : ℝ) (j : Fin k_1) (k_3 : Fin k_2), HasDe… [e36b9f] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_TwoLayerFactorState.a x = v_TwoLayerFactorState.b x | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Dirac x μ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k ≤ Fintype.card α | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (b : Fin k → Bool), ∃ h ∈ E, ∀ (i : Fin k),… [4ba549] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Bounded01 s.loss | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel (ctx.memUpdat… [5f0a86] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic s.task f | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_PMF x = 1 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | √(2 * Real.log 2) < r | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 1 ≤ k_1 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | NeZero q ∧ NeZero p | +6 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_Prod ∈ OpenTheory.Specs.Generative.m1CorePropositions | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | r_1 ∈ Set.Icc 0 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k) (j : Fin k_1), \|v_Matrix i j\|… [ee6123] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k), OpenTheory.PACBayes.IsDist (ℓ i) | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.Integrable f μ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure P | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | NeZero k | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | s ∈ {s \| OpenTheory.Assumptions.Sampling.IID… [a7e6d9] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k) (j : Fin k_1), HasDerivAt (fun s… [37acfa] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | f ≠ g | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | μ.AbsolutelyContinuous μ_1 ∧ MeasureTheory.IsF… [af395a] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | Nontrivial α | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | \|OpenTheory.rademacherAvg g (fun i => -f_2 i)… [43be7d] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.IsRademacherVec f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (y : β), ℓ_1 (ℓ_2 y) = ℓ_2 y ∧ OpenTheory.Ge… [2db3f7] | +11 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.PACBayes.uniformOn v_Finset v_Fin ≠ 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | Nonempty α | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : α), ∑' (x : f i), ℓ i x ≤ 1 ∧ ∑' (i : α), g i ≤ 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.PACBayes.IsDist f ∧ ∀ (h : α), 0 < g h | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Squared ℓ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [ecb5fa] | +6 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_AdamWState.optimizerState.weightDecay = 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_PMF x = 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ i v | +2 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r | NeZero k ∧ 0 ≤ r ∧ 1 ≤ k_1 | +3 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r | NeZero k ∧ k_1 ≤ k_2 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +6 | `non-tree` |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | +5 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [a51fdd] | +14 | `non-tree` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure S | OpenTheory.Assumptions.Sampling.WithoutReplace… [2d673a] | +4 | `yes` |
| `ctx_setting_iid` | r ≤ r_1 | 0 ≤ r ∧ r ≤ r_1 | +4 | `yes` |
| `ctx_setting_iid` | ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [b083b6] | ProbabilityTheory.IsFiniteKernel κ ∧ 0 < Finty… [49642f] | +4 | `yes` |
| `ctx_setting_iid` | ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [b083b6] | ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [d93c0d] | +8 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.l… [840730] | OpenTheory.Assumptions.Objective.ZeroOne s.los… [d336df] | +3 | `yes` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [5e2d5c] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [e0dc2d] | +2 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | ∀ (v : Fin k), 0 < f v ∧ v_Finset.Nonempty | +2 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | ∀ (h : α), Measurable (ℓ h) ∧ ∀ (h : α), 0 < f… [7f95b9] | +13 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [3df181] | +18 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | +17 | `non-tree` |
| `ctx_setting_iid` | v_Finset.Nonempty | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [99c804] | +16 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [0ce56f] | +10 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | v_Finset.Nonempty ∧ OpenTheory.Generative.Expa… [fb583c] | +2 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | v_Finset.Nonempty ∧ ∃ hstar ∈ v_Finset, ∀ (t :… [e87c5d] | +2 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | v_Finset.Nonempty ∧ r_1 * r_2 + (↑v_Arch.param… [f32c9e] | +13 | `yes` |
| `ctx_setting_iid` | ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [df1443] | ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [b083b6] | +4 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.WithoutReplace… [2d673a] | OpenTheory.Assumptions.Sampling.WithoutReplace… [e8028f] | +1 | `yes` |
| `ctx_setting_iid` | k_4 * OpenTheory.BinomialTail.tailNumerator k… [811c25] | k_4 * OpenTheory.BinomialTail.tailNumerator k… [372aa4] | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ r ≤ 1 | +4 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ r ≤ r_1 | +2 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | ‖x - y‖ ≤ r ∧ 0 ≤ r | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t ∧ 0 ≤ r | +4 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | NeZero k ∧ 0 ≤ r | +6 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (a b : ℝ), \|f a - f b\| ≤ r * \|a - b\| | +1 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | v_Fin ≠ ⟨2 * ↑v_UniqueQueryPrompt.queryIdx + 1… [8ab890] | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [160d32] | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 < k ∧ 0 < k_1 ∧ 0 ≤ r | +5 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ \|r_1\| ≤ r ∧ 1 ≤ k | +6 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ ‖v_Parameters_1‖ ≤ r | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∑ j, ℓ x j ^ 2 ≤ r ∧ 0 ≤ r | +3 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [ead5e2] | +7 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | 1 ≤ ↑v_Fin ∧ 0 ≤ r | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (θ : γ), 0 ≤ f θ ∧ OpenTheory.Assumptions.Ob… [7ad9fc] | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 *… [a7f9e4] | +8 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [acb080] | +6 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (i : Fin k) (j : Fin k_1), \|v_Matrix i j\|… [6207df] | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [96e66c] | +12 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ 0 < r_1 | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ‖v_Prod.1‖ ≤ r_1 ∧ 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2… [ef4ace] | +4 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ OpenTheory.… [3b5ae1] | +5 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 < r | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Nonneg s.loss… [7808ff] | OpenTheory.Assumptions.Objective.Bounded01 s.l… [840730] | +2 | `yes` |
| `ctx_setting_iid` | n ≤ Fintype.card α | OpenTheory.Assumptions.Sampling.WithoutReplace… [ec00c7] | +20 | `yes` |
| `ctx_setting_iid` | n ≤ Fintype.card α | ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [b083b6] | +6 | `non-tree` |
| `ctx_setting_iid` | n ≤ Fintype.card α | OpenTheory.Assumptions.Sampling.WithoutReplace… [2d673a] | +4 | `non-tree` |
| `ctx_setting_iid` | n ≤ Fintype.card α | 0 < Fintype.card α ∧ n ≤ Fintype.card α | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform μ | OpenTheory.Assumptions.Population.Uniform μ ∧ Nonempty α | +6 | `yes` |
| `ctx_setting_iid` | LipschitzWith c f | MeasureTheory.AEStronglyMeasurable (OpenTheory… [06fe76] | +4 | `yes` |
| `ctx_setting_iid` | ∀ (h : β), v_Dataset.empiricalRisk (ℓ x) ℓ_1 ≤… [bae698] | ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [01b402] | +2 | `yes` |
| `ctx_setting_iid` | Nonempty α ∧ OpenTheory.Assumptions.Task.Deter… [f8697d] | OpenTheory.Assumptions.Population.Uniform s.po… [6e6a28] | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform s.po… [04f8e6] | OpenTheory.Assumptions.Population.Uniform s.po… [6e6a28] | +7 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform s.po… [04f8e6] | OpenTheory.Assumptions.Sampling.WithoutReplace… [ec00c7] | +20 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.los… [00c7ae] | OpenTheory.Assumptions.Sampling.WithoutReplace… [ec00c7] | +14 | `non-tree` |
| `ctx_setting_iid` | ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [71bd8d] | ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [01b402] | +2 | `non-tree` |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [160d32] | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [714a47] | +6 | `yes` |
| `ctx_setting_iid` | 0 < k ∧ 0 < k_1 ∧ 0 ≤ r | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | +7 | `yes` |
| `ctx_setting_iid` | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [363784] | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [0fc9a7] | +2 | `yes` |
| `ctx_setting_iid` | 0 < k | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f… [1a55a3] | +12 | `non-tree` |
| `ctx_setting_iid` | 0 < k | 1 ≤ k | +1 | `yes` |
| `ctx_setting_iid` | 0 < k | ∀ (i : Fin k), \|f i\| ≤ 1 ∧ 0 < k | +2 | `yes` |
| `ctx_setting_iid` | 0 < k | 0 < k ∧ 0 < k_1 ∧ 0 ≤ r | +5 | `non-tree` |
| `ctx_setting_iid` | 0 < k | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [99c804] | +16 | `non-tree` |
| `ctx_setting_iid` | 0 < k | 0 < k ∧ k_1 ≤ k ∧ k_2 ≤ k | +5 | `non-tree` |
| `ctx_setting_iid` | 0 < k | ∀ (x : α), \|f_2 x\| ≤ 1 ∧ OpenTheory.IsRadema… [056ec0] | +3 | `yes` |
| `ctx_setting_iid` | 0 < k | Nonempty α ∧ 0 < k | +6 | `yes` |
| `ctx_setting_iid` | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [0d58ac] | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [363784] | +2 | `yes` |
| `ctx_setting_iid` | v_TwoLayerFactorState.a x = v_TwoLayerFactorState.b x | v_TwoLayerFactorState.a x ^ 2 < f x / 2 ∧ 0 <… [e90d74] | +13 | `yes` |
| `ctx_setting_iid` | v_TwoLayerFactorState.a x = v_TwoLayerFactorState.b x | v_TwoLayerFactorState.a x ≤ √(f x) ∧ 0 < v_Two… [3e7bdd] | +10 | `yes` |
| `ctx_setting_iid` | k ≤ Fintype.card α | k ≤ Fintype.card α ∧ ProbabilityTheory.IsMarkovKernel κ | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [590afa] | +10 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f9df49] | +14 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Objective.Bounded01 s.l… [840730] | +4 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [53c557] | +17 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [942a2e] | +11 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.loss | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [14a92a] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform s.po… [15b77c] | OpenTheory.Assumptions.Population.Uniform s.po… [6e6a28] | +2 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Task.Deterministic s.task f | Nonempty α ∧ OpenTheory.Assumptions.Task.Deter… [f8697d] | +5 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Population.Uniform s.po… [04f8e6] | +1 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Objective.ZeroOne s.los… [00c7ae] | +7 | `yes` |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [c70063] | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [325391] | +5 | `yes` |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [c70063] | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [3df181] | +11 | `non-tree` |
| `ctx_setting_iid` | 1 ≤ k_1 | NeZero k ∧ 0 ≤ r ∧ 1 ≤ k_1 | +10 | `non-tree` |
| `ctx_setting_iid` | 1 ≤ k_1 | ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [f506c6] | +17 | `non-tree` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [0ca4da] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [0c7ec6] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [c487f6] | +16 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [590afa] | +9 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f9df49] | +13 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [53c557] | +16 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0d416a] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [942a2e] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9ccfe7] | +7 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [96e66c] | +12 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [14a92a] | +9 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2b5cc5] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [fcfbbc] | +5 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ k | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | +10 | `non-tree` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ k | ∀ (c : β) (j : γ), OpenTheory.Generative.Empir… [80ceda] | +5 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ k | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ 0 < r ∧ 0 ≤… [0cfc12] | +4 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ k | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a5ac9d] | +6 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | r_2 ∈ Set.Icc 0 1 ∧ OpenTheory.PACBayes.catoni… [b7f849] | +8 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f… [1a55a3] | +10 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < r_2 ∧ Real.log (r_1 / r_2) / r ≤ ↑k ∧ 0 <… [7bd277] | +9 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | Real.log (r_1 / r_2) / r < ↑k ∧ 0 < r_2 ∧ r <… [b13b20] | +6 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < r_2 ∧ r < 1 ∧ Real.log (r_1 / r_2) / r ≤ ↑… [24299d] | +6 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | ∀ (c : β) (j : γ), OpenTheory.Generative.Empir… [80ceda] | +10 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | ∀ (z : α), f z ∈ Set.Icc (-r) r ∧ 0 < r ∧ 0 ≤… [07c0b3] | +6 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [714a47] | +7 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ 0 < r ∧ 0 ≤… [0cfc12] | +9 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | +9 | `non-tree` |
| `ctx_setting_iid` | r_1 ∈ Set.Icc 0 1 | r_1 ∈ Set.Icc 0 1 ∧ 0 < r | +6 | `yes` |
| `ctx_setting_iid` | ∀ (i : Fin k), OpenTheory.PACBayes.IsDist (ℓ i) | ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i v ∧ ∀ (… [df3638] | +2 | `yes` |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [714a47] | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [734cb6] | +5 | `yes` |
| `ctx_setting_iid` | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ 0 < r ∧ 0 ≤… [0cfc12] | ∀ (i : Fin k), ∑ c, (f i).2 c ^ 2 ≤ r_2 ^ 2 ∧… [063f0d] | +10 | `non-tree` |
| `ctx_setting_iid` | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ 0 < r ∧ 0 ≤… [0cfc12] | ∀ (c : β) (j : γ), OpenTheory.Generative.Empir… [0af26c] | +4 | `yes` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure P | 2 ≤ k ∧ 0 < P E ∧ MeasurableSet E ∧ P E < 1 ∧… [5fce77] | +15 | `non-tree` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure P | OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [d360f6] | +5 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 | NeZero k ∧ NeZero k_1 ∧ OpenTheory.RateGap.Cla… [00b9e2] | +2 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [a51fdd] | +14 | `non-tree` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ OpenTheory.JudgedRate.Claim (fun i… [14e8f3] | +3 | `yes` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ 0 ≤ r | +5 | `non-tree` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ OpenTheory.PoolRate.Claim (fun i =>… [21d138] | +2 | `yes` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ OpenTheory.PoolRate.Claim (fun i =>… [fd3a8a] | +4 | `yes` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ 2 ≤ k | +11 | `non-tree` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ ∀ (c : Fin k), c ≠ v_Fin → f c < f v_Fin | +2 | `yes` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ NeZero k_1 | +5 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [c487f6] | +14 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.los… [d336df] | +4 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.los… [00c7ae] | +3 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9ccfe7] | +5 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [96e66c] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [96e66c] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8d8475] | +1 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [f506c6] | +13 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [53c557] | +13 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | k ≤ k_1 ∧ 0 ≤ r ∧ 0 < r_1 | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | v_TwoLayerFactorState.a x ^ 2 < f x / 2 ∧ 0 <… [e90d74] | +9 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | +9 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β), \|ℓ h z - ℓ g z\|… [5088d3] | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | v_Finset.Nonempty ∧ r_1 * r_2 + (↑v_Arch.param… [f32c9e] | +27 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.IsRademacherVec f | OpenTheory.IsRademacherSignVec f | +3 | `yes` |
| `ctx_setting_iid` | 0 < Fintype.card α ∧ n ≤ Fintype.card α | ProbabilityTheory.IsFiniteKernel κ ∧ 0 < Finty… [49642f] | +7 | `non-tree` |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [734cb6] | ∀ (s : StatLean.StatisticalLearning.Sample β n… [c74411] | +2 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +4 | `non-tree` |
| `ctx_setting_iid` | Nonempty α | v_Chain.IgnoresPast ∧ v_Chain.IdenticalSteps ∧… [9f9458] | +4 | `yes` |
| `ctx_setting_iid` | Nonempty α | OpenTheory.Assumptions.Architecture.Temperatur… [1e517c] | +4 | `yes` |
| `ctx_setting_iid` | Nonempty α | Nonempty α ∧ OpenTheory.Assumptions.Task.Deter… [f8697d] | +1 | `non-tree` |
| `ctx_setting_iid` | Nonempty α | OpenTheory.Assumptions.Population.Uniform μ ∧ Nonempty α | +3 | `non-tree` |
| `ctx_setting_iid` | Nonempty α | OpenTheory.Assumptions.Population.Uniform s.po… [15b77c] | +2 | `non-tree` |
| `ctx_setting_iid` | Nonempty α | Nonempty α ∧ 0 < k | +4 | `non-tree` |
| `ctx_setting_iid` | Nonempty α | OpenTheory.Assumptions.Architecture.Greedy f ∧… [6ca303] | +2 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [c487f6] | +12 | `non-tree` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | ∀ h ∈ v_Finset, Measurable (supervisedLossClas… [f5c789] | +3 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f9df49] | +9 | `non-tree` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | OpenTheory.Assumptions.Sampling.WithoutReplace… [ec00c7] | +15 | `non-tree` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | OpenTheory.Assumptions.Sampling.WithoutReplace… [b32060] | +3 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | ∀ (h : α), Measurable (ℓ h) ∧ ∀ (h : α) (z : β… [087be7] | +5 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [0ce56f] | +6 | `non-tree` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [d93c0d] | +9 | `non-tree` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | ∀ (h : OpenTheory.QuantizedMLP.Code k k_1), Me… [d67f6f] | +4 | `yes` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | ∀ (h : α), Measurable (ℓ h) ∧ ∀ (h : α), 0 < f… [7f95b9] | +14 | `non-tree` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [57d50f] | +3 | `yes` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Assumptions.Task.Deterministic κ f… [0a1855] | +3 | `yes` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | ∀ (h : α), Measurable (ℓ h) ∧ ∀ (h : α) (z : β… [087be7] | +10 | `non-tree` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | ∀ (z : α), f z ∈ Set.Icc (-r) r ∧ 0 < r ∧ 0 ≤… [07c0b3] | +9 | `non-tree` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [c70063] | +8 | `non-tree` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 *… [a7f9e4] | +9 | `non-tree` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [acb080] | +7 | `non-tree` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [ac8cba] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [0ca4da] | +1 | `yes` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [ac8cba] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [1ec357] | +3 | `yes` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [ac8cba] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [e2ccf0] | +2 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [a51fdd] | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [7e5f7a] | +3 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [a51fdd] | NeZero k ∧ NeZero k_1 ∧ ∀ (s : Fin (k_2 + k_3)… [1ed668] | +2 | `yes` |
| `ctx_setting_iid` | 0 < r | r_2 ∈ Set.Icc 0 1 ∧ OpenTheory.PACBayes.catoni… [b7f849] | +8 | `non-tree` |
| `ctx_setting_iid` | 0 < r | 0 < r_2 ∧ Real.log (r_1 / r_2) / r ≤ ↑k ∧ 0 <… [7bd277] | +9 | `non-tree` |
| `ctx_setting_iid` | 0 < r | ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [f506c6] | +14 | `non-tree` |
| `ctx_setting_iid` | 0 < r | ∀ (h : α), Measurable (ℓ h) ∧ ∀ (h : α), 0 < f… [7f95b9] | +11 | `non-tree` |
| `ctx_setting_iid` | 0 < r | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [3df181] | +16 | `non-tree` |
| `ctx_setting_iid` | 0 < r | r_2 < 1 ∧ 0 < r ∧ 0 ≤ r_2 ∧ r * r_1 < 1 ∧ 0 ≤… [aaa944] | +8 | `non-tree` |
| `ctx_setting_iid` | 0 < r | Real.log (r_1 / r_2) / r < ↑k ∧ 0 < r_2 ∧ r <… [b13b20] | +6 | `non-tree` |
| `ctx_setting_iid` | 0 < r | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [53c557] | +14 | `non-tree` |
| `ctx_setting_iid` | 0 < r | r_1 ∈ Set.Icc 0 1 ∧ 0 < r | +4 | `non-tree` |
| `ctx_setting_iid` | 0 < r | 0 < r_2 ∧ r < 1 ∧ Real.log (r_1 / r_2) / r ≤ ↑… [24299d] | +6 | `non-tree` |
| `ctx_setting_iid` | 0 < r | v_TwoLayerFactorState.a x ^ 2 < f x / 2 ∧ 0 <… [e90d74] | +10 | `non-tree` |
| `ctx_setting_iid` | 0 < r | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | +10 | `non-tree` |
| `ctx_setting_iid` | 0 < r | v_TwoLayerFactorState.a x ≤ √(f x) ∧ 0 < v_Two… [3e7bdd] | +7 | `non-tree` |
| `ctx_setting_iid` | 0 < r | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [99c804] | +14 | `non-tree` |
| `ctx_setting_iid` | 0 < r | ∀ (z : α), f z ∈ Set.Icc (-r) r ∧ 0 < r ∧ 0 ≤… [07c0b3] | +6 | `non-tree` |
| `ctx_setting_iid` | 0 < r | 0 < r ∧ 1 ≤ k | +5 | `non-tree` |
| `ctx_setting_iid` | 0 < r | 0 < r ∧ 1 ≤ n | +2 | `yes` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [2fb1cf] | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_2 ∧ ∀ (y : β), ℓ… [c95c48] | +10 | `non-tree` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [2fb1cf] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (y : β), ℓ_… [283f36] | +7 | `yes` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [2fb1cf] | Real.log ((∑ y, ∑ j, (ℓ_4 y j - r / (r + r_2)… [f042a0] | +6 | `yes` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [947bb6] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [5e2d5c] | +2 | `yes` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [947bb6] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [a010a9] | +4 | `yes` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [947bb6] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [ac8cba] | +3 | `yes` |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [947bb6] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [2fb1cf] | +2 | `yes` |
| `ctx_setting_wellposed` | ProbabilityTheory.IsMarkovKernel s.task | OpenTheory.Assumptions.Task.Deterministic s.task f | +2 | `yes` |
| `ctx_setting_wellposed` | ProbabilityTheory.IsMarkovKernel s.task | OpenTheory.Assumptions.Population.Probability… [09dd30] | +3 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [5351e2] | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [79d96b] | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [5351e2] | OpenTheory.Assumptions.Holds v_Region f ∧ ∀ (s… [0d5d1d] | +1 | `yes` |
| `ctx_setting_wellposed` | v_Chain.IgnoresPast | v_Chain.IgnoresPast ∧ Nonempty α | +3 | `yes` |
| `ctx_setting_wellposed` | s.sampling = s_1.sampling | s ∈ v_Region ∧ ∀ A ∈ E, MeasureTheory.IsProbab… [e61397] | +6 | `yes` |
| `ctx_setting_wellposed` | ProbabilityTheory.IsMarkovKernel κ | OpenTheory.Assumptions.Task.Deterministic κ f | +3 | `yes` |
| `ctx_setting_wellposed` | Measurable f | Measurable f ∧ ∀ (x_2 : α), κ x_2 = MeasureThe… [de3309] | +2 | `yes` |
| `ctx_setting_wellposed` | Measurable f | OpenTheory.Assumptions.Task.Deterministic κ f | +3 | `non-tree` |
| `ctx_setting_wellposed` | MeasureTheory.Integrable (s.pointLoss x) s.law | ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ MeasureTh… [8e4666] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting s | OpenTheory.Generative.WellPosedSetting s ∧ Ope… [5faec5] | +3 | `yes` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure v_AdaptiveP… [4322e4] | ∀ (u : γ), v_AdaptiveProtocol.initData u = P ∧… [269e88] | +8 | `yes` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure v_AdaptiveP… [4322e4] | MeasureTheory.IsProbabilityMeasure P ∧ Measure… [595e48] | +7 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.ta… [c216d2] | OpenTheory.Generative.WellPosedSetting s ∧ Ope… [5faec5] | +12 | `non-tree` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure s.sampling | OpenTheory.Generative.WellPosedSetting s | +12 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds (v_Region \ v_Reg… [24b17a] | OpenTheory.Assumptions.Holds v_Region_1 f ∧ v_… [e531ab] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic κ f | ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [bc0909] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic κ f | OpenTheory.Assumptions.Task.FactorsThrough f g… [6d0b12] | +2 | `yes` |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 | OpenTheory.Assumptions.Holds v_Region_1 f ∧ v_… [e531ab] | +3 | `non-tree` |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 | OpenTheory.Generative.NativeRegionInconsistent… [15e968] | +2 | `yes` |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 | OpenTheory.Pillars.Universal v_Region_1 f r ∧… [b0c18d] | +2 | `yes` |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 | OpenTheory.Pillars.Identifiable v_Region_1 f ∧… [0daffb] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Task.Deterministic s.ta… [c216d2] | +2 | `yes` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P | ∀ (u : γ), v_AdaptiveProtocol.initData u = P ∧… [269e88] | +7 | `non-tree` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P | MeasureTheory.IsProbabilityMeasure P ∧ Measure… [595e48] | +6 | `non-tree` |
| `ctx_setting_wellposed` | Nonempty α | v_Chain.IgnoresPast ∧ Nonempty α | +3 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting s ∧ Ope… [5faec5] | OpenTheory.Generative.WellPosedSetting s ∧ Ope… [c113ba] | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region g | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [5351e2] | +3 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [db5c53] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [5351e2] | +3 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [ceb9af] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds (v_Region \ v_Reg… [24b17a] | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [9dd884] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds (v_Region ∩ v_Reg… [758492] | +1 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | v_ObjectiveExpr.isMinimax = false | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ t ∈ E, Measurable t ∧ ∀ t ∈ E, ∀ (x : α), t… [2d9777] | +4 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | k ≤ Fintype.card Bool | +11 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic κ_1… [7b0b82] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel s.task | +1 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ (t : ℕ) (d : α), Measurable ((OpenTheory.Gen… [0ff110] | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | v_Chain.IgnoresPast | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Holds (g x) f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Dirac x μ | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | Nonempty β | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [6b4bab] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | s.sampling = s_1.sampling | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel κ | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | Measurable f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.Integrable (s.pointLoss x) s.law | +1 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure v_AdaptiveP… [4322e4] | +4 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel (v_AdaptivePr… [469167] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.CovariateShift μ κ S | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure s.sampling | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | v_Region ⊆ v_Region_1 | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure P ∧ OpenTheory.A… [6a9caa] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.ResidualMLP k k_1 f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.SelectionBiased P f S | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure P | +5 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | s.empRisk f x ≤ s.empRisk f y + r_1 ∧ s.risk x… [f2720c] | +5 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic κ g… [6a3af3] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | Nonempty α | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.FourierSparse k f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure S | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.GroupLaw f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ (g_1 : α → ↑unitInterval → β), f g_1 → g g_1… [c24387] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure μ ∧ f ∈ v_TestClass.tests | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Holds v_Region g | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Holds v_Region f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | NeZero p | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.ImportanceWeighted P Q S | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | E ⊆ E_1 | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ (s : OpenTheory.Assumptions.Setting α β γ α_… [3b9719] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [c2de34] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.ModelIsHom… [c7782d] | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Probability… [d76241] | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasurableSet E | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ (t : ℕ) (d : α), Measurable (v_Algorithm.ste… [88056f] | +4 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.TorchMLP f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.RandomSize.IsStoppingTime f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | f ∈ E | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.Bootstrap f S | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [d76241] | OpenTheory.Assumptions.Population.Probability… [09dd30] | +2 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [09dd30] | OpenTheory.Generative.WellPosedSetting s | +10 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.TorchMLP f | OpenTheory.Assumptions.Architecture.GrammarMLP… [4f7211] | +3 | `yes` |
| `ctx_singular_slt` | OpenTheory.HilbertSchmidt.opn (OpenTheory.Rank… [be147a] | r_2 < r - r_1 ∧ r_1 < r_2 ∧ OpenTheory.Hilbert… [326b80] | +3 | `yes` |
| `ctx_singular_slt` | 0 < r ∧ 0 < r_1 | 0 < r ∧ v_Matrix_2 * v_Matrix_2.transpose = 1… [f15706] | +11 | `yes` |
| `ctx_singular_slt` | 0 < r ∧ 0 < r_1 | 0 < r_4 ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 ≤ r_… [25c8ee] | +16 | `yes` |
| `ctx_singular_slt` | 0 < r ∧ 0 < r_1 | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_1 ∧ r_1 ≤… [3555a2] | +6 | `yes` |
| `ctx_singular_slt` | 0 < r ∧ 0 < r_1 | 0 < r_2 ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ v_Matr… [d448c1] | +12 | `yes` |
| `ctx_singular_slt` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 < r_1 ∧ OpenTheory.Singular.IsRLCT f… [89d54e] | +3 | `yes` |
| `ctx_singular_slt` | r_1 < r ∧ 0 < r_1 ∧ Module.finrank ℝ α = k ∧ ∀… [5d4a7c] | r_1 < r ∧ 1 ≤ r_2 ∧ 0 < r_1 ∧ Module.finrank ℝ… [92c96d] | +3 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ 0 < r_1 | +6 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ -1 < r_1 | +2 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ r ^ 2 < r_1 | +2 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ Module.finrank ℝ α = k ∧ Module.finran… [d14201] | +9 | `yes` |
| `ctx_singular_slt` | 0 < r | r < 1 ∧ 0 < r | +2 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ∀ a ∉ v_Finset, f… [3bb0b9] | +7 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ v_Matrix_2 * v_Matrix_2.transpose = 1… [1db9ac] | +9 | `yes` |
| `ctx_singular_slt` | 0 < r | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_3 ∧ ∀ (k :… [ad66a1] | +7 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r_2 ∧ 0 < r ∧ 1 < r * r_1 | +4 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ r < r_1 / (↑k + 1) | +2 | `yes` |
| `ctx_singular_slt` | 0 < r | r * \|∏ i, v_EuclideanSpace.ofLp i ^ f i\| ≤ 0 ∧ 0 < r | +2 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ r_2 ∈ Metric.ball r_1 1 ∧ ∀ (x : ℝ), \… [9e100f] | +3 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ Measurable f ∧ ∀ (u : ℝ), \|f u\| ≤ 1… [f8ecc4] | +3 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ ∀ (k : ℕ), 0 ≤ f k | +2 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | +6 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ \|r_1\| ≤ r_2 | +4 | `yes` |
| `ctx_singular_slt` | 0 < r | v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ 0 < r_… [604230] | +13 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r_2 ∧ 0 < r ∧ r * r_1 < 1 | +4 | `yes` |
| `ctx_singular_slt` | 0 < r | 0 < r ∧ ∀ (i : Fin k), v_EuclideanSpace.ofLp i… [9976f3] | +2 | `yes` |
| `ctx_singular_slt` | 0 < r | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ OpenTheory.Trunc… [3d64d0] | +6 | `yes` |
| `ctx_singular_slt` | AnalyticOnNhd ℝ f ↑v_Opens ∧ ∀ x ∈ v_Opens, ∃ᶠ… [2200c3] | tsupport g ⊆ ↑v_Opens ∧ Continuous g ∧ Analyti… [ec84b7] | +7 | `yes` |
| `ctx_singular_slt` | ∀ (t : ℝ), HasDerivAt f (OpenTheory.Plateau.gr… [fcabe6] | ∀ (t : ℝ), HasDerivAt f (OpenTheory.Plateau.gr… [83977d] | +2 | `yes` |
| `ctx_singular_slt` | IsUnit v_ContinuousLinearMap ∧ v_ContinuousLin… [9b8003] | ∀ (c : β), 0 ≤ g c ∧ IsUnit v_ContinuousLinear… [c4e8e7] | +5 | `yes` |
| `ctx_singular_slt` | v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ v_Matr… [391495] | v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ 0 < r_… [604230] | +36 | `non-tree` |
| `ctx_singular_slt` | v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ v_Matr… [391495] | v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ k_2 ≤… [59ea9d] | +37 | `yes` |
| `ctx_singular_slt` | 0 < r ∧ v_Matrix_2 * v_Matrix_2.transpose = 1… [1db9ac] | k_3 < k ∧ 0 < r ∧ v_Matrix_2 * v_Matrix_2.tran… [e1c910] | +4 | `yes` |
| `ctx_singular_slt` | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ ∀ (i : ℕ), r ^ 2 < f i | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ g 0 = OpenTheory… [a89653] | +5 | `yes` |
| `ctx_singular_slt` | r_2 < r - r_1 ∧ r_1 < r_2 ∧ OpenTheory.Hilbert… [326b80] | r_2 < r - r_1 ∧ r_1 < r_2 ∧ (OpenTheory.RankTr… [27e162] | +3 | `yes` |
| `ctx_singular_slt` | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_3 ∧ ∀ (k :… [ad66a1] | v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ k_2 ≤… [59ea9d] | +7 | `non-tree` |
| `ctx_singular_slt` | -1 < r | 0 ≤ r_1 ∧ -1 < r | +3 | `yes` |
| `ctx_singular_slt` | IsUnit v_ContinuousLinearMap ∧ v_ContinuousLin… [b84e03] | IsUnit v_ContinuousLinearMap ∧ v_ContinuousLin… [9b8003] | +6 | `yes` |
| `ctx_singular_slt` | v_ContinuousLinearMap = ContinuousLinearMap.id… [8f94b1] | IsUnit v_ContinuousLinearMap ∧ v_ContinuousLin… [9b8003] | +5 | `non-tree` |
| `ctx_singular_slt` | 0 < r_1 | 0 < r ∧ 0 < r_1 | +31 | `non-tree` |
| `ctx_singular_slt` | 0 < r_1 | r_1 < r ∧ 0 < r_1 ∧ Module.finrank ℝ α = k ∧ ∀… [5d4a7c] | +11 | `yes` |
| `ctx_singular_slt` | 0 < r_1 | r_1 ^ 2 < r ∧ 0 < r_1 | +6 | `yes` |
| `ctx_singular_slt` | 0 < r_1 | 0 < r_1 ∧ r = 0 | +2 | `yes` |
| `ctx_singular_slt` | 0 < r_1 | r_1 < r ∧ 0 < r_1 ∧ ∀ (i : Fin k_1), ⋯.eigenva… [215b61] | +11 | `yes` |
| `ctx_singular_slt` | OpenTheory.Plateau.gap v_State = 0 | 0 < r ∧ v_Matrix_2 * v_Matrix_2.transpose = 1… [f15706] | +44 | `non-tree` |
| `ctx_singular_slt` | OpenTheory.Plateau.gap v_State = 0 | 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.Plateau… [796ff5] | +37 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | OpenTheory.HilbertSchmidt.opn (OpenTheory.Rank… [be147a] | +4 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | ∀ (i : Fin k), -1 < ↑(g i) + 2 * ↑(f i) * r | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | r_1 < \|r\| | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 0 < r | +29 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | IsMonomialAt k f x | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | ∀ (i : Fin k), 0 < f i → r ≤ (↑(g i) + 1) / (2… [a6a4e4] | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 0 < r_2 ∧ Finite α ∧ ∀ (i : α), g i → 1 < f i… [d60c77] | +6 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | AnalyticOnNhd ℝ f ↑v_Opens ∧ ∀ x ∈ v_Opens, ∃ᶠ… [2200c3] | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | ∀ (i : Fin k), Measurable (ℓ i) | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | IsProperMap f ∧ Set.BijOn f (f ⁻¹' {x \| g ↑x… [935055] | +4 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | v_LinearMap.IsSymmetric ∧ ∀ (y : α), v_LinearM… [6175d5] | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | ∀ (t : ℝ), HasDerivAt f (OpenTheory.Plateau.gr… [fcabe6] | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ v_Matr… [391495] | +6 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | -1 < r | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | IsUnit v_ContinuousLinearMap ∧ v_ContinuousLin… [b84e03] | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | v_ContinuousLinearMap = ContinuousLinearMap.id… [8f94b1] | +4 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | \|r\| ≤ r_2 | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 0 < r_1 | +4 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 1 ≤ r ∧ 0 < f v_Fin | +4 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | OpenTheory.Plateau.gap v_State = 0 | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | g r = f_2 r ∧ ContDiff ℝ 1 f ∧ ContinuousOn f_… [6ef9d6] | +7 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | ∀ (i : Fin k), v_EuclideanSpace.ofLp i ≠ 0 | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 0 ≤ r_1 | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | Module.finrank ℝ α = k | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | f_2 ∈ OpenTheory.Singular.cube k | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 1 ≤ k | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 0 ≤ r | +6 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | r_2 ≠ 0 | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | r_1 ≠ 0 | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | v_Matrix_1 * v_Matrix_1.transpose = 1 ∧ v_Matr… [5529af] | +6 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | y ∈ (extChartAt (modelWithCornersSelf ℝ (Eucli… [78e215] | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 0 < r_2 ∧ r * r_1 < 1 | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | \|r_1\| ≤ r_2 | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | IsMonomialAt k (fun q => (fderiv ℝ (Subtype.va… [cfff14] | +5 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | v_EuclideanSpace ∈ (extChartAt (modelWithCorne… [f729c0] | +3 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | v_Matrix * v_Matrix.transpose = 1 | +5 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | v_Int_3 < v_Int ∧ v_Int_3 < v_Int_1 ∧ v_Int_3 < v_Int_2 | +4 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | ∀ (z : ℝ), \|f z\| ≤ r + r_1 * z ^ 2 ∧ Measure… [ed731d] | +3 | `yes` |
| `ctx_singular_slt` | 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (z : ℝ), \|g z\| ≤ r_2 + r… [2e6597] | +11 | `yes` |
| `ctx_singular_slt` | 0 ≤ r_1 | 0 ≤ r_1 ∧ -1 < r | +3 | `non-tree` |
| `ctx_singular_slt` | 0 ≤ r_1 | 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ∀ a ∉ v_Finset, f… [3bb0b9] | +34 | `non-tree` |
| `ctx_singular_slt` | 0 ≤ r_1 | 1 ≤ r ∧ 0 < r_6 ∧ 0 ≤ r_7 ∧ 0 < r_5 ∧ 0 ≤ r_3… [41c82e] | +11 | `yes` |
| `ctx_singular_slt` | 0 ≤ r_1 | 0 < r_2 ∧ r * r_1 < 1 ∧ 0 ≤ r_1 | +4 | `yes` |
| `ctx_singular_slt` | 0 ≤ r_1 | 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +10 | `yes` |
| `ctx_singular_slt` | 0 ≤ r_1 | \|r - r_1\| ≤ r_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 | +8 | `yes` |
| `ctx_singular_slt` | 0 ≤ r_1 | 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.Plateau… [796ff5] | +37 | `non-tree` |
| `ctx_singular_slt` | Module.finrank ℝ α = k | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | +5 | `yes` |
| `ctx_singular_slt` | Module.finrank ℝ α = k | Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | +5 | `yes` |
| `ctx_singular_slt` | 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ r_5 ∧ 0 ≤ r_4 | +2 | `yes` |
| `ctx_singular_slt` | 0 < r ∧ ∀ (k : ℕ), 0 ≤ f k | 0 < r ∧ v_Matrix_2 * v_Matrix_2.transpose = 1… [f15706] | +15 | `non-tree` |
| `ctx_singular_slt` | 0 < r ∧ ∀ (k : ℕ), 0 ≤ f k | 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.Plateau… [796ff5] | +8 | `non-tree` |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | v_LinearMap.IsSymmetric ∧ hA.eigenvalues hn v_… [2673a0] | +2 | `yes` |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | v_LinearMap.IsSymmetric ∧ x ∈ hA.spectralSubsp… [0dc8a1] | +2 | `yes` |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | r ∉ E ∧ v_LinearMap.IsSymmetric ∧ Module.finra… [7dfd44] | +3 | `yes` |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α =… [ed5cd3] | +3 | `yes` |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | x ∈ hA.spectralSubspace hn E ∧ v_LinearMap.IsS… [780429] | +3 | `yes` |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α =… [665012] | +3 | `yes` |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | x ∈ hA.spectralSubspace hn E ∧ v_LinearMap.IsS… [a6a8bf] | +3 | `yes` |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | v_LinearMap.IsSymmetric ∧ hA.eigenvalues hn v_… [18ff04] | +2 | `yes` |
| `ctx_singular_slt` | 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ ∀ (i : ℕ), r ^ 2 < f i | +4 | `yes` |
| `ctx_singular_slt` | 0 ≤ r | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (z : ℝ), \|g z\| ≤ r_2 + r… [2e6597] | +7 | `non-tree` |
| `ctx_singular_slt` | 0 ≤ r | 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +6 | `non-tree` |
| `ctx_singular_slt` | 0 ≤ r | \|r - r_1\| ≤ r_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 | +4 | `non-tree` |
| `ctx_singular_slt` | 0 ≤ r | 0 ≤ r ∧ ∀ (i : Fin k_1) (j : Fin k), ↑i ≠ ↑j →… [a7879b] | +3 | `yes` |
| `ctx_singular_slt` | r_1 ≠ 0 | r_1 ≠ 0 ∧ r ≠ 0 | +2 | `yes` |
| `ctx_singular_slt` | Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | r_1 < r ∧ 0 < r_1 ∧ Module.finrank ℝ α = k ∧ ∀… [5d4a7c] | +8 | `non-tree` |
| `ctx_singular_slt` | Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | 0 < r ∧ Module.finrank ℝ α = k ∧ Module.finran… [d14201] | +31 | `non-tree` |
| `ctx_singular_slt` | Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | Module.finrank ℝ α = k ∧ x ∈ ⋯.spectralSubspac… [3b006d] | +2 | `yes` |
| `ctx_singular_slt` | Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | ‖y‖ = 1 ∧ ‖x‖ = 1 ∧ Module.finrank ℝ α = k ∧ M… [3e9aec] | +3 | `yes` |
| `ctx_singular_slt` | Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | r_1 < r ∧ 0 < r_1 ∧ ∀ (i : Fin k_1), ⋯.eigenva… [215b61] | +8 | `non-tree` |
| `ctx_singular_slt` | v_Matrix_1 * v_Matrix_1.transpose = 1 ∧ v_Matr… [5529af] | v_Matrix_1 * v_Matrix_1.transpose = 1 ∧ v_Matr… [1513f4] | +2 | `yes` |
| `ctx_singular_slt` | v_Matrix_1 * v_Matrix_1.transpose = 1 ∧ v_Matr… [5529af] | v_Matrix_1 * v_Matrix_1.transpose = 1 ∧ v_Matr… [c6238f] | +2 | `yes` |
| `ctx_singular_slt` | 0 < r_2 ∧ r * r_1 < 1 | 0 < r_2 ∧ r * r_1 < 1 ∧ 0 ≤ r_1 | +3 | `non-tree` |
| `ctx_singular_slt` | 0 < r_2 ∧ r * r_1 < 1 | 0 < r_2 ∧ 0 < r ∧ r * r_1 < 1 | +30 | `non-tree` |
| `ctx_singular_slt` | \|r_1\| ≤ r_2 | 0 < r ∧ \|r_1\| ≤ r_2 | +30 | `non-tree` |
| `ctx_singular_slt` | ∀ (c : β), 0 ≤ g c ∧ IsUnit v_ContinuousLinear… [c4e8e7] | 0 < g x ∧ ∀ (c : β), 0 ≤ g c ∧ IsUnit v_Contin… [a774e0] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [a6d8d1] | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [32e630] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [a6d8d1] | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [19115e] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [23e469] | +18 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41fc41] | +20 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [dda243] | +9 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [0299a0] | +31 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [33abf7] | +16 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [6f3ba7] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [612670] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [fb28aa] | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [debd98] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [3ab8e3] | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [90d074] | +3 | `yes` |
| `ctx_training_dynamics` | (OpenTheory.DeepResidualScaling.branchOutput v… [c4599c] | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [90d074] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [597137] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [acf621] | +4 | `yes` |
| `ctx_training_dynamics` | ∀ (i : Fin k), ‖f i‖ ≤ r | ∀ (i : Fin k), ‖f i‖ ≤ r ∧ ∃ i, v_Tensor_2.get… [192059] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ ∀ (i : Fin k), 0 < f i | 0 < r ∧ ∀ (i : Fin k), 0 < f i ∧ ∀ (i : Fin k), f i ≤ r | +3 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ f_2 v_Fin_1 = true ∧ 0 ≤ r ∧… [799d28] | +6 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [16120f] | +6 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ v_Tensor_1.getScalar v_Fin =… [2370d4] | +5 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ f v_Fin_1 = true ∧ ∀… [b305a8] | +5 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [8747dc] | +8 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ v_Tensor.getScalar v… [a475fe] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [280e69] | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [597137] | +19 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [280e69] | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [40edb9] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [280e69] | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [a3d7de] | +37 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [280e69] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [161304] | +12 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [280e69] | 0 < k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i : Fin k_1),… [77803f] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [280e69] | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [6b02db] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [597137] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ ‖v_Parameters_1‖ ≤ 2 * r ∧ 0 ≤ r ∧ ‖… [fd5102] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ NeZero k… [612dec] | +20 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41fc41] | +13 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [5b46c4] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 :… [48b187] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [7305ef] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [a3d7de] | +37 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_4 | 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_2 ∧… [c3534f] | +26 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_4 | r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [8442a7] | +9 | `yes` |
| `ctx_training_dynamics` | ∀ t < k_1, (OpenTheory.DeepResidualScaling.bra… [72a8d9] | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [debd98] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [8c1d8e] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [f2210b] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [8c1d8e] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [ab8490] | +5 | `yes` |
| `ctx_training_dynamics` | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [8b174e] | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [a69100] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ NeZero k… [612dec] | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [0299a0] | +4 | `non-tree` |
| `ctx_training_dynamics` | LipschitzWith c f | LipschitzWith c f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [a47bd5] | +3 | `yes` |
| `ctx_training_dynamics` | LipschitzWith c f | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_3 h i‖ ≤… [92d8e5] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [4020f9] | +17 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 2 * r_1 * (f x - r) ≤ ‖y‖ ^ 2 ∧ f (x… [2b2fd6] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ \|1 - r_1 * (OpenTheory.MLPCompariso… [7a7630] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [e608af] | +14 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < k ∧ 0 < r_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 < r_1 ∧ r_3 < r_4 | +24 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_2 * ↑(OpenTheory… [b8fac1] | +22 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [bd93f3] | +12 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | +22 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < k ∧ 0 < r_2 ∧ 0 < r_3 ∧ (r ^ 2 + r_1 ^ 2)… [ded471] | +8 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [da1058] | +18 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 < r ∧ r < r_1 | +8 | `yes` |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < f i | 0 < r ∧ ∀ (i : Fin k), 0 < f i | +8 | `yes` |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < f i | v_Parameters.ofLp v_Fin ≠ 0 ∧ f v_Fin < r ∧ ∀… [d087ff] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [23e469] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [4901a4] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [c7f662] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [657466] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [be6dde] | +12 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [280e69] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [c4d53c] | +9 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧ ‖OpenThe… [9ca785] | +14 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 < k_1 ∧ MeasureTheory.Integrable (fun z => ‖… [94d9cb] | +15 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧ ‖OpenThe… [f1b4ef] | +9 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheory.MLPFix… [173e38] | +12 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [45def5] | +12 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [cdae5b] | +19 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_2 ∧ (OpenTheory.Attention.rowWeights v_T… [a41842] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_2 ∧ 0 < r_1 | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_3 ∧ r ≤ r_1 ∧ 0 ≤ r_2 | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [b90c57] | +11 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [f2210b] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [0436fb] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPBatchTraj… [d7da8f] | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * ‖OpenTheory.ML… [1c9983] | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧ ‖OpenThe… [f1b4ef] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [8c1d8e] | +1 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [a6d8d1] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [be6dde] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < r ∧ ∀ (i : Fin k), 0 < f i | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧ ‖OpenThe… [9ca785] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheory.MLPFix… [173e38] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < r ∧ 2 * r * v_ICLRegime.cEff ≤ 1 | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 < r ∧ 1 ≤ k_2 | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.IsOrthoProjector… [816fad] | +9 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [a0d949] | +16 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 < r ∧ 0 < r_1 | +14 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [7d4bfb] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [a718e2] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < r | r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [8442a7] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < r_2 ∧ 0 < r ∧ r < r_1 | +6 | `non-tree` |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < g i | f (OpenTheory.PreconditionedDescent.preconditi… [fe32de] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.initialOu… [78c809] | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [a6d8d1] | +9 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.initialOu… [78c809] | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [5af7ae] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [548f1c] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [8372fb] | +11 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [bc332d] | +16 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 < r_1 ∧ OpenTheory.KernelRidge.kerne… [10f5d5] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | r ≤ 2 / r_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [f8bb97] | +11 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [1b8f90] | +12 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.σ… [b2a108] | 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [61a215] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [65518a] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [7ffb7f] | +2 | `yes` |
| `ctx_training_dynamics` | (OpenTheory.Attention.rowWeights v_Tensor_1 v_… [4f0b05] | 0 ≤ r_2 ∧ (OpenTheory.Attention.rowWeights v_T… [a41842] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 1 ≤ k_2 | 0 < r_2 ∧ 0 < k_1 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 < r… [47847a] | +26 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [dfc129] | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [5b46c4] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [fb28aa] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ f_2 v_Fin_1 = true ∧ 0 ≤ r ∧… [799d28] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [c4d53c] | +9 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [d8006e] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [312eef] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [a384bf] | +8 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (t : ℕ) (j : Fin k), (g x)… [ce06d2] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPBatchTraj… [d7da8f] | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧ ‖OpenThe… [f1b4ef] | +9 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ 0 < r_1 | +12 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.σ… [b2a108] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [cdae5b] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv f a - deriv f b\|… [31770a] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [16120f] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ v_Tensor.getScalar v_Fin = true ∧ ∀ (j… [3f620e] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k ∧ 0 ≤ r | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ f v_Fin_1 = true ∧ ∀… [b305a8] | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [b90c57] | +11 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [587e52] | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ v_Tensor.getScalar v… [a475fe] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [54102b] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [97b42e] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2),… [9a870f] | +19 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [b647c4] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ r_3 ≤ r_4 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [dfc129] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [0e1972] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [f7b69f] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [161304] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2 * r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [95465f] | ∀ (z : γ), ∀ h ∈ v_Finset, v_ContinuousLinearM… [90f634] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41fc41] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [92e2bc] | +2 | `yes` |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true | v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [5b0e09] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [dda243] | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [a0d949] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [0299a0] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [fc4f00] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [5b46c4] | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [e2e99d] | +2 | `yes` |
| `ctx_training_dynamics` | NeZero k | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2),… [9a870f] | +13 | `non-tree` |
| `ctx_training_dynamics` | NeZero k | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ NeZero k… [612dec] | +18 | `non-tree` |
| `ctx_training_dynamics` | NeZero k | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2), \|v_ConvNe… [a5f756] | +8 | `yes` |
| `ctx_training_dynamics` | NeZero k | NeZero k ∧ Function.Injective f | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [b8af2e] | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [4020f9] | +5 | `non-tree` |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖OpenTheory… [c134cb] | MeasureTheory.Integrable (fun z => ‖OpenTheory… [02618a] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [f7b69f] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [9deaac] | +2 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true | ∀ (i : Fin k), ‖f i‖ ≤ r ∧ ∃ i, v_Tensor_2.get… [192059] | +4 | `non-tree` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true | (OpenTheory.Attention.rowWeights v_Tensor_1 v_… [4f0b05] | +3 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [382c11] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [2f12db] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [548f1c] | +15 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [6f3ba7] | +32 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [8372fb] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [9b56f2] | +33 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [bc332d] | +24 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [d42b52] | +33 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | r ≤ 2 / r_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 | +13 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [f8bb97] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [1c5796] | +26 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [a3d7de] | +35 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | MeasureTheory.Integrable (fun z => ‖OpenTheory… [c134cb] | +36 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [1b8f90] | +20 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_2 ∧… [c3534f] | +24 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | MeasureTheory.Integrable (fun z => ‖OpenTheory… [d62dac] | +36 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 + r * v_S… [6b1295] | +21 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1… [4a3d4c] | +32 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ v_Tensor.getScalar v_Fin = true ∧ ∀ (j… [3f620e] | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (j : Fin k), v_Tensor.getS… [abc42f] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ v_Tensor.getScalar v_Fin = true ∧ ∀ (j… [3f620e] | 0 < r_4 ∧ 0 < ↑k - 1 ∧ 0 ≤ r ∧ 0 < r_3 ∧ ∀ (j… [7bd088] | +6 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true ∧ (OpenTheo… [290694] | 0 ≤ r_1 ∧ ∃ i, v_Tensor_1.getScalar i = true ∧… [341922] | +3 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true ∧ (OpenTheo… [290694] | ∃ i, v_Tensor_1.getScalar i = true ∧ ∀ (j : Fi… [b182d3] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 < r_1 ∧ MeasureTheory.IsProbabilityM… [f8c08f] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 < r_1 ∧ OpenTheory.KernelRidge.kerne… [757645] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k ∧ 0 < r_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 < r_1 ∧ r_3 < r_4 | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [1c5796] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [a3d7de] | +21 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_2 ∧… [c3534f] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [3f5df3] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 < r_1 ∧ r_1 * OpenTheory.Generative.… [2583b5] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_2 * ↑(OpenTheory… [b8fac1] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 < r_1 ∧ OpenTheory.RidgeRisk.LabelNoise μ r_2 | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 + r * v_S… [6b1295] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [9ca173] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [a6d8d1] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [597137] | +21 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [9b56f2] | +37 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [bc332d] | +28 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [5af7ae] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧ ‖OpenThe… [9ca785] | +14 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [23e469] | +22 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPBatchTraj… [d7da8f] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheory.MLPFix… [173e38] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [45def5] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [612670] | +39 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [951c55] | +39 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [d42b52] | +37 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41fc41] | +24 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [dda243] | +13 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [a3d7de] | +39 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | MeasureTheory.Integrable (fun z => ‖OpenTheory… [c134cb] | +40 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [3f5df3] | +22 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | MeasureTheory.Integrable (fun z => ‖OpenTheory… [d62dac] | +40 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [7d4bfb] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [f9254b] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [23e469] | +12 | `non-tree` |
| `ctx_training_dynamics` | f (OpenTheory.PreconditionedDescent.preconditi… [fe32de] | 2 * r_1 * (f v_Parameters - r) ≤ ∑ i, v_Parame… [da83b1] | +2 | `yes` |
| `ctx_training_dynamics` | r ≠ 0 | r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [cd0026] | +2 | `yes` |
| `ctx_training_dynamics` | r ≠ 0 | r_1 ≠ 0 ∧ r ≠ 0 | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | 0 < r_2 ∧ 0 < k_1 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 < r… [47847a] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ (1 + r * r_1) ^ (2… [9740fd] | +2 | `yes` |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖OpenTheory… [d62dac] | MeasureTheory.Integrable (fun z => ‖OpenTheory… [48ac2a] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [76869a] | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [3ab8e3] | +2 | `yes` |
| `ctx_training_dynamics` | r_1 ≠ 0 | r_1 ≠ 0 ∧ r ≠ 0 | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [597137] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [b647c4] | +11 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1), \|v_TwoLa… [d860b5] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [dfc129] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [0e1972] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [f7b69f] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [161304] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 :… [48b187] | +15 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [a718e2] | 0 < k_1 ∧ MeasureTheory.Integrable (fun z => ‖… [94d9cb] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [a718e2] | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [6ae417] | +2 | `yes` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [8372fb] | +20 | `non-tree` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [a384bf] | +5 | `non-tree` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [f8bb97] | +20 | `non-tree` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [1c5796] | +27 | `non-tree` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [1b8f90] | +21 | `non-tree` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.IsOrthoProjector… [816fad] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [97b42e] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [b8af2e] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [352791] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [8b174e] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | 0 ≤ r ∧ 0 < r_1 | +11 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_1 | 0 ≤ r_2 ∧ 0 < r_1 | +3 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_1 | 0 < r ∧ 0 < r_1 | +17 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_1 | 0 < k ∧ 0 < r_2 ∧ 0 < r_3 ∧ (r ^ 2 + r_1 ^ 2)… [ded471] | +9 | `non-tree` |
| `ctx_training_dynamics` | v_Population.law (OpenTheory.TrainedRidge.boun… [3738c8] | 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [bd93f3] | +14 | `non-tree` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [382c11] | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [9407df] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [7305ef] | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [33abf7] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2 * r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ ‖v_Parameters_1‖ ≤ 2 * r ∧ 0 ≤ r ∧ ‖… [fd5102] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [5af7ae] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * ‖OpenTheory.ML… [1c9983] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 ∧ 0 ≤ r_1 | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [61a215] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1), \|v_TwoLa… [d860b5] | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2), \|v_ConvNe… [a5f756] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [bd93f3] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [f9254b] | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [8747dc] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | r < 1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ t < k_1, ‖g (t + 1… [1eab9d] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ OpenTheory.RidgeRisk.LabelNoise μ r_2 | 0 < r ∧ 0 < r_1 ∧ MeasureTheory.IsProbabilityM… [6c1508] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ r < r_1 | 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [fe3742] | +5 | `yes` |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [5b0e09] | v_Fin_1 ≠ v_Fin ∧ v_Tensor_1.getScalar v_Fin =… [2370d4] | +3 | `non-tree` |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [5b0e09] | 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [b688fe] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | +2 | `non-tree` |
| `ctx_training_dynamics` | Continuous f | LipschitzWith c f | +1 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k_2), \|v_TwoLayerNet.forward (v_Sa… [7cb0b6] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ t < k_1, ‖g (t + 1) - f (g t)‖ ≤ r ∧ ∀ (a b… [731c57] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (a b : ℝ), \|f a - f b\| ≤ \|a - b\| ∧ ∀ t <… [2864bc] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ 0 < OpenTheory.Precon… [1b6974] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | (OpenTheory.DeepResidualScaling.branchOutput v… [c4599c] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k), ‖f i‖ ≤ r | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_Fin_1 ≠ v_Fin | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finsetᶜ, 0 ≤ g h | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ 0 ≤ r_4 | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ t < k_1, (OpenTheory.DeepResidualScaling.bra… [72a8d9] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ f t ∧ ∀ (t : Fin k), 0 ≤ f_… [0860b7] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < r_2 | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k), 0 < f i | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_TwoLayerNet.act = v_ActivationFunction ∧ ∀ (… [1b6130] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | k_1 ≤ k | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | MeasureTheory.AEStronglyMeasurable (fun z => ‖… [1010b3] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_2 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_ICLRegime.κ₄ = 3 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2 h i‖ ≤… [b42fc3] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < r | +6 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k), 0 < g i | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.initialOu… [78c809] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [9b8ca2] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [851cb6] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ i, (g v_Fin).getScalar i = true ∧ ∀ (i : Fin… [ee1878] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [bffaa4] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ‖v_Parameters_1‖ ≤ r | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [e2a270] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k_1), (g v_Fin).getScalar i = false | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (a b : ℝ), \|v_TwoLayerNet.act.σ a - v_TwoLa… [91d838] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [95465f] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [1908a1] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ r_5 ≤ r_6 ∧ 0 ≤ r_4 | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_Tensor_1.getScalar v_Fin = true | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | NeZero k | +15 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ i, v_Tensor_2.getScalar i = true | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [60a15b] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [d3f837] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i j : Fin k_1), ∑ l, ℓ i l * OpenTheory.coo… [2fd94d] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ i, (g v_Fin).getScalar i = true ∧ ∀ (i : Fin… [5b13cf] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_ActivationFunction.σ 0 ≠ 0 ∧ ∀ (i : Fin k_1)… [537d48] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (h : Fin k), ∃ i, (g h).getScalar i = true ∧… [c0146c] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_2 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), LipschitzWith (f_2 t) (f t) ∧ ∀… [3f8755] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | r ≠ 0 | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [76869a] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | r_1 ≠ 0 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [1efd5f] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | OpenTheory.Generative.ICLLinearAttentionGD.fro… [952fa0] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2 x h i‖… [e19406] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | OpenTheory.IsOrthoProjector v_Matrix_1 | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < r_1 | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [27eaa2] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [397bed] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ m net_sig, net_sig.act = v_ActivationFunctio… [480a55] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finset, v_ContinuousLinearMap (OpenThe… [139e6a] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_TwoLayerNet.act.σ 0 = 0 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_Population.law (OpenTheory.TrainedRidge.boun… [3738c8] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [b00108] | +8 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k_1) (y : α), ‖f v_Parameters t y -… [b916fe] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k_1), v_Dataset i ∈ OpenTheory.Trai… [4be25c] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ↑v_Fin < ↑v_Fin_1 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | f (OpenTheory.PreconditionedDescent.preconditi… [233c4c] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | Continuous f | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [86fef9] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k ∧ 0 < k_1 ∧ 1 < r | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [de021b] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ i, v_Tensor_1.getScalar i = true | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (h : Fin k) (i : Fin k_1), ‖f_3 h i - f_4 h… [16b6fb] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [4ad0dc] | +7 | `yes` |
| `ctx_training_dynamics` | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [33abf7] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [65518a] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [fc4f00] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [730528] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ 1 < r | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | +2 | `non-tree` |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [de021b] | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [e608af] | +16 | `non-tree` |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [de021b] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [b8af2e] | +14 | `non-tree` |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [de021b] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [20ffd1] | +9 | `yes` |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [de021b] | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [da1058] | +20 | `non-tree` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true | ∃ i, v_Tensor_1.getScalar i = true ∧ (OpenTheo… [290694] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [9ca173] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [6f3ba7] | +15 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [9ca173] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [9b56f2] | +16 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [9ca173] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [d42b52] | +16 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [9ca173] | MeasureTheory.Integrable (fun z => ‖OpenTheory… [c134cb] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [9ca173] | MeasureTheory.Integrable (fun z => ‖OpenTheory… [d62dac] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [9ca173] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1… [4a3d4c] | +15 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1… [4a3d4c] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [951c55] | +3 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [c7f662] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [e608af] | +13 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [54102b] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41fc41] | +21 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [20ffd1] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [da1058] | +17 | `non-tree` |
