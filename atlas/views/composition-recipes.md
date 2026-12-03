# OpenTheory Structural Composition Recipes vs. Logical Nesting (`R₂ ⊂ R₁`)

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

> **Separation Principle:** **Structural composition** builds new composed architectures and tasks from atomic primitives using closed combinators (`seq`, `par`, `scan`, `reparam`, `comp`) plus Lean-proved preservation rules. **Logical nesting** (`R₂ ⊂ R₁`) adds assumptions to restrict an assumption region so ceilings inherit downward without constructing a new object.

- **Recipes Source:** `lean-graph` · **Structural Recipes:** 20 (architecture=14, bridge-transfer=2, computational-cost=1, dynamics-composition=1, functional-analysis=1, transfer-composition=1)
- **Logical Nesting Edges (`R₂ ⊂ R₁`):** 527 Hasse cover inclusions across 17 contexts

## 1. Closed Structural Combinators & Preservation Rules

| Combinator | Lean Syntax Anchor | Recipes | Semantics |
|---|---|---|---|
| `seq` | `Models.Grammar.Arch.seq` | 16 | Sequential layer/block composition (f₂ ∘ f₁ with concatenated parameter ABI `ps ++ qs`) |
| `par` | `Models.Grammar.Arch.par` | 8 | Parallel branch/residual composition (`par`, `fork`, `residual`) |
| `scan` | `Models.Grammar.Arch.scan` | 2 | Fixed-horizon unrolled recurrence / trajectory scan |
| `reparam` | `Models.Grammar.Arch.reparam` | 4 | Closed parameter reindexing / weight tying / gauge reindexing (`ParamMap`) |
| `comp` | `Function.comp` | 3 | Task / map functional composition (`g ∘ f` preserving Lipschitz, continuity, measurability, sub… |
| `union` | `MeasureTheory.measure_union_le` | 0 | Shared-measure failure event union composition (`δ₁ + δ₂`) |
| `kernel-comp` | `ProbabilityTheory.Kernel.comp` | 0 | Markov kernel / pushforward data-processing composition (`klDiv` / `dataLaw`) |
| `product-coupling` | `OpenTheory.Bridge.Holds.near` | 0 | Quantitative Near-ball & coupled localization-plus-training transfer composition |

## 2. Clickable Composition Recipes (Architectures, Tasks & Multi-Step Derivations)

<details><summary><strong>[architecture]</strong> 2-Stage Grammar-Composed DeepReLUMLP (deepReluMlpFoldArch): Exact Task-2 lo… (`seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_deepReLUMLP_grammar_seq` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Grammar.Properties.deepReluMlp; OpenTheory.Generative.ModArithArchitectures.foldModLinearSpec
- **Composed Output:** 2-Stage Grammar-Composed DeepReLUMLP (deepReluMlpFoldArch): Exact Task-2 logits ∧ Continuous ∧ IsPiecewiseAffine ∧ Whit…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_exact_relabelTarget` (`OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_exact_relabelTarget`)
  1. `OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_piecewiseAffine_and_continuous` (`OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_piecewiseAffine_and_continuous`)
  1. `OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_foldMod_grammar_exact` (`OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_foldMod_grammar_exact`)
  1. `OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_composed_arch_whitebox_checkable` (`OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_composed_arch_whitebox_checkable`)
- **Lean Anchors:** `OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_composed_arch_whitebox_checkable`, `OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_exact_relabelTarget`, `OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_foldMod_grammar_exact`, `OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_piecewiseAffine_and_continuous`

</details>

<details><summary><strong>[architecture]</strong> 2-Stage Composed QuadMLP for Task 2 ((a+b) mod p) mod q: Exact margin-p Tas… (`comp`, `seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_quadMLP_foldMod_comp` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithArchitectures.fourierQuadMLP; OpenTheory.Generative.ModArithArchitectures.foldModMatrix
- **Composed Output:** 2-Stage Composed QuadMLP for Task 2 ((a+b) mod p) mod q: Exact margin-p Task-2 logits ∧ exact p-sparsity ∧ factor-p par…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithArchitectures.quadMLP_exact_relabelTarget` (`OpenTheory.Generative.ModArithArchitectures.quadMLP_exact_relabelTarget`)
  1. `OpenTheory.Generative.ModArithArchitectures.foldModMatrix_nnz` (`OpenTheory.Generative.ModArithArchitectures.foldModMatrix_nnz`)
  1. `OpenTheory.Generative.ModArithArchitectures.compose_exact_logits_with_foldMod` (`OpenTheory.Generative.ModArithArchitectures.compose_exact_logits_with_foldMod`)
  1. `OpenTheory.Generative.ModArithArchitectures.quadMLP_foldMod_exact` (`OpenTheory.Generative.ModArithArchitectures.quadMLP_foldMod_exact`)
  1. `OpenTheory.Generative.ModArithArchitectures.compositional_vs_flat_param_bound` (`OpenTheory.Generative.ModArithArchitectures.compositional_vs_flat_param_bound`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithArchitectures.compose_exact_logits_with_foldMod`, `OpenTheory.Generative.ModArithArchitectures.compositional_vs_flat_param_bound`, `OpenTheory.Generative.ModArithArchitectures.foldModMatrix_nnz`, `OpenTheory.Generative.ModArithArchitectures.quadMLP_exact_relabelTarget`, `OpenTheory.Generative.ModArithArchitectures.quadMLP_foldMod_exact`

</details>

<details><summary><strong>[architecture]</strong> 2-Stage Composed SelectiveSSM / LTISSM for Task 2: Exact margin-p Task-2 lo… (`scan`, `seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_ssm_scan_foldMod_comp` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithArchitectures.fourierSelectiveSSM; OpenTheory.Generative.ModArithArchitectures.fourierLTISSM; OpenTheory.Generative.ModArithArchitectures.foldModMatrix
- **Composed Output:** 2-Stage Composed SelectiveSSM / LTISSM for Task 2: Exact margin-p Task-2 logits via SO(2) recurrent scan + foldModMatri…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithArchitectures.selectiveSSM_exact_relabelTarget` (`OpenTheory.Generative.ModArithArchitectures.selectiveSSM_exact_relabelTarget`)
  1. `OpenTheory.Generative.ModArithArchitectures.selectiveSSM_foldMod_exact` (`OpenTheory.Generative.ModArithArchitectures.selectiveSSM_foldMod_exact`)
  1. `OpenTheory.Generative.ModArithArchitectures.ltiSSM_foldMod_exact` (`OpenTheory.Generative.ModArithArchitectures.ltiSSM_foldMod_exact`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithArchitectures.ltiSSM_foldMod_exact`, `OpenTheory.Generative.ModArithArchitectures.selectiveSSM_exact_relabelTarget`, `OpenTheory.Generative.ModArithArchitectures.selectiveSSM_foldMod_exact`

</details>

<details><summary><strong>[architecture]</strong> 2-Stage Composed Attention / Depth-L Residual Transformer for Task 2: Exact… (`par`, `seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_transformer_foldMod_comp` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithArchitectures.fourierOneLayerAttn; OpenTheory.Generative.ModArithArchitectures.fourierDepthLTransf…; OpenTheory.Generative.ModArithArchitectures.foldModMatrix
- **Composed Output:** 2-Stage Composed Attention / Depth-L Residual Transformer for Task 2: Exact margin-p Task-2 logits across OneLayerAtten…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithArchitectures.transformer_exact_relabelTarget` (`OpenTheory.Generative.ModArithArchitectures.transformer_exact_relabelTarget`)
  1. `OpenTheory.Generative.ModArithArchitectures.oneLayerAttn_foldMod_exact` (`OpenTheory.Generative.ModArithArchitectures.oneLayerAttn_foldMod_exact`)
  1. `OpenTheory.Generative.ModArithArchitectures.depthLTransformer_foldMod_exact` (`OpenTheory.Generative.ModArithArchitectures.depthLTransformer_foldMod_exact`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithArchitectures.depthLTransformer_foldMod_exact`, `OpenTheory.Generative.ModArithArchitectures.oneLayerAttn_foldMod_exact`, `OpenTheory.Generative.ModArithArchitectures.transformer_exact_relabelTarget`

</details>

<details><summary><strong>[architecture]</strong> Residual MLP Block (residualMlp): OpenTheory.Grammar.Properties.IsPiecewise… (`par` · <code>ctx_l3_contexts</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_arch_par_residual_piecewise_affine` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Grammar.Atom.id; OpenTheory.Grammar.Atom.linear; OpenTheory.Grammar.Atom.relu; OpenTheory.Grammar.Atom.add
- **Composed Output:** Residual MLP Block (residualMlp): OpenTheory.Grammar.Properties.IsPiecewiseAffine
- **Preservation Steps:**
  1. `OpenTheory.Grammar.Arch.eval_par_append` (`OpenTheory.Grammar.Arch.eval_par_append`)
  1. `OpenTheory.Grammar.Properties.isPiecewiseAffine_add` (`OpenTheory.Grammar.Properties.isPiecewiseAffine_add`)
  1. `OpenTheory.Grammar.Properties.residualMlp_piecewiseAffine` (`OpenTheory.Grammar.Properties.residualMlp_piecewiseAffine`)
- **Lean Anchors:** `OpenTheory.Grammar.Arch.eval_par_append`, `OpenTheory.Grammar.Properties.isPiecewiseAffine_add`, `OpenTheory.Grammar.Properties.residualMlp_piecewiseAffine`

</details>

<details><summary><strong>[architecture]</strong> Unrolled T-step recurrent / state-space architecture with tied parameters: … (`reparam`, `scan` · <code>ctx_l3_contexts</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_arch_scan_reparam` (Sequent: `—`)
- **Atomic Inputs:** Recurrent/SSM step cell; Weight-sharing ParamMap
- **Composed Output:** Unrolled T-step recurrent / state-space architecture with tied parameters: Compositional scan & reparameterization sema…
- **Preservation Steps:**
  1. `OpenTheory.Grammar.Arch.eval_scan` (`OpenTheory.Grammar.Arch.eval_scan`)
  1. `OpenTheory.Grammar.Arch.eval_reparam` (`OpenTheory.Grammar.Arch.eval_reparam`)
- **Lean Anchors:** `OpenTheory.Grammar.Arch.eval_reparam`, `OpenTheory.Grammar.Arch.eval_scan`

</details>

<details><summary><strong>[architecture]</strong> Deep ReLU MLP Head (deepReluMlpHead): OpenTheory.Grammar.Properties.IsPiece… (`seq` · <code>ctx_l3_contexts</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_arch_seq_piecewise_affine` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Grammar.Atom.linear; OpenTheory.Grammar.Atom.relu
- **Composed Output:** Deep ReLU MLP Head (deepReluMlpHead): OpenTheory.Grammar.Properties.IsPiecewiseAffine
- **Preservation Steps:**
  1. `OpenTheory.Grammar.Arch.eval_seq_append` (`OpenTheory.Grammar.Arch.eval_seq_append`)
  1. `OpenTheory.Grammar.Properties.isPiecewiseAffine_comp` (`OpenTheory.Grammar.Properties.isPiecewiseAffine_comp`)
  1. `OpenTheory.Grammar.Properties.deepReluMlpHead_piecewiseAffine` (`OpenTheory.Grammar.Properties.deepReluMlpHead_piecewiseAffine`)
- **Lean Anchors:** `OpenTheory.Grammar.Arch.eval_seq_append`, `OpenTheory.Grammar.Properties.deepReluMlpHead_piecewiseAffine`, `OpenTheory.Grammar.Properties.isPiecewiseAffine_comp`

</details>

<details><summary><strong>[architecture]</strong> 2-Layer GrammarMLP / TorchMLP: IsPiecewiseAffine ∧ PositivelyHomogeneous ∧ … (`seq` · <code>ctx_l3_contexts</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_grammar_mlp_lipschitz_homogeneous` (Sequent: `—`)
- **Atomic Inputs:** TorchLean.linear; TorchLean.relu
- **Composed Output:** 2-Layer GrammarMLP / TorchMLP: IsPiecewiseAffine ∧ PositivelyHomogeneous ∧ InputLipschitz
- **Preservation Steps:**
  1. `OpenTheory.Grammar.Properties.grammarMlp_piecewiseAffine` (`OpenTheory.Grammar.Properties.grammarMlp_piecewiseAffine`)
  1. `OpenTheory.Grammar.Properties.grammarMlp_positivelyHomogeneous` (`OpenTheory.Grammar.Properties.grammarMlp_positivelyHomogeneous`)
  1. `OpenTheory.Assumptions.Architecture.TorchMLP.inputLipschitz` (`OpenTheory.Assumptions.Architecture.TorchMLP.inputLipschitz`)
  1. `OpenTheory.Assumptions.Architecture.GrammarMLP.inputLipschitz` (`OpenTheory.Assumptions.Architecture.GrammarMLP.inputLipschitz`)
- **Lean Anchors:** `OpenTheory.Assumptions.Architecture.GrammarMLP.inputLipschitz`, `OpenTheory.Assumptions.Architecture.TorchMLP.inputLipschitz`, `OpenTheory.Grammar.Properties.grammarMlp_piecewiseAffine`, `OpenTheory.Grammar.Properties.grammarMlp_positivelyHomogeneous`

</details>

<details><summary><strong>[architecture]</strong> Permutation-Symmetric Cayley Graph Neural Network (CayleyGNN): Exact (a, b)… (`par`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_cayleyGNN_msg_passing` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNAgg; OpenTheory.Generative.ModArithArchitectures.foldModMatrix
- **Composed Output:** Permutation-Symmetric Cayley Graph Neural Network (CayleyGNN): Exact (a, b) <-> (b, a) permutation symmetry ∧ internal …
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_permutation_symmetric` (`OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_permutation_symmetric`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_internal_fourier_rep` (`OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_internal_fourier_rep`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_exact_task1` (`OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_exact_task1`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_exact_task2` (`OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_exact_task2`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_exact_task1`, `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_exact_task2`, `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_internal_fourier_rep`, `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_permutation_symmetric`

</details>

<details><summary><strong>[architecture]</strong> Shift-Equivariant 1D Circular Convolution Network (CircularConvNet — Known-… (`reparam`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_circularConv_dft_comp` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithSOTAArchs.circConv; OpenTheory.Generative.ModArithSOTAArchs.dftC; OpenTheory.Generative.ModArithArchitectures.foldModMatrix
- **Composed Output:** Shift-Equivariant 1D Circular Convolution Network (CircularConvNet — Known-Group pi = 1 ONLY): Exact DFT diagonalizatio…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithSOTAArchs.circularConv_fourier_diagonalization` (`OpenTheory.Generative.ModArithSOTAArchs.circularConv_fourier_diagonalization`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_shift_equivariant` (`OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_shift_equivariant`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_param_separation_vs_dense_mlp` (`OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_param_separation_vs_dense_mlp`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_cannot_solve_arbitrary_relabel` (`OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_cannot_solve_arbitrary_relabel`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_gd_convergence_task2` (`OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_gd_convergence_task2`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_cannot_solve_arbitrary_relabel`, `OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_gd_convergence_task2`, `OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_param_separation_vs_dense_mlp`, `OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_shift_equivariant`, `OpenTheory.Generative.ModArithSOTAArchs.circularConv_fourier_diagonalization`

</details>

<details><summary><strong>[architecture]</strong> Multiplicative Gated MLP (GLUNet & Smooth SwiGLUNet): Exact half-width 2p v… (`par`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_glu_swiglu_gating` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithSOTAArchs.smoothSiLU; OpenTheory.Generative.ModArithSOTAArchs.gluNetLogits; OpenTheory.Generative.ModArithArchitectures.foldModMatrix
- **Composed Output:** Multiplicative Gated MLP (GLUNet & Smooth SwiGLUNet): Exact half-width 2p vs 4p QuadMLP advantage ∧ smooth SiLU exact a…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithSOTAArchs.gluNet_half_width_of_quadMLP` (`OpenTheory.Generative.ModArithSOTAArchs.gluNet_half_width_of_quadMLP`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.gluNet_exact_task2` (`OpenTheory.Generative.ModArithSOTAArchs.gluNet_exact_task2`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.swiGLUNet_exact_argmax_task1` (`OpenTheory.Generative.ModArithSOTAArchs.swiGLUNet_exact_argmax_task1`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.swiGLUNet_exact_argmax_task2` (`OpenTheory.Generative.ModArithSOTAArchs.swiGLUNet_exact_argmax_task2`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.gluNet_exact_task2`, `OpenTheory.Generative.ModArithSOTAArchs.gluNet_half_width_of_quadMLP`, `OpenTheory.Generative.ModArithSOTAArchs.swiGLUNet_exact_argmax_task1`, `OpenTheory.Generative.ModArithSOTAArchs.swiGLUNet_exact_argmax_task2`

</details>

<details><summary><strong>[architecture]</strong> Genuine Sequential Depth-L (1/L)-Scaled ResNet (ScaledResNet): Discrete Gro… (`par`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_scaledResNet_depth_comp` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithSOTAArchs.resBlockOut; OpenTheory.Generative.ModArithSOTAArchs.scaledResNetState
- **Composed Output:** Genuine Sequential Depth-L (1/L)-Scaled ResNet (ScaledResNet): Discrete Gronwall (1+K/L)^L <= exp(K) depth-independent …
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_active` (`OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_active`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_depth_independent_lipschitz` (`OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_depth_independent_lipschitz`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_simultaneous_gd_convergence` (`OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_simultaneous_gd_convergence`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_active`, `OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_simultaneous_gd_convergence`, `OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_depth_independent_lipschitz`

</details>

<details><summary><strong>[architecture]</strong> Finite-Temperature RoPE SoftmaxTransformer (Task 1 & Task 2): Orthogonal re… (`par`, `seq` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_softmaxTransformer_rope_ffn` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D; OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeights; OpenTheory.Generative.ModArithArchitectures.foldModMatrix
- **Composed Output:** Finite-Temperature RoPE SoftmaxTransformer (Task 1 & Task 2): Orthogonal relative-position RoPE ∧ exact probability sof…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D_orthogonal_and_relative` (`OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D_orthogonal_and_relative`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttn_weights_prob` (`OpenTheory.Generative.ModArithSOTAArchs.softmaxAttn_weights_prob`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task1` (`OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task1`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task2` (`OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task2`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_gd_convergence_task2` (`OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_gd_convergence_task2`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D_orthogonal_and_relative`, `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttn_weights_prob`, `OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task1`, `OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task2`, `OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_gd_convergence_task2`

</details>

<details><summary><strong>[architecture]</strong> Top-1 Routed Sparse Mixture-of-Experts (SparseMoE): Live routerW-driven gau… (`par`, `reparam` · <code>ctx_sota_architectures</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_sota_sparseMoE_top1_routing` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE; OpenTheory.Generative.ModArithArchitectures.foldModMatrix
- **Composed Output:** Top-1 Routed Sparse Mixture-of-Experts (SparseMoE): Live routerW-driven gauge-equivariant top-1 routing ∧ >4x dense-exp…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_valid_top1` (`OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_valid_top1`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_router_strict_max` (`OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_router_strict_max`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_router_gauge_equivariant` (`OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_router_gauge_equivariant`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_active_flops_strictly_less_than_dense` (`OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_active_flops_strictly_less_than_dense`)
  1. `OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_exact_task2` (`OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_exact_task2`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_active_flops_strictly_less_than_dense`, `OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_exact_task2`, `OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_router_gauge_equivariant`, `OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_router_strict_max`, `OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_valid_top1`

</details>

<details><summary><strong>[bridge-transfer]</strong> End-to-end localization + training + dataset-shift transfer: Coupled union/… (`bridge_coupling`, `par` · <code>ctx_setting_bridge_near</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_bridge_coupled_transfer` (Sequent: `—`)
- **Atomic Inputs:** Bridge.Holds.near; Coupled product measure; Probability.tvDist
- **Composed Output:** End-to-end localization + training + dataset-shift transfer: Coupled union/conjunction failure bound & dataset TV risk …
- **Preservation Steps:**
  1. `OpenTheory.Bridge.Generative.bridge_coupled_union_bound` (`OpenTheory.Bridge.Generative.bridge_coupled_union_bound`)
  1. `OpenTheory.Bridge.Generative.bridge_coupled_conjunction_bound` (`OpenTheory.Bridge.Generative.bridge_coupled_conjunction_bound`)
  1. `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` (`OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer`)
- **Lean Anchors:** `OpenTheory.Bridge.Generative.bridge_coupled_conjunction_bound`, `OpenTheory.Bridge.Generative.bridge_coupled_union_bound`, `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer`

</details>

<details><summary><strong>[bridge-transfer]</strong> Exact n-Independent Trained-Learner NearTransfer for Fixed-Feature Fourier … (`bridge_coupling`, `seq` · <code>ctx_setting_bridge_near</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_ridge_stability_to_n_indep_near_transfer` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithPredictiveDynamics.empRidge_unifo…; OpenTheory.Generative.CoupledStabilityAndRobustness.exists_opti…
- **Composed Output:** Exact n-Independent Trained-Learner NearTransfer for Fixed-Feature Fourier Ridge: n-independent O(p^2 / wd^2) * eps tra…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithPredictiveDynamics.empRidge_uniform_replaceOne_stability` (`OpenTheory.Generative.ModArithPredictiveDynamics.empRidge_uniform_replaceOne_stability`)
  1. `OpenTheory.Generative.CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer` (`OpenTheory.Generative.CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer`)
  1. `OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_empRidge_sqLoss_n_independent_transfer` (`OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_empRidge_sqLoss_n_independent_transfer`)
  1. `OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task1` (`OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task1`)
  1. `OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task2` (`OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task2`)
- **Lean Anchors:** `OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_empRidge_sqLoss_n_independent_transfer`, `OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task1`, `OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task2`, `OpenTheory.Generative.CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer`, `OpenTheory.Generative.ModArithPredictiveDynamics.empRidge_uniform_replaceOne_stability`

</details>

<details><summary><strong>[computational-cost]</strong> Resource-bounded composed pipeline with white-box parameter count: Subaddit… (`cost`, `seq` · <code>ctx_cost</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_subadditive_cost_whitebox` (Sequent: `—`)
- **Atomic Inputs:** SubadditiveCost(f); SubadditiveCost(g); Models.Grammar.Arch
- **Composed Output:** Resource-bounded composed pipeline with white-box parameter count: SubadditiveCost(g ∘ f) ∧ WhiteBoxCheckable(Arch.numP…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ruleCostComp_sound` (`OpenTheory.Generative.ruleCostComp_sound`)
  1. `OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable` (`OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable`)
  1. `OpenTheory.Bridge.Generative.bridge_arch_numParams_whitebox_checkable` (`OpenTheory.Bridge.Generative.bridge_arch_numParams_whitebox_checkable`)
- **Lean Anchors:** `OpenTheory.Bridge.Generative.bridge_arch_numParams_whitebox_checkable`, `OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable`, `OpenTheory.Generative.ruleCostComp_sound`

</details>

<details><summary><strong>[dynamics-composition]</strong> Decoupled 2-Stage Oracle-Supervised Representation Emergence on Task 2: Sta… (`comp`, `seq` · <code>ctx_folded_modadd</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_folded_twoStage_rep_emergence` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Generative.ModArithDynamics.balancedFourierHidden; OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory
- **Composed Output:** Decoupled 2-Stage Oracle-Supervised Representation Emergence on Task 2: Stage-1 cosSim(0) < 1 -> cosSim(T) >= 1 - eps ∧…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ModArithDynamics.nonUniform_internal_fourier_rep_emergence_task1` (`OpenTheory.Generative.ModArithDynamics.nonUniform_internal_fourier_rep_emergence_task1`)
  1. `OpenTheory.Generative.ModArithDynamics.internal_twoStage_folded_rep_emergence_task2` (`OpenTheory.Generative.ModArithDynamics.internal_twoStage_folded_rep_emergence_task2`)
  1. `OpenTheory.Specs.Generative.ModArithMaster.task2_predictive_theorem` (`OpenTheory.Specs.Generative.ModArithMaster.task2_predictive_theorem`)
- **Lean Anchors:** `OpenTheory.Generative.ModArithDynamics.internal_twoStage_folded_rep_emergence_task2`, `OpenTheory.Generative.ModArithDynamics.nonUniform_internal_fourier_rep_emergence_task1`, `OpenTheory.Specs.Generative.ModArithMaster.task2_predictive_theorem`

</details>

<details><summary><strong>[functional-analysis]</strong> Composed Lipschitz & Borel-measurable predictor pipeline: LipschitzWith (K_… (`comp`, `seq` · <code>ctx_borel_prob</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_lipschitz_comp_borel_chain` (Sequent: `—`)
- **Atomic Inputs:** LipschitzWith K_f f; LipschitzWith K_g g; BorelSpace
- **Composed Output:** Composed Lipschitz & Borel-measurable predictor pipeline: LipschitzWith (K_g * K_f) (g ∘ f) ∧ Measurable (g ∘ f)
- **Preservation Steps:**
  1. `LipschitzWith.comp` (`LipschitzWith.comp`)
  1. `OpenTheory.Generative.ruleLipComp_sound` (`OpenTheory.Generative.ruleLipComp_sound`)
  1. `OpenTheory.Generative.valid_lipToMeasGF` (`OpenTheory.Generative.valid_lipToMeasGF`)
- **Lean Anchors:** `LipschitzWith.comp`, `OpenTheory.Generative.ruleLipComp_sound`, `OpenTheory.Generative.valid_lipToMeasGF`

</details>

<details><summary><strong>[transfer-composition]</strong> Pretrained Task-1 Backbone Transfer to Task 2 (Gauge-Fixed Stage-1 pi_in Pr… (`reparam`, `seq` · <code>ctx_expanded_assumptions</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_adaptContext_task1_to_task2_transfer` (Sequent: `—`)
- **Atomic Inputs:** OpenTheory.Assumptions.AdaptContext; OpenTheory.Generative.ExpandedAssumptionsTheory.transferAdaptCo…
- **Composed Output:** Pretrained Task-1 Backbone Transfer to Task 2 (Gauge-Fixed Stage-1 pi_in Precondition): Exact zero Task-2 risk in O(q^2…
- **Preservation Steps:**
  1. `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_adaptContext_zero_risk` (`OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_adaptContext_zero_risk`)
  1. `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_sample_separation` (`OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_sample_separation`)
  1. `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_task2` (`OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_task2`)
  1. `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_unbounded_ratio` (`OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_unbounded_ratio`)
- **Lean Anchors:** `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_adaptContext_zero_risk`, `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_sample_separation`, `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_task2`, `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_unbounded_ratio`

</details>

## 3. Logical Nesting (`R₂ ⊂ R₁`, Strictly Separate from Structural Composition)

| Context | Outer Region (`R₁`, weaker) | Inner Region (`R₂`, stronger) | Added Closure Props | Tree Edge |
|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [739a5c] | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [c18796] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [15f538] | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [bf303b] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [7373bd] | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [58f330] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [7373bd] | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [739a5c] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [7373bd] | OpenTheory.Generative.CoupledStabilityAndRobus… [72037c] | +5 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [7373bd] | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [70af5c] | +5 | `yes` |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStabilityAndRobus… [72037c] | OpenTheory.Generative.CoupledStabilityAndRobus… [ccd451] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (ω : Ω), OpenTheory.Generative.CoupledStabil… [bc7d25] | ∀ (ω : Ω), OpenTheory.Generative.CoupledStabil… [25fe05] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure Q | ∀ (θ : Θ), LipschitzWith L_z (loss θ) ∧ ∀ (θ :… [99ed62] | +10 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure Q | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [7373bd] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure Q | InformationTheory.klDiv ρ ρ' ≠ ⊤ ∧ ∀ (θ : Θ) (… [b9bf41] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure Q | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [84dc5f] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure Q | OpenTheory.Generative.CoupledStabilityAndRobus… [280391] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure Q | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [05e0ab] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure Q | OpenTheory.Generative.MeasureStabilityTransfer… [3dfc83] | +8 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8e66a6] | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [302332] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8e66a6] | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [d73c5e] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8e66a6] | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [c8f7ba] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (i : Fin n), ∑ c : ZMod p, (S i).2 c ^ 2 ≤ 1… [2c9845] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (ω : Ω), OpenTheory.Generative.CoupledStabil… [bc7d25] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [6ca8e0] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure Q | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [4c41f4] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8e66a6] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure P | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (k : Fin r), 0 < st₀.a k ∧ ∀ (k : Fin r), st… [ba970a] | +11 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [db2738] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [fbb7c3] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (i : Fin n), ∑ c : ZMod p, (S i).2 c ^ 2 ≤ 1… [4bcd97] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | 2 ≤ p | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | β < 1 ∧ η * (1 + wd) < 1 ∧ 0 < ε ∧ Real.log 2… [ad2029] | +5 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [833c1b] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [b96b44] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStabilityAndRobus… [280391] | OpenTheory.Generative.CoupledStabilityAndRobus… [061c73] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [d73c5e] | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [6b205b] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [d73c5e] | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [15f538] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | 2 ≤ p | 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ q < p… [de48e7] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | 2 ≤ p | 2 ≤ p ∧ H ≤ M | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [c8f7ba] | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [3509a2] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [833c1b] | ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [c859b7] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [b96b44] | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [58f330] | +5 | `non-tree` |
| `ctx_coupled_stability_robustness` | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [b96b44] | ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [05e0ab] | +4 | `non-tree` |
| `ctx_depth_hierarchy` | spec.IsSignTree ∧ 1 ≤ n | spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | +4 | `yes` |
| `ctx_depth_hierarchy` | 1 ≤ n | spec.IsSignTree ∧ 1 ≤ n | +4 | `yes` |
| `ctx_depth_hierarchy` | 1 ≤ n | Continuous g ∧ OpenTheory.Generative.DepthSepa… [5ea1ea] | +3 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | 1 ≤ n | +2 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | 2 ≤ p ∧ (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2) | +3 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | 2 ≤ p ∧ m + 1 ≤ 2 ^ (D - 2) | +4 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | OpenTheory.Generative.DepthSeparationAndHierar… [d94f71] | +4 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | spec.IsSignTree | +2 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ j < D, 0 ≤ L j ∧ ∀ ℓ < D, (OpenTheory.l2Norm… [1a5114] | +8 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ j < D, 0 ≤ L j ∧ ∀ j < D, ∀ (u v : H j), dis… [b7308d] | +6 | `yes` |
| `ctx_depth_hierarchy` | spec.IsSignTree | spec.IsSignTree ∧ 1 ≤ n | +4 | `non-tree` |
| `ctx_depth_hierarchy` | spec.IsSignTree | spec.IsSignTree ∧ 8 * (2 ^ D) ^ 2 * Real.log (… [7d94f5] | +3 | `yes` |
| `ctx_depth_hierarchy` | spec.IsSignTree | spec.IsSignTree ∧ OpenTheory.Generative.DepthS… [261f90] | +2 | `yes` |
| `ctx_depth_hierarchy` | spec.IsSignTree | spec.IsSignTree ∧ ∀ (h : ℕ) (hh : h < D) (j :… [447552] | +5 | `yes` |
| `ctx_expanded_assumptions` | 2 ≤ p ∧ 0 < ε ∧ δ ≤ 1 | OpenTheory.Generative.ExpandedAssumptionsTheor… [b41845] | +5 | `yes` |
| `ctx_expanded_assumptions` | h ≠ OpenTheory.Assumptions.Instances.Relabelle… [14c7a6] | h ≠ OpenTheory.Assumptions.Instances.Relabelle… [123082] | +2 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.ExpandedAssumptionsTheor… [c6e1ed] | OpenTheory.Generative.ExpandedAssumptionsTheor… [b41845] | +7 | `non-tree` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [67f7c1] | h ≠ OpenTheory.Assumptions.Instances.Relabelle… [14c7a6] | +1 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [67f7c1] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod p), er… [107282] | +6 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [67f7c1] | OpenTheory.Generative.GuardedSymmetricLabelNoi… [81e3ed] | +6 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [5fe40a] | OpenTheory.Generative.GuardedSymmetricLabelNoi… [818ecb] | +8 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [5fe40a] | OpenTheory.Generative.GuardedSymmetricLabelNoi… [3986c4] | +7 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | 4 ≤ p | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.ExpandedAssumptionsTheor… [083513] | +5 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.ExpandedAssumptionsTheor… [c6e1ed] | +3 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∃ f ∈ OpenTheory.Assumptions.Instances.FoldedM… [474971] | +4 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSymmetricLabelNoi… [67f7c1] | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSymmetricLabelNoi… [5fe40a] | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | 2 ≤ p | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.WithoutReplace… [9c714e] | +5 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [85ff1b] | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | 17 ≤ p ∧ Nat.Prime p ∧ 0 < ε ∧ q < p ∧ ↑n ≤ ↑p… [36b48c] | +8 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∃ f ∈ OpenTheory.Assumptions.Instances.Relabel… [06fc74] | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [d9e602] | +2 | `yes` |
| `ctx_expanded_assumptions` | 2 ≤ p | 2 ≤ p ∧ 0 < ε ∧ δ ≤ 1 | +3 | `yes` |
| `ctx_expanded_assumptions` | ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [85ff1b] | ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [cd06fd] | +3 | `yes` |
| `ctx_expanded_assumptions` | 17 ≤ p ∧ Nat.Prime p ∧ 0 < ε ∧ q < p ∧ ↑n ≤ ↑p… [36b48c] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [99c096] | +4 | `yes` |
| `ctx_expanded_assumptions` | ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [d9e602] | ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [cd06fd] | +3 | `non-tree` |
| `ctx_feature_learning` | ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | +3 | `yes` |
| `ctx_feature_learning` | H ≤ M | H ≤ M ∧ 1 ≤ n | +2 | `yes` |
| `ctx_feature_learning` | deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | +15 | `yes` |
| `ctx_feature_learning` | deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | +2 | `yes` |
| `ctx_feature_learning` | ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | +9 | `non-tree` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | +7 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | +8 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | H ≤ M | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | +4 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | +6 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | +10 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | +10 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | +4 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | +6 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | p.totalDegree < S.card | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | +7 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | +13 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ u ∈ U, (K u).totalDegree < S.card | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | +7 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | +5 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | +4 | `yes` |
| `ctx_folded_modadd` | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | +2 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ q < p | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | +4 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ q < p | s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | +4 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ q < p | OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | +6 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ q < p | 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | +4 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ q < p | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | +4 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ q < p | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | +7 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ q < p | OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | +4 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ q < p | 5 ≤ p ∧ Nat.Prime p ∧ q < p | +6 | `yes` |
| `ctx_folded_modadd` | 17 ≤ p | ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | +15 | `yes` |
| `ctx_folded_modadd` | 17 ≤ p | OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | +15 | `yes` |
| `ctx_folded_modadd` | 17 ≤ p | 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | +21 | `yes` |
| `ctx_folded_modadd` | 17 ≤ p | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | +16 | `yes` |
| `ctx_folded_modadd` | 17 ≤ p | 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | +15 | `yes` |
| `ctx_folded_modadd` | 2 ≤ p ∧ ¬q ∣ p ∧ q < p | 5 ≤ p ∧ Nat.Prime p ∧ q < p | +8 | `non-tree` |
| `ctx_folded_modadd` | q < p | Nat.Prime p ∧ q < p | +7 | `yes` |
| `ctx_folded_modadd` | q < p | 2 ≤ p ∧ ¬q ∣ p ∧ q < p | +5 | `yes` |
| `ctx_folded_modadd` | 5 ≤ p | 17 ≤ p | +1 | `yes` |
| `ctx_folded_modadd` | 5 ≤ p | 5 ≤ p ∧ Nat.Prime p ∧ q < p | +12 | `non-tree` |
| `ctx_folded_modadd` | ¬q ∣ p | Nat.Prime p ∧ q < p | +7 | `non-tree` |
| `ctx_folded_modadd` | ¬q ∣ p | 2 ≤ p ∧ ¬q ∣ p ∧ q < p | +5 | `non-tree` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | 2 * p ≤ m ∧ 1 ≤ n | +3 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | +6 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | +4 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | q < p | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | +7 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | ¬q ∣ p | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | n ≤ p * p ∧ 1 ≤ n | +3 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | 2 ≤ p | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | +14 | `yes` |
| `ctx_folded_modadd` | 2 ≤ p | 2 ≤ p ∧ 1 ≤ n | +2 | `yes` |
| `ctx_folded_modadd` | 2 ≤ p | 2 ≤ p ∧ 2 * p ≤ m | +2 | `yes` |
| `ctx_folded_modadd` | 2 ≤ p | 2 ≤ p ∧ ¬q ∣ p ∧ q < p | +5 | `non-tree` |
| `ctx_folded_modadd` | 2 ≤ p | 5 ≤ p | +1 | `yes` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p | ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | +5 | `yes` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p | ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | +4 | `non-tree` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p | OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | +4 | `non-tree` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p | 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | +10 | `non-tree` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | +5 | `non-tree` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p | 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | +4 | `non-tree` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p | ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | +3 | `yes` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p | ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | +3 | `yes` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p | 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | +2 | `yes` |
| `ctx_folded_modadd` | 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | +3 | `yes` |
| `ctx_full` | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | +4 | `yes` |
| `ctx_full` | CostLeYZ(g, B₂) | CostLeYZ(g, B₂) ∧ CostLeXY(f, B₁) | +2 | `yes` |
| `ctx_full` | ProbLeX(E₂, δ₂) | ProbLeX(E₁, δ₁) ∧ ProbLeX(E₂, δ₂) | +2 | `yes` |
| `ctx_full` | ContinuousXZ(compXYZ(g, f)) | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | +1 | `yes` |
| `ctx_full` | ContinuousXZ(compXYZ(g, f)) | ContinuousYZ(g) ∧ ContinuousXY(f) | +3 | `yes` |
| `ctx_full` | LipschitzXY(L₁, f) | LipschitzXY(L₁, f) ∧ ¬(LipschitzXY(L₁, f)) | +1 | `yes` |
| `ctx_full` | LipschitzXY(L₁, f) | LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | +4 | `non-tree` |
| `ctx_full` | MeasurableXY(f) | ContinuousXY(f) | +1 | `yes` |
| `ctx_full` | CostLeXY(f, B₁) | CostLeYZ(g, B₂) ∧ CostLeXY(f, B₁) | +2 | `non-tree` |
| `ctx_full` | ContinuousXY(f) | ContinuousYZ(g) ∧ ContinuousXY(f) | +3 | `non-tree` |
| `ctx_full` | ContinuousXY(f) | LipschitzXY(L₁, f) | +1 | `yes` |
| `ctx_full` | LipschitzYZ(L₂, g) | LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | +6 | `non-tree` |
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
| `ctx_generative_dro` | MeasureTheory.IsProbabilityMeasure Q | ∀ t < T, 0 ≤ ε_step t ∧ InformationTheory.klDi… [fe76ee] | +5 | `yes` |
| `ctx_generative_dro` | MeasureTheory.IsProbabilityMeasure Q | ∀ t < T, 0 ≤ ε_step t ∧ ctx.toMetric.toMeas.ge… [3b453a] | +8 | `yes` |
| `ctx_generative_dro` | MeasureTheory.IsProbabilityMeasure Q | LipschitzWith L g ∧ Measurable f ∧ MeasureTheo… [1e4c95] | +3 | `yes` |
| `ctx_generative_dro` | MeasureTheory.IsFiniteMeasure ctx.latentPrior… [9fe39d] | (ctx.marginalGen θ).compProd posterior = OpenT… [fd9581] | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [393f5a] | +8 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure Q | +2 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [7144bd] | +6 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ (x : X) (z : Z), 0 < OpenTheory.Generative.G… [ff8435] | +6 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | 2 ≤ p | +2 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure ctx.latentPrior… [9fe39d] | +5 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ (x y : X), edist x y ≤ D ∧ InformationTheory… [5ff90a] | +6 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [19dda6] | +5 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e7e4df] | +11 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | InformationTheory.klDiv (OpenTheory.Generative… [a83611] | +7 | `yes` |
| `ctx_generative_dro` | LipschitzWith L g ∧ ∀ (z : Z), edist (g₁ z) (g… [da3317] | ctx.toMeas.dataLaw = MeasureTheory.Measure.map… [3c9450] | +3 | `yes` |
| `ctx_generative_dro` | LipschitzWith L g ∧ Measurable f ∧ MeasureTheo… [1e4c95] | LipschitzWith L g ∧ ∀ (z : Z), edist (g₁ z) (g… [da3317] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s.population | MeasureTheory.IsFiniteMeasure s.population ∧ M… [f97f68] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s.population | MeasureTheory.IsFiniteMeasure s.population ∧ P… [4956dc] | +2 | `yes` |
| `ctx_info_theory` | ∀ (θ : Θ), Δ ≤ L₁ θ + L₂ θ ∧ Measurable fun (ω… [8b04c1] | InformationTheory.klDiv μ ν ≠ ⊤ ∧ ∀ (θ : Θ), Δ… [a41e62] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure Q | LipschitzWith L f ∧ OpenTheory.Probability.was… [da9d1a] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure Q | ∀ (θ : Θ), Δ ≤ L₁ θ + L₂ θ ∧ Measurable fun (ω… [8b04c1] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Grammar.Properties.IsPiecewiseAffine g | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.OnRegion.certify g r θ b c = true | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.dataLaw | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.initMem | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.latentPrior | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ρ | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure S | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel κ | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure Q | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | u.optimizerState.weightDecay = 0 | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | b₁ = 0 | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | +2 | `yes` |
| `ctx_l3_contexts` | MeasureTheory.IsProbabilityMeasure S | OpenTheory.Generative.GuardedContaminated ρ Q ε S | +1 | `yes` |
| `ctx_l3_contexts` | MeasureTheory.IsProbabilityMeasure S | OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | +3 | `yes` |
| `ctx_l3_contexts` | ProbabilityTheory.IsMarkovKernel κ | OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | +4 | `non-tree` |
| `ctx_relabelled_modadd` | 5 ≤ p | 17 ≤ p | +1 | `yes` |
| `ctx_relabelled_modadd` | 5 ≤ p | OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | +5 | `yes` |
| `ctx_relabelled_modadd` | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | +4 | `yes` |
| `ctx_relabelled_modadd` | 2 * p ≤ m ∧ 1 ≤ n | 2 ≤ p ∧ 2 * p ≤ m | +3 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | +6 | `yes` |
| `ctx_relabelled_modadd` | Nat.Prime p | 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | +11 | `non-tree` |
| `ctx_relabelled_modadd` | 17 ≤ p | 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | +10 | `non-tree` |
| `ctx_relabelled_modadd` | 17 ≤ p | OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | +3 | `yes` |
| `ctx_relabelled_modadd` | 17 ≤ p | 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | +3 | `yes` |
| `ctx_relabelled_modadd` | 17 ≤ p | ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | +3 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | 2 ≤ p ∧ α ≠ 0 | +2 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | 5 ≤ p | +1 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | +6 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | +6 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | Nat.Prime p | +1 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | +4 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | +5 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | +4 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | 2 ≤ p ∧ 2 * p ≤ m | +3 | `non-tree` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | +8 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 3 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | +9 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 1 ≤ n | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 2 * 3 ^ 14 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | +7 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | +8 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | +4 | `yes` |
| `ctx_relabelled_modadd` | 1 ≤ n | 2 * p ≤ m ∧ 1 ≤ n | +2 | `yes` |
| `ctx_relabelled_modadd` | 1 ≤ n | 2 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | 1 ≤ n | OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | +5 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | +3 | `yes` |
| `ctx_relabelled_modadd` | st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | +3 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | +2 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | +3 | `yes` |
| `ctx_sequence_icl` | 0 < ε ∧ 1 ≤ n | η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | +3 | `yes` |
| `ctx_sequence_icl` | 2 ≤ p | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | +2 | `yes` |
| `ctx_sequence_icl` | 2 ≤ p | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | +4 | `yes` |
| `ctx_sequence_icl` | 0 ≤ δ | 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | +4 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | +2 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | +4 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | 0 < ε ∧ 1 ≤ n | +3 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | 2 ≤ p | +2 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | 0 ≤ δ | +2 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | +3 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | R.κ₄ = 3 | +2 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | 2 * η * R.cEff ≤ 1 ∧ 0 < ε | +3 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [313345] | +5 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | +3 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ↑t < ↑s | +2 | `yes` |
| `ctx_setting_bridge_near` | 0 < n | ∀ t ∈ tests, Measurable t ∧ ∀ t ∈ tests, ∀ (z… [688e1e] | +9 | `yes` |
| `ctx_setting_bridge_near` | 0 < n | cert.loss θ₀ ∈ cert.tests ∧ ∀ (z : Z), cert.lo… [3fbc51] | +9 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ ∧ Measurable f ∧ MeasureTheory.IsProbabi… [4a86de] | OpenTheory.Generative.CoupledStabilityAndRobus… [ce87d1] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | OpenTheory.Generative.CoupledStabilityAndRobus… [cfc5a9] | +4 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | OpenTheory.Generative.CoupledStabilityAndRobus… [8d524e] | +12 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [c88ffc] | +8 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [0f8fc3] | +9 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | OpenTheory.Generative.CoupledStabilityAndRobus… [532058] | +4 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | s ∈ OpenTheory.Assumptions.Near (ENNReal.ofRea… [b002dd] | +10 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | ∀ (S : StatLean.StatisticalLearning.Sample ((Z… [5af80e] | +13 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | ∀ (S : StatLean.StatisticalLearning.Sample (X… [c0b892] | +18 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), \|f S… [9a9fee] | +4 | `yes` |
| `ctx_setting_bridge_near` | 0 < ε ∧ 0 ≤ δ | ε < (τ_base - b) / (B + C / wd) ∧ 0 < ε ∧ 0 ≤ δ | +2 | `yes` |
| `ctx_setting_bridge_near` | q < p | Nat.Prime p ∧ q < p | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 0 < n | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∃ (f : X → Y) (g : X → Y), Measurable f ∧ Meas… [8d917d] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [a6a6b5] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (i : Fin m), net.W₂ 0 i = ↑(w2 i) ∧ OpenTheo… [52bd49] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [6b3d33] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure P | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | μ_loc Bad_loc ≤ δ_loc ∧ MeasureTheory.IsFinite… [9835aa] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | decide (Fintype.card Θ ≤ K) = true | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | q < p | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | loss θ₀ ∈ tests ∧ ∀ t ∈ tests, Measurable t ∧… [05a0bf] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | μ₁ {ω₁ : Ω₁ \| Acc₁ ω₁ ∧ s ∉ OpenTheory.Assump… [b170f9] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | decide (∀ (p : O × Y), 0 ≤ loss p.1 p.2 ∧ loss… [0476cb] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (x : V), x + x = 0 | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | f =ᵐ[P] g ∧ Measurable f | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.LocalToGlobal P Q check R c ∧ ε₁ ≤ ε₂ | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.LocalToGlobal P Q check R c ∧ T₁ ⊆ T₂ | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ε₁ ≤ ε₂ ∧ T₁ ⊆ T₂ ∧ OpenTheory.Assumptions.Hol… [2c758d] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∃ (f : X → Y) (g : X → Y), Measurable f ∧ Meas… [2d7d38] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.… [b56e72] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Bad_e2e ⊆ Bad_loc ×ˢ Set.univ ∪ Set.univ ×ˢ Ba… [9ab69d] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | b₁ = true → P₁ ∧ (b₁ && b₂) = true | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 0 ≤ δ | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [b85f2e] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | WB → Bad_e2e ⊆ Bad_loc ×ˢ Set.univ ∪ Set.univ… [47807d] | +6 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [81f2bf] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Real.log (1 / δ) / (8 * ε ^ 2) ≤ ↑m ∧ 0 < ε | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [ed7bea] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Junta S f ∧ S ⊆ T | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [c39696] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [da162d] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 2 ≤ p | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ ρ ∈ laws, MeasureTheory.IsProbabilityMeasure… [a39fcf] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [88de84] | +6 | `yes` |
| `ctx_setting_bridge_near` | ∀ (x : V), x + x = 0 | ∀ (x : V), x + x = 0 ∧ 0 ≤ δ | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ ∧ τ + t ≤ 1 / 6 | ∀ (S : StatLean.StatisticalLearning.Sample ((Z… [5af80e] | +12 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Generative.CoupledStabilityAndRobus… [8d524e] | OpenTheory.Generative.CoupledStabilityAndRobus… [2ca110] | +2 | `yes` |
| `ctx_setting_bridge_near` | (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [c88ffc] | (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [895ae8] | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | ∀ (x : V), x + x = 0 ∧ 0 ≤ δ | +3 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ δ | 0 ≤ δ ∧ Measurable f ∧ MeasureTheory.IsProbabi… [4a86de] | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | OpenTheory.Generative.CoupledStabilityAndRobus… [f446b9] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | 0 < ε ∧ 0 ≤ δ | +2 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | Nat.Prime p ∧ q < p ∧ 0 ≤ δ | +6 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | OpenTheory.Bridge.LocalToGlobal P Q check R c… [15e884] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | ∀ t ∈ tests, Measurable t ∧ ∀ t ∈ tests, ∀ (z… [688e1e] | +7 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ δ | 0 ≤ δ ∧ τ + t ≤ 1 / 6 | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | cert.loss θ₀ ∈ cert.tests ∧ ∀ (z : Z), cert.lo… [3fbc51] | +7 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ δ | OpenTheory.Generative.CoupledStabilityAndRobus… [76cd1a] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | Jᶜ.Nonempty ∧ 0 ≤ δ | +2 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | ∀ (k : Fin K), ENNReal.ofReal (τ k + t) ≤ ρ ∧… [ce9558] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | OpenTheory.Generative.CoupledStabilityAndRobus… [2e204e] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | 0 ≤ δ ∧ MeasureTheory.IsProbabilityMeasure S ∧… [9c55a4] | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ | 0 ≤ δ ∧ ε ≠ ⊤ | +3 | `yes` |
| `ctx_setting_bridge_near` | Nat.Prime p ∧ q < p | Nat.Prime p ∧ q < p ∧ 0 ≤ δ | +5 | `non-tree` |
| `ctx_setting_bridge_near` | 2 ≤ p | 2 ≤ p ∧ H ≤ M | +2 | `yes` |
| `ctx_setting_bridge_near` | ∀ ρ ∈ laws, MeasureTheory.IsProbabilityMeasure… [a39fcf] | ∀ ρ ∈ laws, MeasureTheory.IsProbabilityMeasure… [bd7258] | +1 | `yes` |
| `ctx_setting_bridge_near` | (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [88de84] | (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [c88ffc] | +8 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ δ ∧ ε ≠ ⊤ | OpenTheory.Generative.CoupledStabilityAndRobus… [984edf] | +7 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ ∧ ε ≠ ⊤ | OpenTheory.Generative.CoupledStabilityAndRobus… [8d524e] | +11 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ δ ∧ ε ≠ ⊤ | ∀ g ∈ T, Measurable g ∧ 0 ≤ δ ∧ ε ≠ ⊤ | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ δ ∧ ε ≠ ⊤ | ∀ (S : StatLean.StatisticalLearning.Sample (X… [c0b892] | +17 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ δ ∧ ε ≠ ⊤ | s ∈ OpenTheory.Bridge.RetaskBound (OpenTheory.… [fc8506] | +4 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2a0d1c] | +9 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | +12 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.los… [bbc315] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f6efe8] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1da0f6] | +5 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f6efe8] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [39aaff] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f6efe8] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b18ab4] | +9 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f6efe8] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | +12 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.loss | +1 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | ∀ (θ : Θ), Measurable (s.pointLoss θ) ∧ OpenTh… [ff96fb] | +6 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b18ab4] | +10 | `non-tree` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f6efe8] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (θ : Θ), 0 ≤ π θ ∧ ∑ θ : Θ, π θ = 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Bounded01 s.loss | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (z : X × Y), 0 ≤ s.pointLoss θ z | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.PACBayes.IsDist Q ∧ ∀ (θ : Θ), 0 < π θ | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (h… [829ed2] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [43bcf4] | +7 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Bounded01 loss | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.FiniteClass s.model | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.FiniteClass model | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 0 ≤ δ | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : H), \|D.empiricalRisk (F h) loss - P.ri… [5d37ca] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | \|OpenTheory.rademacherAvg X' (fun (i : Fin n)… [37994a] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : OpenTheory.QuantizedMLP.Code 118 4), Me… [f2ac03] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 0 < n | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ h ∈ 𝓗, Measurable (supervisedLossClass F los… [04577e] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | T.Nonempty ∧ 2 ≤ p ∧ 0 < ε | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin p) (v : Fin q), 0 < π i v ∧ ∀ (i :… [df155f] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (z : Z), ℓ h z = 0 ∨ ℓ h z = 1 ∧ Measurable… [6d8ae1] | +4 | `yes` |
| `ctx_setting_iid` | ∀ (z : X × Y), 0 ≤ s.pointLoss θ z | ∀ (z : X × Y), 0 ≤ s.pointLoss θ z ∧ MeasureTh… [5fa44e] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1da0f6] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [51e3cb] | +3 | `yes` |
| `ctx_setting_iid` | ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (h… [829ed2] | ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (θ… [0ef6d9] | +5 | `yes` |
| `ctx_setting_iid` | ∀ (θ : Θ), Measurable (s.pointLoss θ) ∧ OpenTh… [ff96fb] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [51e3cb] | +3 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 loss | OpenTheory.Assumptions.Objective.ZeroOne loss | +1 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1da0f6] | +6 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | ∀ (θ : Θ), Measurable (s.pointLoss θ) ∧ OpenTh… [ff96fb] | +6 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b18ab4] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | +14 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [51e3cb] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2a0d1c] | +1 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ δ | ∀ (k : Fin m), \|net.W₂ 0 k\| ≤ A ∧ 0 ≤ δ | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ δ | H ≤ M ∧ 0 ≤ δ | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ δ | ∀ (h : H), Measurable (ℓ h) ∧ ∀ (h : H) (z : Z… [bd30d3] | +5 | `yes` |
| `ctx_setting_iid` | 0 ≤ δ | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | +10 | `non-tree` |
| `ctx_setting_iid` | 0 < n | s ∈ {s : OpenTheory.Assumptions.Setting X Y O… [95c70b] | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | +1 | `non-tree` |
| `ctx_setting_wellposed` | Measurable f | Continuous f | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [07b971] | OpenTheory.Generative.WellPosedSetting s | +3 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [07b971] | OpenTheory.Assumptions.Population.Uniform s.po… [df968e] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Objective.ZeroOne s.los… [892745] | OpenTheory.Assumptions.Objective.ZeroOne s.los… [9ab8a1] | +11 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Objective.ZeroOne s.los… [892745] | OpenTheory.Assumptions.Objective.ZeroOne s.los… [24a1ef] | +3 | `yes` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure s.sampling | OpenTheory.Generative.WellPosedSetting s | +5 | `non-tree` |
| `ctx_setting_wellposed` | Continuous f | LipschitzWith K f | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Objective.ZeroOne s.los… [892745] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Population.Uniform s.po… [df968e] | +4 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Uniform s.population | OpenTheory.Assumptions.Population.Uniform s.po… [df968e] | +3 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds R G | OpenTheory.Assumptions.Holds R G ∧ ∀ (s : Open… [172ed1] | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [5c7aae] | OpenTheory.Assumptions.Population.Probability… [07b971] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [5c7aae] | OpenTheory.Assumptions.Population.Uniform s.population | +1 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 0 < ε | +2 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | tsupport φ ⊆ ↑U ∧ ∀ x ∈ U, ∃ᶠ (y : EuclideanSp… [c41d74] | +9 | `yes` |
| `ctx_singular_slt` | 0 < ε | H ≤ M ∧ 0 < ε ∧ ∀ (i : Fin M), ⋯.eigenvalues ⋯… [cbe985] | +5 | `yes` |
| `ctx_singular_slt` | 0 < ε | H ≤ M ∧ 0 < ε ∧ ρ ≤ s2 / 4 ∧ OpenTheory.Trunca… [0312b7] | +5 | `yes` |
| `ctx_singular_slt` | 0 < ε | H ≤ M ∧ 1 < M ∧ 0 < ε ∧ OpenTheory.Generative.… [23bd6c] | +4 | `yes` |
| `ctx_sota_architectures` | 1 ≤ n | 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | +5 | `yes` |
| `ctx_sota_architectures` | 0 < ε | 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | +10 | `yes` |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | 1 ≤ n | +3 | `yes` |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | 0 < ε | +2 | `yes` |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | 4 ≤ p | +2 | `yes` |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | 2 ≤ p | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [44aea1] | +3 | `yes` |
| `ctx_training_dynamics` | \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | +10 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | +3 | `yes` |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | +2 | `yes` |
| `ctx_training_dynamics` | \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | L (OpenTheory.PreconditionedDescent.preconditi… [294afa] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5f3e0a] | +6 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2… [5bcce1] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ B_V h₀ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖O… [40ea43] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | L (OpenTheory.PreconditionedDescent.preconditi… [1e65f8] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | α ≠ 0 ∧ L (u - OpenTheory.LocalSharpnessDescen… [85ab98] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ δ ∧ ∀ t < T, \|OpenTheory.MLPComparison.cr… [b623c6] | +6 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | H ≤ M ∧ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ… [c263c8] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ δ ∧ OpenTheory.frobeniusSq H ≠ 0 ∧ OpenThe… [7198ff] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [5a1667] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin L), 0 ≤ c t ∧ MeasureTheory.AEStron… [8431a8] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | MeasureTheory.Integrable bound P.law ∧ Measure… [ff03bb] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < n ∧ 1 < C_axis | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < n ∧ 0 ≤ δ ∧ 1 / ↑m ≤ \|net.W₂ 0 i\| ∧ c ≤… [2c51c7] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | MeasureTheory.AEStronglyMeasurable (fun (z : Z… [2d6963] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L, ∀ (a b :… [7ee0f7] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < n ∧ 0 ≤ δ ∧ ∀ (a b : ℝ), \|branch.act.σ a… [0ffbb9] | +6 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin L), 0 ≤ c t ∧ L (OpenTheory.Precond… [2399ce] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < n ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory.… [2dce07] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ε | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ δ ∧ β₁ ≤ β₂ | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5c41e8] | +6 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Att… [d16792] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < n ∧ 0 ≤ δ ∧ σ₁ * ‖OpenTheory.MLPBatchTraje… [6fa0bf] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | OpenTheory.alignment H₀ P < OpenTheory.alignme… [16ecad] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [a193a4] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | +16 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | +13 | `non-tree` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | +12 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | +16 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | +13 | `non-tree` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | +13 | `non-tree` |
| `ctx_training_dynamics` | ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | +3 | `yes` |
| `ctx_training_dynamics` | \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | +8 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 1 < C_axis | 0 < n ∧ q < p ∧ 1 < C_axis | +2 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | +8 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L, ∀ (a b :… [7ee0f7] | 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [7cb75e] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ K₀ < K₁ | 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ K₀ < K₁ | 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [7cb75e] | 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [8760e6] | +2 | `yes` |
| `ctx_training_dynamics` | \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | +10 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | +14 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε | 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < ε ∧ K₀ < K₁ | +2 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < n ∧ 0 < ε ∧ q < p | +3 | `yes` |
| `ctx_training_dynamics` | 0 < ε | α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < ε ∧ 0 ≤ δ | +2 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < ε | 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | +17 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | +8 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | +9 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | +17 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 < ε ∧ 0 ≤ δ | 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | 0 < n ∧ deriv net.act.σ (OpenTheory.FeatureSte… [cef81a] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | +2 | `yes` |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | +11 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | +11 | `non-tree` |
