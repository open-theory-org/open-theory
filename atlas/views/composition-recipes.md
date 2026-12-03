# OpenTheory Structural Composition Recipes vs. Logical Nesting (`R₂ ⊂ R₁`)

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

> **Separation Principle:** **Structural composition** builds new composed architectures and tasks from atomic primitives using closed combinators (`seq`, `par`, `scan`, `reparam`, `comp`) plus Lean-proved preservation rules. **Logical nesting** (`R₂ ⊂ R₁`) adds assumptions to restrict an assumption region so ceilings inherit downward without constructing a new object.

- **Recipes Source:** `lean-graph` · **Structural Recipes:** 20 (architecture=14, bridge-transfer=2, computational-cost=1, dynamics-composition=1, functional-analysis=1, transfer-composition=1)
- **Logical Nesting Edges (`R₂ ⊂ R₁`):** 596 Hasse cover inclusions across 17 contexts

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
| `ctx_coupled_stability_robustness` | ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [4ae63c] | ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [cdd0a2] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [4ae63c] | +5 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [37967b] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | q ≤ p ∧ 2 ≤ q | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | r * (1 + r_1) < 1 ∧ Real.log 2 / (r * (1 + r_1… [83d342] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [fecba1] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (ω : α_5), Measurable fun (p : (Fin n → α ×… [56657f] | +8 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | 2 ≤ p | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (ω : α_5), OpenTheory.Generative.CoupledStab… [eb6910] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (c : β) (j : γ), OpenTheory.Generative.ModAr… [864886] | +8 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [aaf7a6] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [4d6a8a] | +13 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure P | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (i : Fin k), ∑ c : ZMod p, (f i).2 c ^ 2 ≤ 1… [83819c] | +10 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [345434] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (y : ZMod q) (j : Fin (2 * p)), OpenTheory.G… [de147d] | +10 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [727ee7] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ ∀ (… [b9d6bf] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [3f8388] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | ∀ (i : Fin k), ∑ c : β, (f i).2 c ^ 2 ≤ r_2 ^… [5f6fe0] | +13 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [3976b2] | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [291ce4] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStabilityAndRobus… [f24ffb] | OpenTheory.Generative.CoupledStabilityAndRobus… [228846] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | 2 ≤ p | r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [c66601] | +10 | `yes` |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStabilityAndRobus… [8ef807] | OpenTheory.Generative.CoupledStabilityAndRobus… [0c3706] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [345434] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [85cbbc] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [345434] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [572212] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [345434] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [af6902] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b0c962] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [51bdf7] | +5 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [3976b2] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Generative.CoupledStabilityAndRobus… [f24ffb] | +8 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [bfc1ce] | +9 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Assumptions.Task.Deterministic κ f… [caa007] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b3520c] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [b84be4] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Generative.CoupledStabilityAndRobus… [8ef807] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [810a98] | +11 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [e739e2] | +7 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [a2d9bc] | +8 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (x : α), 0 ≤ f x ∧ f x ≤ r ∧ MeasureTheory.I… [f15f6c] | +4 | `yes` |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ | ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [ce6586] | +6 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [97c31f] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [090737] | +2 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [572212] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [cc72a1] | +3 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [572212] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [97c31f] | +1 | `yes` |
| `ctx_coupled_stability_robustness` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [af6902] | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [7d8b45] | +2 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | +5 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | +4 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [94334a] | +2 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | 1 ≤ k | +2 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [1ff70d] | +9 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [d3f2dd] | +6 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | +3 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | OpenTheory.Generative.DepthSeparationAndHierar… [b719fc] | +4 | `yes` |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | v_HierTreeSpec.IsSignTree | +2 | `yes` |
| `ctx_depth_hierarchy` | 1 ≤ k | OpenTheory.Generative.DepthSeparationAndHierar… [2b1d19] | +3 | `yes` |
| `ctx_depth_hierarchy` | 1 ≤ k | v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | +4 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [c2e721] | +2 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | +4 | `non-tree` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f95225] | +4 | `yes` |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree | v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8cbb4f] | +8 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.ExpandedAssumptionsTheor… [65d88c] | +6 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.ExpandedAssumptionsTheor… [6286a6] | +3 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | Nat.Prime p ∧ 17 ≤ p ∧ ↑q * ↑q * Real.log (↑q… [b6c86e] | +9 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSymmetricLabelNoi… [e9dade] | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [42782d] | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | 4 ≤ p | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | 2 ≤ q | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∃ f_1 ∈ OpenTheory.Assumptions.Instances.Folde… [ee158a] | +5 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∃ f_1 ∈ OpenTheory.Assumptions.Instances.Relab… [6532ac] | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.WithoutReplace… [e2902e] | +5 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | MeasurableSingletonClass α ∧ OpenTheory.Genera… [f76d1f] | +7 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∀ᶠ (p : ℕ) in Filter.atTop, ↑(f p) ≤ ↑p / 24 *… [1a6fa1] | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSymmetricLabelNoi… [f5ee1b] | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | 2 ≤ k ∧ 0 < r ∧ r ≤ 1 | +4 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.ExpandedAssumptionsTheor… [6286a6] | OpenTheory.Generative.ExpandedAssumptionsTheor… [081609] | +5 | `yes` |
| `ctx_expanded_assumptions` | Nat.Prime p ∧ 17 ≤ p ∧ ↑q * ↑q * Real.log (↑q… [b6c86e] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [283e2b] | +4 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [e9dade] | OpenTheory.Generative.GuardedSymmetricLabelNoi… [7ab95c] | +8 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [e9dade] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [fa886d] | +9 | `yes` |
| `ctx_expanded_assumptions` | ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [42782d] | ∀ᶠ (p : ℕ) in Filter.atTop, ↑(g p) ≤ ↑p / 24 *… [476493] | +2 | `yes` |
| `ctx_expanded_assumptions` | f ≠ OpenTheory.Assumptions.Instances.Relabelle… [f472fd] | f ≠ OpenTheory.Assumptions.Instances.Relabelle… [834c3e] | +2 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [f5ee1b] | ∀ (d : StatLean.StatisticalLearning.Sample ((Z… [db8e27] | +6 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [f5ee1b] | OpenTheory.Generative.GuardedSymmetricLabelNoi… [18da5f] | +6 | `yes` |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetricLabelNoi… [f5ee1b] | f ≠ OpenTheory.Assumptions.Instances.Relabelle… [f472fd] | +1 | `yes` |
| `ctx_feature_learning` | ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | +3 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | +7 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | +7 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | +4 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | v_MvPolynomial.totalDegree < v_Finset.card | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | +4 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | +4 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | +12 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | +11 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | +9 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | +11 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | +13 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | +10 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | +6 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | k_2 ≤ k | +2 | `yes` |
| `ctx_feature_learning` | ⊤ (empty assumptions) | OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | +9 | `yes` |
| `ctx_feature_learning` | deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | +16 | `yes` |
| `ctx_feature_learning` | deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | +2 | `yes` |
| `ctx_feature_learning` | k_2 ≤ k | k_2 ≤ k ∧ 1 ≤ k_2 | +2 | `yes` |
| `ctx_folded_modadd` | ¬q ∣ p | ¬q ∣ p ∧ 2 ≤ q ∧ q < p | +4 | `yes` |
| `ctx_folded_modadd` | 5 ≤ k | 17 ≤ k | +1 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | +4 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | +5 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | +4 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | +6 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | +9 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | +3 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | +3 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | +14 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | +3 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | +4 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | +4 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | +5 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | +7 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | +6 | `yes` |
| `ctx_folded_modadd` | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | +2 | `yes` |
| `ctx_folded_modadd` | q < p | Nat.Prime p ∧ Nat.Prime q ∧ q < p | +6 | `yes` |
| `ctx_folded_modadd` | q < p | ¬q ∣ p ∧ 2 ≤ q ∧ q < p | +4 | `non-tree` |
| `ctx_folded_modadd` | Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | +3 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | +3 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | +2 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | +5 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q | Nat.Prime p ∧ Nat.Prime q ∧ q < p | +6 | `non-tree` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q | 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | +5 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ Nat.Prime q | Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | +3 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | ¬q ∣ p | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | 5 ≤ k | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | +7 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | 2 ≤ k ∧ 2 * p ≤ k_1 | +3 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | q < p | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | Nat.Prime p ∧ Nat.Prime q | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | +18 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | 2 ≤ p | +2 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | 2 * p ≤ k_1 ∧ 1 ≤ k | +3 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | +4 | `yes` |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | k ≤ p * p ∧ 1 ≤ k | +3 | `yes` |
| `ctx_folded_modadd` | 2 ≤ p | 1 ≤ q ∧ 2 ≤ p | +2 | `yes` |
| `ctx_folded_modadd` | Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | +3 | `yes` |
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
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [da6e95] | (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [f6458b] | +3 | `yes` |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [da6e95] | ∀ (a : ZMod 2), 0 ≤ f a ∧ ∀ (a : ZMod 2), f a… [b73f00] | +4 | `yes` |
| `ctx_generative_dro` | OpenTheory.Assumptions.Task.Deterministic κ f… [618b20] | ∀ (z : α), edist (f z) (g z) ≤ e ∧ OpenTheory.… [1e50e2] | +3 | `yes` |
| `ctx_generative_dro` | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [64789e] | ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [81c28c] | +3 | `yes` |
| `ctx_generative_dro` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [206095] | +8 | `yes` |
| `ctx_generative_dro` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [64789e] | +3 | `yes` |
| `ctx_generative_dro` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [ddcd86] | +3 | `yes` |
| `ctx_generative_dro` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | ∀ t < k, InformationTheory.klDiv ((OpenTheory.… [2b67f2] | +5 | `yes` |
| `ctx_generative_dro` | ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [81c28c] | ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx.toMeas.… [c53b78] | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [b797e7] | +6 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [79257f] | +16 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [da6e95] | +5 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic κ f… [618b20] | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel κ_1 ∧ OpenThe… [ca9482] | +5 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [1c0874] | +9 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | InformationTheory.klDiv ctx.toMeas.dataLaw (ct… [9ac8c1] | +6 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | 2 ≤ k | +2 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [96201d] | +6 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [bd8ff1] | +5 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | InformationTheory.klDiv (OpenTheory.Generative… [c594ca] | +7 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [fd7059] | +7 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel κ_1 ∧ Measure… [6f8573] | +5 | `yes` |
| `ctx_info_theory` | ∀ (θ : β), r ≤ g θ + f_2 θ ∧ MeasureTheory.IsP… [47a716] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [6a01f4] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [31c981] | ∀ (θ : β), r ≤ g θ + f_2 θ ∧ MeasureTheory.IsP… [47a716] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [31c981] | LipschitzWith c f ∧ OpenTheory.Probability.was… [77dec2] | +6 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [31c981] | ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun (ω :… [4c4f19] | +4 | `yes` |
| `ctx_info_theory` | ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun (ω :… [4c4f19] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [277ce2] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [31c981] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.population ∧… [78fea2] | MeasureTheory.IsFiniteMeasure s_1.population ∧… [b5116d] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.population ∧… [78fea2] | MeasureTheory.IsFiniteMeasure s_1.population ∧… [a25d14] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Assumptions.Task.Deterministic κ f… [566124] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [31c981] | +3 | `non-tree` |
| `ctx_l3_contexts` | v_Tensor_1 = 0 | v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | +2 | `yes` |
| `ctx_l3_contexts` | ProbabilityTheory.IsMarkovKernel κ | OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.dataLaw | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_Tensor_1 = 0 | +1 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | +9 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel κ | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_AdamWState.optimizerState.weightDecay = 0 | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure S | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.latentPrior | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.initMem | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_Tensor_3 = 0 | +1 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure P | +2 | `yes` |
| `ctx_l3_contexts` | MeasureTheory.IsProbabilityMeasure S | OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | +3 | `non-tree` |
| `ctx_l3_contexts` | MeasureTheory.IsProbabilityMeasure S | OpenTheory.Generative.GuardedContaminated P Q e S | +1 | `yes` |
| `ctx_l3_contexts` | v_Tensor_3 = 0 | v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | +2 | `non-tree` |
| `ctx_relabelled_modadd` | 5 ≤ k | 17 ≤ k | +1 | `yes` |
| `ctx_relabelled_modadd` | 2 * p ≤ k_1 ∧ 1 ≤ k | 2 ≤ k ∧ 2 * p ≤ k_1 | +2 | `yes` |
| `ctx_relabelled_modadd` | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | +4 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | +3 | `yes` |
| `ctx_relabelled_modadd` | ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | +7 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | +6 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | +6 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | +14 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | +8 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 3 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | +10 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | +9 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 2 * 3 ^ 14 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | +6 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | +3 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 2 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 1 ≤ k | +2 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | +11 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | +4 | `yes` |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | +3 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | +3 | `yes` |
| `ctx_relabelled_modadd` | OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | +2 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ k | 5 ≤ k | +1 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ k | Nat.Prime k | +1 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ k | 2 ≤ k ∧ 2 * p ≤ k_1 | +3 | `non-tree` |
| `ctx_relabelled_modadd` | 2 ≤ p | r ≠ 0 ∧ 2 ≤ p | +2 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | +4 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | +4 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | +8 | `yes` |
| `ctx_relabelled_modadd` | 2 ≤ p | OpenTheory.Generative.GuardedSelectionBiased (… [754427] | +8 | `yes` |
| `ctx_relabelled_modadd` | v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | +3 | `yes` |
| `ctx_relabelled_modadd` | ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | +2 | `yes` |
| `ctx_relabelled_modadd` | 1 ≤ k | 2 * p ≤ k_1 ∧ 1 ≤ k | +2 | `yes` |
| `ctx_relabelled_modadd` | 1 ≤ k | 2 ≤ k | +1 | `yes` |
| `ctx_relabelled_modadd` | 1 ≤ k | ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | +4 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | 0 ≤ r ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | +4 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | +6 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | +3 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ↑v_Fin < ↑v_Fin_1 | +2 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | v_ICLRegime.κ₄ = 3 | +2 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | +2 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | +4 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4d84c6] | +5 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | 0 < r ∧ 1 ≤ k_2 | +3 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | +5 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | +3 | `yes` |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | 2 ≤ k | +2 | `yes` |
| `ctx_sequence_icl` | 2 ≤ k | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | +3 | `yes` |
| `ctx_sequence_icl` | 2 ≤ k | ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | +4 | `yes` |
| `ctx_setting_bridge_near` | ∀ (x : α), x + x = 0 | ∀ (x : α), x + x = 0 ∧ 0 ≤ r_1 | +5 | `yes` |
| `ctx_setting_bridge_near` | Nat.Prime p ∧ Nat.Prime q ∧ q < p | Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ r_1 ∧ q < p | +5 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Generative.CoupledStabilityAndRobus… [d7168d] | OpenTheory.Generative.CoupledStabilityAndRobus… [8e586a] | +2 | `yes` |
| `ctx_setting_bridge_near` | r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [ff68b6] | +12 | `yes` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | OpenTheory.Generative.CoupledStabilityAndRobus… [d7168d] | +10 | `yes` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [3976a4] | +17 | `yes` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | OpenTheory.Generative.CoupledStabilityAndRobus… [7303a5] | +7 | `yes` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | s ∈ OpenTheory.Assumptions.Near e (OpenTheory.… [bb6e17] | +4 | `yes` |
| `ctx_setting_bridge_near` | q < p | Nat.Prime p ∧ Nat.Prime q ∧ q < p | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [36d2b2] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (x : α), x + x = 0 | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [69ab5a] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | μ E ≤ e ∧ MeasureTheory.IsProbabilityMeasure μ… [5eeefd] | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (k : Fin k), ENNReal.ofReal (f_2 k + r) ≤ e_… [fb830e] | +6 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [e5aae2] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Real.log (1 / r_1) / (8 * r ^ 2) ≤ ↑n ∧ 0 < r ∧ 0 < r_1 | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | decide (Fintype.card α ≤ k) = true | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [4e04b0] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ ρ ∈ E_1, MeasureTheory.IsProbabilityMeasure… [b3e03c] | +8 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | v_Prop → E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1… [785e6e] | +8 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ e ≤ e_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ℓ x ∈ v_Finset ∧ ∀ (z : α × β), ℓ x z = 0 ∨ ℓ… [478aeb] | +8 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure P | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [4eb330] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 2 ≤ p | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [322900] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | NeZero q ∧ Nonempty (ZMod p) ∧ NeZero p ∧ Meas… [0fc51b] | +9 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [52e6a5] | +12 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ OpenTheory.A… [590346] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [29a1ce] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Generative.CoupledStabilityAndRobus… [e6a41e] | +13 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | q < p | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | q ≤ p ∧ 2 ≤ q | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [61cc5a] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [9e9961] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∃ (f_1 : α → β) (g_1 : α → β), Measurable f_1… [6de0b8] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p… [4f3330] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | μ E ≤ e ∧ MeasureTheory.IsFiniteMeasure μ ∧ EN… [42ae0a] | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [864426] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 0 < k | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [ecacd7] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ MeasureTheor… [af85b5] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.Generative.BridgePropagation… [ba6eb7] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | u = true → v_Prop ∧ u_1 = true → v_Prop_1 ∧ (u… [ce5edd] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | 0 ≤ r_1 | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | MeasureTheory.NullSingletonClass μ ∧ OpenTheor… [31118a] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | NeZero q ∧ Nonempty (ZMod p) ∧ NeZero p ∧ Meas… [b21b3f] | +9 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1 ∧ Measur… [65d432] | +6 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [a6788b] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | r_4 < (r_5 - r) / (r_1 + r_2 / r_3) ∧ 0 < r_4… [15a821] | +6 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | μ {ω₁ : α_5 \| f ω₁ ∧ s ∉ OpenTheory.Assumptio… [be894d] | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ E ⊆ E_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [de3b48] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (i : Fin k_1), v_TwoLayerNet.W₂ 0 i = ↑(f i)… [adfaa4] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (f_1 : α → β) (hf : Measurable f_1), f f_1 →… [4aa50c] | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 < k | v_EmpiricalDatasetLocalizationCert.loss x ∈ v_… [c1f71e] | +6 | `yes` |
| `ctx_setting_bridge_near` | 0 < k | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [b3b424] | +11 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [6237c2] | +9 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | OpenTheory.Generative.CoupledStabilityAndRobus… [9fc9df] | +6 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | ∀ (x : α), x + x = 0 ∧ 0 ≤ r_1 | +3 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | OpenTheory.Generative.CoupledStabilityAndRobus… [a49add] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | ∀ (S : Fin n → α) (i : Fin n) (z' : α), \|A S… [594686] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | ∀ (W W' : β → γ → ℝ) (z : α × β), \|ℓ_2 W z -… [ef404e] | +12 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | OpenTheory.Generative.CoupledStabilityAndRobus… [41ea6c] | +6 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | e ≠ ⊤ ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | v_Finsetᶜ.Nonempty ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | OpenTheory.Bridge.LocalToGlobal μ_1 μ f E e ∧… [bc289f] | +5 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [e27a24] | +11 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | 0 < r_2 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_1 | +4 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [b49f8c] | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | 0 ≤ r_1 ∧ MeasureTheory.IsProbabilityMeasure S… [7ede8f] | +3 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [b3b424] | +9 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ r_1 ∧ q < p | +7 | `non-tree` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 | OpenTheory.Generative.CoupledStabilityAndRobus… [177412] | +6 | `yes` |
| `ctx_setting_bridge_near` | 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [b49f8c] | OpenTheory.Generative.CoupledStabilityAndRobus… [b7a292] | +7 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9f3d9e] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6c7528] | +14 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9f3d9e] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | +14 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6c7528] | +15 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | +15 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | ∀ (θ : α_3), Measurable (s.pointLoss θ) ∧ Open… [a235ce] | +6 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | +16 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | +10 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | +12 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [c07525] | +10 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [15fa25] | +6 | `yes` |
| `ctx_setting_iid` | ∀ (θ : α_3), Measurable (s.pointLoss θ) ∧ Open… [a235ce] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [cae4a0] | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | +14 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | +10 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [d1d612] | +20 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.los… [7947e1] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | +9 | `non-tree` |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [7a62d8] | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9fb811] | +5 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | +1 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6c7528] | +15 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9c5ef2] | +11 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | ∀ (θ : α_3), Measurable (s.pointLoss θ) ∧ Open… [a235ce] | +6 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.loss | +1 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6ac93f] | +11 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [c07525] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [62fada] | +10 | `yes` |
| `ctx_setting_iid` | ∀ (h : β), v_Dataset.empiricalRisk (ℓ x) ℓ_1 ≤… [56c1fa] | ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [61971e] | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +2 | `yes` |
| `ctx_setting_iid` | ∀ (z : α × β), 0 ≤ s.pointLoss x z | ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ MeasureTh… [54b44c] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | OpenTheory.Assumptions.Objective.ZeroOne ℓ | +1 | `yes` |
| `ctx_setting_iid` | ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [ece4a1] | ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [61971e] | +2 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Objective.ZeroOne s.los… [7947e1] | +4 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0a6b3f] | +5 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.los… [7947e1] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | +13 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9c5ef2] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6ac93f] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | +9 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [270244] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [c07525] | +9 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [62fada] | +9 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [15fa25] | +5 | `non-tree` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9f3d9e] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.FiniteClass s.model | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.FiniteClass f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [7a62d8] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | \|OpenTheory.rademacherAvg g (fun (i : Fin k)… [caee69] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : OpenTheory.QuantizedMLP.Code 118 4) (z… [3a21b3] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (θ : α), 0 ≤ f θ ∧ ∑ θ : α, f θ = 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [1c2046] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Bounded01 s.loss | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ h ∈ v_Finset, Measurable (supervisedLossClas… [80e482] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : β), v_Dataset.empiricalRisk (ℓ x) ℓ_1 ≤… [56c1fa] | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (z : α × β), 0 ≤ s.pointLoss x z | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Bounded01 ℓ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [ece4a1] | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic s.task f | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a94879] | +7 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | s ∈ {s : OpenTheory.Assumptions.Setting α β γ… [f27c80] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i v ∧ ∀ (… [698cb5] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 0 ≤ r | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.Integrable (s.pointLoss x) s.law | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.PACBayes.IsDist f ∧ ∀ (h : α), 0 < g h | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 0 < k | +4 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0a6b3f] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | +12 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | +14 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂ 0 k_3\|… [0468d0] | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [1c4c37] | +5 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | +10 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | +15 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +4 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_iid` | k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_setting_iid` | MeasureTheory.Integrable (s.pointLoss x) s.law | ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ MeasureTh… [54b44c] | +2 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [15fa25] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [cae4a0] | +3 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [07b971] | OpenTheory.Generative.WellPosedSetting s | +3 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [07b971] | OpenTheory.Assumptions.Population.Uniform s.po… [8bf012] | +2 | `yes` |
| `ctx_setting_wellposed` | LipschitzWith c f | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86c4ef] | +3 | `yes` |
| `ctx_setting_wellposed` | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [e9fa86] | ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [85d90e] | +2 | `yes` |
| `ctx_setting_wellposed` | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [e9fa86] | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ M… [597ac0] | +2 | `yes` |
| `ctx_setting_wellposed` | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [e9fa86] | ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ OpensMe… [bd8558] | +2 | `yes` |
| `ctx_setting_wellposed` | Measurable f | Continuous f | +1 | `yes` |
| `ctx_setting_wellposed` | ProbabilityTheory.IsMarkovKernel s.task | OpenTheory.Assumptions.Population.Probability… [07b971] | +3 | `yes` |
| `ctx_setting_wellposed` | ProbabilityTheory.IsMarkovKernel s.task | OpenTheory.Assumptions.Task.Deterministic s.task f | +1 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Uniform μ | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | 1 ≤ k | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | Measurable f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | 0 < r | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel s.task | +1 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic κ f | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.Integrable f μ | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Holds v_Region f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Holds v_Region g | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure s.sampling | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | s ∈ v_Region ∧ ∀ A ∈ E, MeasureTheory.IsProbab… [50ca95] | +7 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Probability… [5c7aae] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Generative.CoupledStabilityAndRobus… [b7960c] | OpenTheory.Generative.CoupledStabilityAndRobus… [6ce238] | +5 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Objective.ZeroOne s.los… [c23a23] | OpenTheory.Assumptions.Objective.ZeroOne s_1.l… [734a3a] | +15 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Objective.ZeroOne s.los… [c23a23] | OpenTheory.Assumptions.Objective.ZeroOne s.los… [ba7d05] | +3 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [715454] | +3 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Uniform s.po… [8bf012] | OpenTheory.Assumptions.Population.Uniform s.po… [dd6178] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region g | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [715454] | +3 | `non-tree` |
| `ctx_setting_wellposed` | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ M… [597ac0] | OpenTheory.Generative.CoupledStabilityAndRobus… [6ce238] | +8 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [715454] | OpenTheory.Assumptions.Holds v_Region f ∧ ∀ (s… [6a4455] | +1 | `yes` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure s.sampling | OpenTheory.Generative.WellPosedSetting s | +5 | `non-tree` |
| `ctx_setting_wellposed` | Continuous f | LipschitzWith c f | +1 | `yes` |
| `ctx_setting_wellposed` | Continuous f | OpenTheory.Generative.CoupledStabilityAndRobus… [b7960c] | +11 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Objective.ZeroOne s.los… [c23a23] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Population.Uniform s.po… [8bf012] | +4 | `non-tree` |
| `ctx_setting_wellposed` | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86c4ef] | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86d0f5] | +2 | `yes` |
| `ctx_setting_wellposed` | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86c4ef] | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [e9fa86] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Uniform s.population | OpenTheory.Assumptions.Population.Uniform s.po… [8bf012] | +3 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [5c7aae] | OpenTheory.Assumptions.Population.Probability… [07b971] | +2 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [5c7aae] | OpenTheory.Assumptions.Population.Uniform s.population | +1 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | tsupport g ⊆ ↑v_Opens ∧ Continuous g ∧ Analyti… [6956c8] | +9 | `yes` |
| `ctx_singular_slt` | ⊤ (empty assumptions) | 0 < r | +2 | `yes` |
| `ctx_singular_slt` | 0 < r | 1 < k ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 1 < k_2… [6af165] | +8 | `yes` |
| `ctx_singular_slt` | 0 < r | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_1 ∧ r_1 ≤… [0f2d5d] | +7 | `yes` |
| `ctx_singular_slt` | 0 < r | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ OpenTheory.Trunc… [6f7067] | +6 | `yes` |
| `ctx_sota_architectures` | 0 < r | Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | +15 | `yes` |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | 0 < r | +2 | `yes` |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | 2 ≤ k | +3 | `yes` |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | 4 ≤ p | +2 | `yes` |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | 2 ≤ p | +3 | `yes` |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | 1 ≤ k | +3 | `yes` |
| `ctx_sota_architectures` | 1 ≤ k | 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ 1 < r | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | +2 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ r < r_1 | 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [ccc86c] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | 0 < k_1 ∧ MeasureTheory.Integrable (fun (z : O… [4c80a9] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | +14 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | +17 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | +17 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | +14 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | +13 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | +7 | `yes` |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [2c4aca] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [53094a] | +2 | `yes` |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [3325e1] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∑ w : α, g w * f_2 w ^ 2 = r_7 ^ 2 ∧ ∑ w : α,… [f7a26e] | +17 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [04e46a] | +14 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [73c50c] | +10 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [91ee68] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [2d4f8e] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [357ce0] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k ∧ 0 < k_1 ∧ 1 < r | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < r_2 ∧ 0 < r ∧ r < r_1 | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [6a443e] | +8 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | +6 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d631c5] | +11 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | +11 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | MeasureTheory.Integrable g v_Population.law ∧… [026d5b] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [3964cb] | +9 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [dd0b89] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [eb1070] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [0e2e5d] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r | +1 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [5fa967] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑k ∧ 0 < ↑k_1 ∧ deriv v_TwoLayerNet.act.σ… [c2387e] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [b63c4a] | +6 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [4ec38a] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [67043b] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | f (OpenTheory.PreconditionedDescent.preconditi… [d7863d] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [fa7127] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < r_1 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [92eed7] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [cf7388] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | r ≤ r_1 | +1 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | LipschitzWith 1 f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [c9e431] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < r ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h… [adaa96] | +6 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [59ef99] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | MeasureTheory.AEStronglyMeasurable (fun (z : α… [0ec3a0] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ deriv v_TwoLayerNet.act.σ (OpenTheor… [232395] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [3a368b] | +12 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [98c2aa] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | f (OpenTheory.PreconditionedDescent.preconditi… [2f8bff] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [30efbf] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | +2 | `yes` |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [d97143] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | +10 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [2c91fd] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ 0 < r_1 | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [8efc9a] | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | +8 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | +13 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [92e5b6] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [5c96e9] | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [868010] | +14 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [ae0e02] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ r ≤ r_1 | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [1b71bb] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [37c8d6] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [e47d43] | +9 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [61dcc2] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [19d24a] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [2ec0df] | +18 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | +11 | `yes` |
| `ctx_training_dynamics` | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | 0 ≤ r ∧ 0 < r_1 | +2 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_1 | 0 < r ∧ 0 < r_1 | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | +2 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | +2 | `yes` |
| `ctx_training_dynamics` | r ≤ r_1 | 0 ≤ r ∧ r ≤ r_1 | +2 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [b4c708] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [61dcc2] | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [895636] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [015b5c] | +2 | `yes` |
