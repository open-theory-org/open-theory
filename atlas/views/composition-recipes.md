# OpenTheory Structural Composition Recipes vs. Logical Nesting (`R₂ ⊂ R₁`)

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

> **Separation Principle:** **Structural composition** builds new composed architectures and tasks from atomic primitives using closed combinators (`seq`, `par`, `scan`, `reparam`, `comp`) plus Lean-proved preservation rules. **Logical nesting** (`R₂ ⊂ R₁`) adds assumptions to restrict an assumption region so ceilings inherit downward without constructing a new object.

- **Recipes Source:** `lean-graph` · **Structural Recipes:** 7 (architecture=4, bridge-transfer=1, computational-cost=1, functional-analysis=1)
- **Logical Nesting Edges (`R₂ ⊂ R₁`):** 1026 Hasse cover inclusions across 12 contexts

## 1. Closed Structural Combinators & Preservation Rules

| Combinator | Lean Syntax Anchor | Recipes | Semantics |
|---|---|---|---|
| `seq` | `Models.Grammar.Arch.seq` | 4 | Sequential layer/block composition (f₂ ∘ f₁ with concatenated parameter ABI `ps ++ qs`) |
| `par` | `Models.Grammar.Arch.par` | 2 | Parallel branch/residual composition (`par`, `fork`, `residual`) |
| `scan` | `Models.Grammar.Arch.scan` | 1 | Fixed-horizon unrolled recurrence / trajectory scan |
| `reparam` | `Models.Grammar.Arch.reparam` | 1 | Closed parameter reindexing / weight tying / gauge reindexing (`ParamMap`) |
| `comp` | `Function.comp` | 1 | Task / map functional composition (`g ∘ f` preserving Lipschitz, continuity, measurability, sub… |
| `union` | `MeasureTheory.measure_union_le` | 0 | Shared-measure failure event union composition (`δ₁ + δ₂`) |
| `kernel-comp` | `ProbabilityTheory.Kernel.comp` | 0 | Markov kernel / pushforward data-processing composition (`klDiv` / `dataLaw`) |
| `product-coupling` | `OpenTheory.Bridge.Holds.near` | 0 | Quantitative Near-ball & coupled localization-plus-training transfer composition |

## 2. Clickable Composition Recipes (Architectures, Tasks & Multi-Step Derivations)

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

<details><summary><strong>[functional-analysis]</strong>  (`comp`, `seq` · <code>ctx_borel_prob</code> · <code>lean-backed</code>)</summary>

- **Recipe ID:** `recipe_lipschitz_comp_borel_chain` (Sequent: `—`)
- **Atomic Inputs:** ∅
- **Composed Output:** 
- **Preservation Steps:**
- **Lean Anchors:** `OpenTheory.Generative.ruleLipComp_sound`

</details>

## 3. Logical Nesting (`R₂ ⊂ R₁`, Strictly Separate from Structural Composition)

| Context | Outer Region (`R₁`, weaker) | Inner Region (`R₂`, stronger) | Added Closure Props | Tree Edge |
|---|---|---|---|---|
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | E ⊆ E_1 | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSymmetricLabelNoi… [323905] | +4 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ctx.adaptLaw = ctx.pretrainSetting.law | +2 | `yes` |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [9bf7e9] | +6 | `yes` |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [d487e0] | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [75d193] | +6 | `yes` |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [c84494] | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [279a80] | +3 | `yes` |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [9856d3] | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [d487e0] | +2 | `yes` |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [9856d3] | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [6b49a3] | +2 | `yes` |
| `ctx_feature_learning` | 0 < r_1 | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [75d193] | +11 | `non-tree` |
| `ctx_feature_learning` | 0 < r_1 | ∑ w, g w = 1 ∧ ∑ w, g w * f_2 w ^ 2 = r_2 ^ 2… [bb5ef7] | +4 | `yes` |
| `ctx_feature_learning` | 0 < r_1 | (1 + r * v_SpectralGap.leading) ^ (2 * k) * r_… [f30b00] | +8 | `yes` |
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
| `ctx_generative_dro` | Nonempty β | Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [84b8a1] | +3 | `yes` |
| `ctx_generative_dro` | Nonempty β | Nonempty γ ∧ Nonempty β | +2 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | k ≤ Fintype.card Bool | +2 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel (ctx.decoder… [7b6d3f] | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | Nonempty α ∧ MeasureTheory.IsProbabilityMeasur… [3d5d66] | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | OpenTheory.Generative.WellPosedSetting s ∧ Mea… [461192] | +3 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | Nonempty β | +2 | `yes` |
| `ctx_generative_dro` | ⊤ (empty assumptions) | OpenTheory.Generative.WellPosedSetting s ∧ Ope… [b18524] | +3 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | μ Set.univ = μ_1 Set.univ ∧ MeasureTheory.IsPr… [6c3c00] | +2 | `yes` |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [b54b2e] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [94b262] | +5 | `yes` |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [b54b2e] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [73544d] | +8 | `yes` |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [b54b2e] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [44f396] | +8 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [92d055] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [44f396] | +5 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.population ∧… [88211a] | MeasureTheory.IsFiniteMeasure s_1.population ∧… [99d87b] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.population ∧… [88211a] | MeasureTheory.IsFiniteMeasure s_1.population ∧… [c28bf0] | +3 | `yes` |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Measurable (ℓ x) | +3 | `yes` |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Measurable (ℓ x) | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | +3 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | Function.Injective f | +2 | `yes` |
| `ctx_info_theory` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure s_1.population ∧… [fa88ad] | +3 | `yes` |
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
| `ctx_info_theory` | ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun ω =>… [beba07] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [94b262] | +5 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | MeasureTheory.IsFiniteMeasure μ ∧ ProbabilityT… [89253e] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | MeasureTheory.IsFiniteMeasure μ ∧ Measurable f… [4919b7] | +3 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | μ Set.univ = μ_1 Set.univ ∧ MeasureTheory.IsFi… [38d6cf] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | MeasurableSet E ∧ MeasureTheory.IsFiniteMeasur… [663d56] | +3 | `yes` |
| `ctx_info_theory` | Measurable (ℓ x) | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Measurable (ℓ x) | +4 | `non-tree` |
| `ctx_info_theory` | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [df7143] | LipschitzWith c f ∧ OpenTheory.Probability.was… [5f089e] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Proba… [a1a500] | ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheory.IsPro… [23b55a] | +5 | `yes` |
| `ctx_info_theory` | MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [92d055] | +7 | `yes` |
| `ctx_info_theory` | MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 ∧… [ed0982] | +3 | `yes` |
| `ctx_info_theory` | r ∈ Set.Icc 0 1 | r ∈ Set.Icc 0 1 ∧ k_1 ≤ k_2 | +2 | `yes` |
| `ctx_info_theory` | MeasurableSet E | MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | +5 | `yes` |
| `ctx_info_theory` | MeasurableSet E | MeasurableSet E ∧ MeasureTheory.IsFiniteMeasur… [663d56] | +8 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ_1 | MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | +6 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ_1 | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | +6 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Probability.IsCoupling μ μ_1 P ∧ Me… [67492f] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | +5 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.BinomialTail.count E v_Sample ≤ k ∧… [cb43c7] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | +7 | `non-tree` |
| `ctx_info_theory` | OpenTheory.Probability.IsCoupling μ μ_1 P | OpenTheory.Probability.IsCoupling μ μ_1 P ∧ Me… [67492f] | +3 | `non-tree` |
| `ctx_info_theory` | ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheory.IsPro… [23b55a] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [73544d] | +5 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | LipschitzWith c f ∧ ∀ (x : α), \|f x\| ≤ r ∧ M… [0f28fc] | +3 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [b54b2e] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [92d055] | +7 | `non-tree` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | ∀ (x_2 y : α), edist x_2 y ≤ e ∧ MeasureTheory… [4f4099] | +3 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | Measurable fun p => edist p.1 p.2 ∧ MeasureThe… [0d6709] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | ∀ (x : α), f x ≤ 1 ∧ ∀ (x : α), 0 ≤ f x ∧ Meas… [b2d62c] | +5 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun ω =>… [beba07] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [df7143] | +6 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Proba… [a1a500] | +2 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | ∀ (ω : α), e ≤ f ω + g ω ∧ MeasureTheory.IsPro… [81427d] | +4 | `yes` |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | MeasureTheory.IsProbabilityMeasure μ_1 ∧ OpenT… [31730a] | +2 | `yes` |
| `ctx_info_theory` | NeZero k | NeZero k ∧ ∀ (j : Fin k_3), 0 ≤ g j | +2 | `yes` |
| `ctx_info_theory` | NeZero k | NeZero k ∧ 0 ≤ r | +3 | `yes` |
| `ctx_info_theory` | Measurable f | MeasureTheory.IsFiniteMeasure s_1.population ∧… [c28bf0] | +4 | `non-tree` |
| `ctx_info_theory` | Measurable f | ∀ (x : α), f x ≤ 1 ∧ ∀ (x : α), 0 ≤ f x ∧ Meas… [b2d62c] | +10 | `non-tree` |
| `ctx_info_theory` | Measurable f | LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [df7143] | +11 | `non-tree` |
| `ctx_info_theory` | Measurable f | MeasureTheory.IsFiniteMeasure μ ∧ Measurable f… [4919b7] | +8 | `non-tree` |
| `ctx_info_theory` | Measurable f | ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheory.IsPro… [23b55a] | +12 | `non-tree` |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ OpenTheory.… [c53ef2] | +4 | `yes` |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ r < StatLea… [d73887] | +5 | `yes` |
| `ctx_instance_modularaddition` | ⊤ (empty assumptions) | NeZero p | +2 | `yes` |
| `ctx_instance_modularaddition` | NeZero p | NeZero p ∧ OpenTheory.Assumptions.Population.Uniform P | +2 | `yes` |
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
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_Tensor_1 = 0 ∧ v_Tensor_3 = 0 | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.HeadsEq k v_Arch f | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedContaminated P Q e S | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (i : Fin k), (f i).bias = 0 | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.ResidualMLP k k_1 f | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | k_1 > 0 ∧ OpenTheory.Assumptions.Architecture.… [bd8cf6] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.CausalAtte… [8819ed] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (θ : α), (g θ).second.bias = 0 ∧ ∀ (θ : α),… [002029] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedSelectionBiased P f S | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∃ decode, ∀ (θ : α), f θ = (OpenTheory.Grammar… [120546] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.CausalAtte… [1281ba] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.coupledDatasets | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Grammar.Properties.IsPositivelyHomo… [efc118] | +4 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Activation… [c8900e] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [962d84] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Exact.InBox v_Box v_Tensor ∧ OpenTh… [298b22] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Generative.GuardedWithoutReplacemen… [1147a8] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (θ : α), (g θ).first.bias = 0 ∧ ∀ (θ : α), f… [fd658c] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [63a507] | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.HeadsEqPac… [9fd40c] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.GRU k k_1 k_2 f | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | v_MLP.first.bias = 0 ∧ v_MLP.second.bias = 0 [07a478] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.stream | +2 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.RNN k k_1… [c8630d] | +3 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | ∀ (θ : α), (f_2 θ).bias = 0 ∧ ∀ (θ : α), f θ =… [79d9a3] | +5 | `yes` |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.SingleHead… [56aee4] | +2 | `yes` |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.RNN k k_1… [c8630d] | OpenTheory.Assumptions.Architecture.RNN k k_1… [9a58af] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∃ y, ∀ (y' : α), f y' ≤ f y | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.ZeroOne s.loss | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (x_2 : α), x_2 + x_2 = 0 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | g ∈ E | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic s.ta… [43c4c7] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic s.ta… [efffe4] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (z : α × β), s.pointLoss x z = 0 ∨ s.pointLo… [d5393d] | +6 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (g : β), MeasurableSet (f g) | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty β ∧ ProbabilityTheory.IsMarkovKernel κ | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | s.sampling E ≤ e ∧ ENNReal.ofReal \|(s.samplin… [aaa52b] | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (k : Fin k), ENNReal.ofReal (f_2 k + r) ≤ e_… [3f3f91] | +6 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Junta v_Finset f | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.distToSet μ f E < e | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [b2518f] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Invariant f g | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Lipschitz c f | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ g ∈ E, ∀ (hg : Measurable g), OpenTheory.Bri… [d0812d] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty α ∧ MeasureTheory.IsProbabilityMeasure S | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | MeasureTheory.SFinite s.population ∧ OpenTheor… [7cee9e] | +4 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [481352] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty γ ∧ Nonempty α ∧ Nonempty β ∧ Measure… [d33d78] | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p… [a705b7] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure μ | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | e ≤ e_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Invariant (fun σ x… [6814db] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty α ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [23d15a] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | s ∈ OpenTheory.Assumptions.Instances.Parity.re… [91021e] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | v_Finsetᶜ.Nonempty ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | e ≠ ⊤ ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (f_1 : β → γ), ∃ g ∈ E, ↑{x \| f_1 x ≠ g x}.… [d01b39] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty β ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.Architectu… [b375fb] | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Nonempty β ∧ MeasureTheory.IsFiniteMeasure P | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | v_TestClass.tests ⊆ v_TestClass_1.tests | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.IsAddHom f | +5 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | NeZero p | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (q : γ), f g q | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | E ⊆ E_1 | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | Measurable f | +12 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic κ f | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.StdGaussian μ | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | (decide (v_SubadditiveCost.costXY f ≤ k) && de… [9b141a] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.LinearityZMod.rej f < 1 / 6 | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [b0c98d] | +7 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | +3 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [05abad] | +2 | `yes` |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | OpenTheory.Bridge.rej μ_1 f g < ENNReal.ofReal… [ba5e40] | +6 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [6690e7] | +20 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [30a03b] | +11 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.los… [482fea] | +5 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [eaaa87] | +18 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5564f3] | +21 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [efabac] | +18 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5b0ce1] | +11 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [fba9a2] | +11 | `yes` |
| `ctx_setting_bridge_near` | ∀ (x_2 : α), x_2 + x_2 = 0 | ∀ (x_2 : α), x_2 + x_2 = 0 ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [43c4c7] | OpenTheory.Assumptions.Objective.ZeroOne s.los… [482fea] | +4 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [43c4c7] | s_1.model = s.model ∧ ∀ (o : γ) (y : β), 0 ≤ s… [4bb6cb] | +7 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [efffe4] | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [6690e7] | +19 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [efffe4] | s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [eaaa87] | +17 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Deterministic s.ta… [efffe4] | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5564f3] | +20 | `non-tree` |
| `ctx_setting_bridge_near` | ∀ (z : α × β), s.pointLoss x z = 0 ∨ s.pointLo… [d5393d] | OpenTheory.BinomialTail.binomCdf n k r ≤ r_2 ∧… [46e1b1] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [6690e7] | +20 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1 ∧ Measur… [b8143e] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | μ {ω₁ \| f ω₁ ∧ s ∉ OpenTheory.Assumptions.Nea… [9a594c] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | (OpenTheory.Bridge.rej μ f g).toReal ≤ r - r_1… [700517] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Bridge.rej μ f g < e_1 → OpenTheory… [5c574b] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Assumptions.distToSet μ_1 g E ≤ e *… [a573b4] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Bridge.rej μ f g = 0 ∧ 0 ≤ r ∧ Meas… [d75397] | +3 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | Nonempty α ∧ MeasureTheory.IsProbabilityMeasure μ | +2 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [6fffbf] | +8 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ℓ x ∈ v_Finset ∧ ∀ t ∈ v_Finset, Measurable t… [cb09c7] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [eaaa87] | +18 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5564f3] | +21 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | MeasurableSet E ∧ 0 ≤ r ∧ MeasureTheory.IsProb… [dd7b58] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | r + r_1 ≤ (OpenTheory.Bridge.rej μ f g).toReal… [298d24] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [1ce3a7] | +15 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.Bridge.LocalToGlobal μ_1 μ f E e ∧… [ace6a9] | +5 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [dcd08c] | +8 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [fdb22b] | +5 | `yes` |
| `ctx_setting_bridge_near` | e ≤ e_1 | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ e ≤ e_1 | +2 | `yes` |
| `ctx_setting_bridge_near` | e ≤ e_1 | e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [80626d] | +4 | `yes` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5564f3] | +20 | `non-tree` |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_bridge_near` | f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | ∀ (i : Fin n), (MeasureTheory.Measure.map (fun… [2e7f2b] | +2 | `yes` |
| `ctx_setting_bridge_near` | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | NeZero p ∧ 1 / 2 < OpenTheory.Bridge.Linearity… [eb1055] | +3 | `yes` |
| `ctx_setting_bridge_near` | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [efabac] | +13 | `non-tree` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [fdb22b] | f ∈ v_TestClass.tests ∧ MeasureTheory.IsFinite… [80d9dd] | +2 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [fdb22b] | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [3bca6a] | +2 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [fdb22b] | E.indicator 1 ∈ v_TestClass.tests ∧ Measurable… [646aae] | +4 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [fdb22b] | μ E ≤ e ∧ MeasureTheory.IsFiniteMeasure μ ∧ EN… [f049a2] | +3 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [fdb22b] | v_TestClass.tests ⊆ v_TestClass_1.tests ∧ Meas… [c7cd84] | +3 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [fdb22b] | ∀ t ∈ v_TestClass.tests, ∀ (x : α), \|t x\| ≤… [0db791] | +2 | `yes` |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [fdb22b] | (fun x => 1) ∈ v_TestClass.tests ∧ MeasureTheo… [05caf6] | +2 | `yes` |
| `ctx_setting_bridge_near` | v_TestClass.tests ⊆ v_TestClass_1.tests | v_TestClass.tests ⊆ v_TestClass_1.tests ∧ Meas… [c7cd84] | +8 | `non-tree` |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.IsAddHom f | OpenTheory.Assumptions.Task.IsAddHom f ∧ NeZero p | +4 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | NeZero p ∧ OpenTheory.Bridge.LinearityZMod.rej… [764b76] | +5 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | OpenTheory.Bridge.LinearityZMod.voteRate f v_P… [59cfa4] | +3 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [7c8412] | +4 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | +4 | `yes` |
| `ctx_setting_bridge_near` | NeZero p | OpenTheory.Assumptions.Task.IsAddHom f ∧ NeZero p | +6 | `non-tree` |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5b0ce1] | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [6fb592] | +2 | `yes` |
| `ctx_setting_bridge_near` | ∀ (q : γ), f g q | ∀ (q : γ), f g q ∧ 0 ≤ r | +2 | `yes` |
| `ctx_setting_bridge_near` | r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | +4 | `non-tree` |
| `ctx_setting_bridge_near` | E ⊆ E_1 | e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [80626d] | +5 | `non-tree` |
| `ctx_setting_bridge_near` | E ⊆ E_1 | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ E ⊆ E_1 | +2 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | f ∈ E ∧ Measurable f | +2 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ Measura… [4cafd0] | +3 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | 0 ≤ r_1 ∧ MeasureTheory.IsProbabilityMeasure S… [21bc6e] | +3 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [f61a97] | +3 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | +3 | `yes` |
| `ctx_setting_bridge_near` | Measurable f | 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [1ce3a7] | +5 | `non-tree` |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [5d558b] | +5 | `yes` |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | s ∈ OpenTheory.Bridge.RiskRegular r_1 y ∧ ∀ g… [d7532f] | +6 | `yes` |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LinearityZMod.rej f < 1 / 6 | NeZero p ∧ OpenTheory.Bridge.LinearityZMod.rej… [764b76] | +6 | `non-tree` |
| `ctx_setting_bridge_near` | ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [b0c98d] | ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [c28f25] | +1 | `yes` |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [5d558b] | +8 | `non-tree` |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | s ∈ OpenTheory.Bridge.RiskRegular r_1 y ∧ ∀ g… [d7532f] | +9 | `non-tree` |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | s ∈ OpenTheory.Assumptions.Near e E ∧ E.Finite ∧ e ≠ ⊤ | +2 | `yes` |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧ E.Finite ∧ e ≠ ⊤ | ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5706b4] | +2 | `yes` |
| `ctx_setting_iid` | 0 < k | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f… [a1ff06] | +10 | `yes` |
| `ctx_setting_iid` | 0 < k | ∀ (x : α), \|f_2 x\| ≤ 1 ∧ OpenTheory.IsRadema… [0b09c4] | +3 | `yes` |
| `ctx_setting_iid` | 0 < k | Nonempty α ∧ 0 < k | +5 | `yes` |
| `ctx_setting_iid` | 0 < k | ∀ (i : Fin k), \|f i\| ≤ 1 ∧ 0 < k | +2 | `yes` |
| `ctx_setting_iid` | 0 < k | 1 ≤ k | +1 | `yes` |
| `ctx_setting_iid` | 0 < k | 0 < k ∧ 0 < k_1 ∧ 0 ≤ r | +4 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform s.population | OpenTheory.Assumptions.Population.Uniform s.po… [bf61ac] | +5 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform s.population | OpenTheory.Assumptions.Population.Uniform s.po… [9b157f] | +1 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [fd86c8] | +13 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.los… [ef615f] | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1bcd9c] | +5 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0aabbf] | +9 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroOne s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.los… [cc1b0f] | +4 | `yes` |
| `ctx_setting_iid` | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [d1a027] | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [fcc01f] | +2 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [cdcdf9] | NeZero k ∧ NeZero k_1 ∧ ∀ (s : Fin (k_2 + k_3)… [13a0d1] | +2 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [cdcdf9] | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [897276] | +2 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [d58a30] | +9 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | +14 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [11ec3e] | +17 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty | ∀ (v : Fin k), 0 < f v ∧ v_Finset.Nonempty | +2 | `yes` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ 0 ≤ r | +3 | `yes` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ NeZero k_1 | +5 | `yes` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ OpenTheory.JudgedRate.Claim (fun i… [87026c] | +3 | `yes` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ OpenTheory.PoolRate.Claim (fun i =>… [8fa675] | +2 | `yes` |
| `ctx_setting_iid` | NeZero k | NeZero k ∧ OpenTheory.PoolRate.Claim (fun i =>… [e136f7] | +4 | `yes` |
| `ctx_setting_iid` | LipschitzWith c f | MeasureTheory.AEStronglyMeasurable (OpenTheory… [c8d58e] | +4 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform μ | OpenTheory.Assumptions.Population.Uniform μ ∧ Nonempty α | +5 | `yes` |
| `ctx_setting_iid` | k_4 * OpenTheory.BinomialTail.tailNumerator k… [5b7e27] | k_4 * OpenTheory.BinomialTail.tailNumerator k… [0fe06a] | +2 | `yes` |
| `ctx_setting_iid` | Nonempty α ∧ OpenTheory.Assumptions.Task.Deter… [b64eed] | OpenTheory.Assumptions.Population.Uniform s.po… [8a163d] | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.l… [b48a43] | OpenTheory.Assumptions.Objective.ZeroOne s.los… [cc1b0f] | +3 | `non-tree` |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t ∧ 0 ≤ r | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | OpenTheory.Assumptions.Objective.ZeroOne ℓ | +1 | `yes` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [8af05f] | +6 | `yes` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 *… [b75afe] | +8 | `yes` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [43eb4d] | +8 | `yes` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ | ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [329980] | +3 | `yes` |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [43eb4d] | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [b3bca9] | +5 | `yes` |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [43eb4d] | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [11ec3e] | +10 | `non-tree` |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [cdcdf9] | +12 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r | NeZero k ∧ k_1 ≤ k_2 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +5 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [d58a30] | +6 | `non-tree` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | ∀ h ∈ v_Finset, Measurable (supervisedLossClas… [fe472c] | +3 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [fd86c8] | +12 | `non-tree` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a81926] | +9 | `yes` |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n | ∀ (h : OpenTheory.QuantizedMLP.Code k k_1), Me… [bfeac4] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 0 < k | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Uniform s.population | +1 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Dirac x μ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [d1a027] | +7 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_Finset.Nonempty | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | NeZero k | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | LipschitzWith c f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Uniform μ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.FiniteClass f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel (ctx.memUpdat… [156f6c] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Bounded01 ℓ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure μ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k >>> k_1 = 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ↑k_1 * r_3 * r_4 ≥ Real.log ((↑k - 1) * r_1 /… [1b17d0] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.Integrable f μ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k_1 ≤ k_2 ∧ k < 2 ^ k_1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : α), ∑' (x : f i), ℓ i x ≤ 1 ∧ ∑' (i : α), g i ≤ 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_PMF x = 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.PACBayes.uniformOn v_Finset v_Fin ≠ 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_Algorithm.GradientDescent r f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_PMF x = 1 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | √(2 * Real.log 2) < r | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Checks.poolCheck k k_1 k_2 k_3 k_4… [1ebfc3] | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Nonneg s.loss… [f6cbea] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k ≤ Fintype.card α | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k) (j : Fin k_1), \|v_Matrix i j\|… [62a12b] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_AdamWState.optimizerState.weightDecay = 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | r_1 ∈ Set.Icc 0 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_List.length = k | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Bounded01 s.loss | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure P | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k), ∑ v, ℓ i v = 1 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | 0 ≤ r | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ᵐ (z : α) ∂v_Population.law, 0 ≤ f z ∧ f z ≤… [09c84a] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (a b : ℝ), \|v_ActivationFunction.σ a - v_Ac… [30d3e1] | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.PACBayes.IsDist f ∧ ∀ (h : α), 0 < g h | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ i v | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [eaa764] | +6 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | \|OpenTheory.rademacherAvg g (fun i => -f_2 i)… [a855b0] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : OpenTheory.QuantizedMLP.Code 118 4) (z… [11c547] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | s ∈ {s \| OpenTheory.Assumptions.Sampling.IID… [7f1112] | +5 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∑ w, f w * g w = 0 ∧ ∑ w, f w * g w ^ 2 = r ^… [358fc7] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Objective.Squared ℓ | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (z : α), \|ℓ x z\| ≤ r ∧ Measurable (ℓ x) | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.IsRademacherVec f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.FiniteClass s.model | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | f ≠ g | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k_2 ≤ k_3 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | Measurable f | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | k_3 * OpenTheory.BinomialTail.tailNumerator v_… [1dd947] | +7 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | v_Prod ∈ OpenTheory.Specs.Generative.m1CorePropositions | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : β) (z : α), ℓ h z ∈ Set.Icc 0 1 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [eddf55] | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (i : Fin k), OpenTheory.PACBayes.IsDist (ℓ i) | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | Nontrivial α | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure ctx.initMem | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (z : α), \|f z - g z\| ≤ r ∧ MeasureTheory.I… [c5da7b] | +4 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure S | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | OpenTheory.PACBayes.prodDist ℓ f ≠ 0 | +2 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [a254a1] | +6 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | ∀ (θ : α), 0 ≤ f θ ∧ ∑ θ, f θ = 1 | +3 | `yes` |
| `ctx_setting_iid` | ⊤ (empty assumptions) | Nonempty α | +4 | `yes` |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [cdcdf9] | +10 | `non-tree` |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 | NeZero k ∧ NeZero k_1 ∧ OpenTheory.RateGap.Cla… [175adb] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Nonneg s.loss… [f6cbea] | OpenTheory.Assumptions.Objective.Bounded01 s.l… [b48a43] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform s.po… [bf61ac] | OpenTheory.Assumptions.Population.Uniform s.po… [8a163d] | +2 | `non-tree` |
| `ctx_setting_iid` | k ≤ Fintype.card α | k ≤ Fintype.card α ∧ ProbabilityTheory.IsMarkovKernel κ | +2 | `yes` |
| `ctx_setting_iid` | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | v_Finset.Nonempty ∧ r_1 * r_2 + (↑v_Arch.param… [335dee] | +13 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Uniform s.po… [9b157f] | OpenTheory.Assumptions.Population.Uniform s.po… [8a163d] | +6 | `non-tree` |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [58da37] | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [1fc23e] | +5 | `yes` |
| `ctx_setting_iid` | r_1 ∈ Set.Icc 0 1 | r_1 ∈ Set.Icc 0 1 ∧ 0 < r | +5 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | k_1 ≤ k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ k ∧ 0 ≤ r_4 | +5 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | 0 ≤ r ∧ \|r_1\| ≤ r ∧ 1 ≤ k | +4 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | ∀ (z : α), \|ℓ x z - ℓ y z\| ≤ r ∧ 1 ≤ k | +2 | `yes` |
| `ctx_setting_iid` | 1 ≤ k | 2 ≤ k | +5 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Objective.ZeroOne s.loss | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [7ba512] | +10 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Objective.Bounded01 s.l… [b48a43] | +4 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0e7dc0] | +10 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a81926] | +13 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [47087e] | +11 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [d00fea] | +16 | `yes` |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure P | OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [3bc804] | +5 | `yes` |
| `ctx_setting_iid` | 0 < k ∧ 0 < k_1 ∧ 0 ≤ r | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | +7 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ OpenTheory.… [49d95d] | +5 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [8af05f] | +6 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 *… [b75afe] | +8 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | NeZero k ∧ 0 ≤ r | +3 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (i : Fin k) (j : Fin k_1), \|v_Matrix i j\|… [ce5089] | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (a b : ℝ), \|f a - f b\| ≤ r * \|a - b\| | +1 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [58da37] | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 < k ∧ 0 < k_1 ∧ 0 ≤ r | +5 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ r ≤ r_1 | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ \|r_1\| ≤ r ∧ 1 ≤ k | +6 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t ∧ 0 ≤ r | +4 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r | ‖v_Prod.1‖ ≤ r_1 ∧ 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2… [551b1d] | +4 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ 0 < r_1 | +3 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 < r | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | ‖x - y‖ ≤ r ∧ 0 ≤ r | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | 0 ≤ r ∧ ‖v_Parameters_1‖ ≤ r | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0aabbf] | +12 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [7ba512] | +9 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a1c275] | +2 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [fd86c8] | +15 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0e7dc0] | +9 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a81926] | +12 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [804eac] | +5 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [47087e] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [d00fea] | +15 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1bcd9c] | +7 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0aabbf] | +11 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [cdcdf9] | +12 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +6 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | NeZero k ∧ k_1 ≤ k_2 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +5 | `non-tree` |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [1fc23e] | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [2a053c] | +5 | `yes` |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t ∧ 0 ≤ r | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f… [a1ff06] | +7 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.IsRademacherVec f | OpenTheory.IsRademacherSignVec f | +3 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [7ba512] | +10 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8d3a92] | +13 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [fd86c8] | +16 | `non-tree` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.FiniteClass s.model | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a81926] | +13 | `non-tree` |
| `ctx_setting_iid` | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +3 | `non-tree` |
| `ctx_setting_iid` | k_2 ≤ k_3 | k_4 * OpenTheory.BinomialTail.tailNumerator k… [5b7e27] | +4 | `yes` |
| `ctx_setting_iid` | ∀ (h : β) (z : α), ℓ h z ∈ Set.Icc 0 1 | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [43eb4d] | +8 | `non-tree` |
| `ctx_setting_iid` | ∀ (i : Fin k), OpenTheory.PACBayes.IsDist (ℓ i) | ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i v ∧ ∀ (… [8d8ea1] | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | k ≤ k_1 ∧ 0 ≤ r ∧ 0 < r_1 | +2 | `yes` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | v_Finset.Nonempty ∧ r_1 * r_2 + (↑v_Arch.param… [335dee] | +25 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | +9 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [d00fea] | +13 | `non-tree` |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 | ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β), \|ℓ h z - ℓ g z\|… [f0c45d] | +3 | `yes` |
| `ctx_setting_iid` | 0 < r | r_1 ∈ Set.Icc 0 1 ∧ 0 < r | +4 | `non-tree` |
| `ctx_setting_iid` | 0 < r | r_2 ∈ Set.Icc 0 1 ∧ OpenTheory.PACBayes.catoni… [7c584a] | +7 | `yes` |
| `ctx_setting_iid` | 0 < r | 0 < r ∧ 1 ≤ n | +2 | `yes` |
| `ctx_setting_iid` | 0 < r | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | +13 | `non-tree` |
| `ctx_setting_iid` | 0 < r | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | +10 | `non-tree` |
| `ctx_setting_iid` | 0 < r | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [11ec3e] | +16 | `non-tree` |
| `ctx_setting_iid` | 0 < r | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [d00fea] | +14 | `non-tree` |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [2a053c] | ∀ (s : StatLean.StatisticalLearning.Sample β n… [81f661] | +2 | `yes` |
| `ctx_setting_iid` | 2 ≤ k | 5 ≤ k | +1 | `yes` |
| `ctx_setting_iid` | 2 ≤ k | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | +8 | `non-tree` |
| `ctx_setting_iid` | 2 ≤ k | Nat.Prime k | +1 | `yes` |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0aabbf] | OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8d3a92] | +1 | `non-tree` |
| `ctx_setting_iid` | Nonempty α | Nonempty α ∧ OpenTheory.Assumptions.Task.Deter… [b64eed] | +1 | `yes` |
| `ctx_setting_iid` | Nonempty α | v_Chain.IgnoresPast ∧ v_Chain.IdenticalSteps ∧… [e4d40e] | +4 | `yes` |
| `ctx_setting_iid` | Nonempty α | OpenTheory.Assumptions.Population.Uniform μ ∧ Nonempty α | +3 | `non-tree` |
| `ctx_setting_iid` | Nonempty α | Nonempty α ∧ 0 < k | +4 | `non-tree` |
| `ctx_setting_iid` | Nonempty α | OpenTheory.Assumptions.Population.Uniform s.po… [bf61ac] | +2 | `non-tree` |
| `ctx_setting_iid` | Nonempty α | OpenTheory.Assumptions.Architecture.Temperatur… [affa58] | +4 | `yes` |
| `ctx_setting_iid` | Nonempty α | OpenTheory.Assumptions.Architecture.Greedy f ∧… [8fe712] | +2 | `yes` |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 | OpenTheory.Assumptions.Holds v_Region_1 f ∧ v_… [683cbc] | +3 | `yes` |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 | OpenTheory.Pillars.Universal v_Region_1 f r ∧… [fe4618] | +2 | `yes` |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 | OpenTheory.Generative.NativeRegionInconsistent… [757577] | +2 | `yes` |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 | OpenTheory.Pillars.Identifiable v_Region_1 f ∧… [fbfcd3] | +2 | `yes` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure v_AdaptiveP… [54c48f] | ∀ (u : γ), v_AdaptiveProtocol.initData u = P ∧… [7ff2d4] | +8 | `yes` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure v_AdaptiveP… [54c48f] | MeasureTheory.IsProbabilityMeasure P ∧ Measure… [247d36] | +7 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | Nonempty β | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.Bootstrap f S | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ProbabilityTheory.IsMarkovKernel (v_AdaptivePr… [7e3ce2] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | f ∈ E | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | v_Region ⊆ v_Region_1 | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ t ∈ E, Measurable t ∧ ∀ t ∈ E, ∀ (x : α), t… [f9aaa7] | +4 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure v_AdaptiveP… [54c48f] | +4 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | k ≤ Fintype.card Bool | +11 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | Nonempty α | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [24752f] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Dirac x μ | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.ImportanceWeighted P Q S | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure S | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure P ∧ OpenTheory.A… [47fa39] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ (s : OpenTheory.Assumptions.Setting α β γ α_… [edcdbe] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ (g_1 : α → ↑unitInterval → β), f g_1 → g g_1… [1f3d2e] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | v_Chain.IgnoresPast | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Population.Probability… [30209f] | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Holds v_Region f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.ResidualMLP k k_1 f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasurableSet E | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | s.empRisk f x ≤ s.empRisk f y + r_1 ∧ s.risk x… [89fb22] | +5 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.RandomSize.IsStoppingTime f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.TorchMLP f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure P | +5 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.SelectionBiased P f S | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Holds (g x) f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ MeasureTh… [9d9430] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic κ g… [1de7d5] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.GroupLaw f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic κ_1… [e47eb8] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [218a9d] | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | NeZero p | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.Deterministic s.task f | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsFiniteMeasure μ ∧ f ∈ v_TestClass.tests | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Holds v_Region g | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | E ⊆ E_1 | +3 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | ∀ (t : ℕ) (d : α), Measurable (v_Algorithm.ste… [ccf83c] | +4 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Task.FourierSparse k f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | Measurable f | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | MeasureTheory.IsProbabilityMeasure s.sampling | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Architecture.ModelIsHom… [46b65c] | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | OpenTheory.Assumptions.Sampling.CovariateShift μ κ S | +2 | `yes` |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | s.sampling = s_1.sampling | +2 | `yes` |
| `ctx_setting_wellposed` | Nonempty α | v_Chain.IgnoresPast ∧ Nonempty α | +3 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.ta… [b3ed8d] | OpenTheory.Generative.WellPosedSetting s ∧ Ope… [af736d] | +12 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [fb5546] | OpenTheory.Generative.WellPosedSetting s | +10 | `yes` |
| `ctx_setting_wellposed` | v_Chain.IgnoresPast | v_Chain.IgnoresPast ∧ Nonempty α | +3 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic κ f | OpenTheory.Assumptions.Task.FactorsThrough f g… [44bfc2] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [30209f] | OpenTheory.Assumptions.Population.Probability… [fb5546] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [46166b] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [aae76f] | +3 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [91fa2f] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds (v_Region ∩ v_Reg… [cbb92f] | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds (v_Region \ v_Reg… [3c0526] | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [65a79d] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [aae76f] | OpenTheory.Assumptions.Holds v_Region f ∧ ∀ (s… [857722] | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [aae76f] | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [1727be] | +1 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.TorchMLP f | OpenTheory.Assumptions.Architecture.GrammarMLP… [529161] | +3 | `yes` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P | ∀ (u : γ), v_AdaptiveProtocol.initData u = P ∧… [7ff2d4] | +7 | `non-tree` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P | MeasureTheory.IsProbabilityMeasure P ∧ Measure… [247d36] | +6 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.task f | OpenTheory.Assumptions.Task.Deterministic s.ta… [b3ed8d] | +2 | `yes` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds (v_Region \ v_Reg… [3c0526] | OpenTheory.Assumptions.Holds v_Region_1 f ∧ v_… [683cbc] | +2 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region g | OpenTheory.Assumptions.Holds v_Region f ∧ Open… [aae76f] | +3 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting s ∧ Ope… [af736d] | OpenTheory.Generative.WellPosedSetting s ∧ Ope… [c08c8a] | +1 | `yes` |
| `ctx_setting_wellposed` | Measurable f | OpenTheory.Assumptions.Task.Deterministic κ f | +2 | `yes` |
| `ctx_setting_wellposed` | Measurable f | Measurable f ∧ ∀ (x_2 : α), κ x_2 = MeasureThe… [6f8236] | +2 | `yes` |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure s.sampling | OpenTheory.Generative.WellPosedSetting s | +12 | `non-tree` |
| `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting s | OpenTheory.Generative.WellPosedSetting s ∧ Ope… [af736d] | +3 | `non-tree` |
| `ctx_setting_wellposed` | s.sampling = s_1.sampling | s ∈ v_Region ∧ ∀ A ∈ E, MeasureTheory.IsProbab… [e2772e] | +6 | `yes` |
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
| `ctx_training_dynamics` | r_1 ≠ 0 | r_1 ≠ 0 ∧ r ≠ 0 | +5 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [cd1c3f] | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [2efc8f] | +3 | `yes` |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [136dfd] | ∀ (z : γ), ∀ h ∈ v_Finset, v_ContinuousLinearM… [cb02a9] | +2 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true | ∀ (i : Fin k), ‖f i‖ ≤ r ∧ ∃ i, v_Tensor_2.get… [49c8a8] | +4 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true | (OpenTheory.Attention.rowWeights v_Tensor_1 v_… [459d0a] | +3 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [e709a3] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [28044c] | +21 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [7d8283] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [cc95f3] | +7 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [10174a] | +33 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPBatchTraj… [464cbe] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | MeasureTheory.Integrable (fun z => ‖OpenTheory… [26d8b0] | +36 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [f7ada5] | +35 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [d937c3] | +33 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41e60f] | +28 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [e532d2] | +35 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [8d6a99] | +26 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [6cfa4b] | +18 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | MeasureTheory.Integrable (fun z => ‖OpenTheory… [994ae5] | +36 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d7df54] | +12 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [09486d] | +13 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheory.MLPFix… [1ef3bf] | +8 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [f780b0] | +35 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [9ef663] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [2f1787] | +8 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [d9b46b] | +18 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧ ‖OpenThe… [b94caa] | +10 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [acc4cc] | +31 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [8d6a99] | +22 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [6cfa4b] | +14 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [09486d] | +9 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [f3c418] | +16 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ ∀ (i : Fin k), 0 < f i | 0 < r ∧ ∀ (i : Fin k), 0 < f i ∧ ∀ (i : Fin k), f i ≤ r | +3 | `yes` |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < f i | 0 < r ∧ ∀ (i : Fin k), 0 < f i | +4 | `yes` |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < f i | v_Parameters.ofLp v_Fin ≠ 0 ∧ f v_Fin < r ∧ ∀… [79d623] | +5 | `yes` |
| `ctx_training_dynamics` | ∀ t < k_1, (OpenTheory.DeepResidualScaling.bra… [25b81b] | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [2efc8f] | +8 | `non-tree` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [d8b5d7] | +21 | `yes` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [dc459e] | +5 | `yes` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.IsOrthoProjector… [86b387] | +6 | `yes` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [c843c9] | +20 | `yes` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [95cbb7] | +23 | `yes` |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [296356] | +20 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [249e7d] | +14 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ \|1 - r_1 * (OpenTheory.MLPCompariso… [bfb4bd] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 2 * r_1 * (f x - r) ≤ ‖y‖ ^ 2 ∧ f (x… [054081] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 < r ∧ r < r_1 | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < k ∧ 0 < r_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 < r_1 ∧ r_3 < r_4 | +20 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [cd547d] | +17 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | +18 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [0b703b] | +12 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [27c8b0] | +18 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_2 * ↑(OpenTheory… [efff06] | +18 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 | 0 < k ∧ 0 < r_2 ∧ 0 < r_3 ∧ (r ^ 2 + r_1 ^ 2)… [86e39b] | +8 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [9d2a18] | +6 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ v_Tensor_1.getScalar v_Fin =… [8cb224] | +5 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ f v_Fin_1 = true ∧ ∀… [e043c5] | +5 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [7cb976] | +8 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ v_Tensor.getScalar v… [5ab37c] | +6 | `yes` |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin | v_Fin_1 ≠ v_Fin ∧ f_2 v_Fin_1 = true ∧ 0 ≤ r ∧… [c28f01] | +6 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | r_1 ≠ 0 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (h : Fin k) (i : Fin k_1), ‖f_3 h i - f_4 h… [3bec47] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [61dbd7] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [4312a9] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ t < k_1, ‖g (t + 1) - f (g t)‖ ≤ r ∧ ∀ (a b… [8b65fb] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [136dfd] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ i, v_Tensor_2.getScalar i = true | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_2 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_ActivationFunction.σ 0 ≠ 0 ∧ ∀ (i : Fin k_1)… [44582d] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ m net_sig, net_sig.act = v_ActivationFunctio… [b58f95] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k), 0 < f i | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | k_1 ≤ k | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [cd0d98] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k_1), (g v_Fin).getScalar i = false | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ t < k_1, (OpenTheory.DeepResidualScaling.bra… [25b81b] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ‖v_Parameters_1‖ ≤ r | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | OpenTheory.IsOrthoProjector v_Matrix_1 | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ i, (g v_Fin).getScalar i = true ∧ ∀ (i : Fin… [9fa50b] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < r_2 | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finsetᶜ, 0 ≤ g h | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i j : Fin k_1), ∑ l, ℓ i l * OpenTheory.coo… [a54dba] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_Fin_1 ≠ v_Fin | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | (OpenTheory.DeepResidualScaling.branchOutput v… [42f855] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ 0 ≤ r_4 | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2 h i‖ ≤… [bf399c] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k), ‖f i‖ ≤ r | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (a b : ℝ), \|f a - f b\| ≤ \|a - b\| ∧ ∀ t <… [1c9f0c] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finset, v_ContinuousLinearMap (OpenThe… [1db93d] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [a4c8bd] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k_1), v_Dataset i ∈ OpenTheory.Trai… [f1bfa0] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k_1) (y : α), ‖f v_Parameters t y -… [fd870b] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ i, v_Tensor_1.getScalar i = true | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [30c58c] | +7 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_2 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k), 0 < g i | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [231b32] | +8 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_TwoLayerNet.act.σ 0 = 0 | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [611d64] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.initialOu… [3d7490] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [cd5cb4] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (a b : ℝ), \|v_TwoLayerNet.act.σ a - v_TwoLa… [7cf31e] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ r_5 ≤ r_6 ∧ 0 ≤ r_4 | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | r ≠ 0 | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [2b9499] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | NeZero k | +15 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [83abeb] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | Continuous f | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [0431cc] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∃ i, (g v_Fin).getScalar i = true ∧ ∀ (i : Fin… [18e887] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < r_1 | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ g t ∧ 0 < OpenTheory.Precon… [965d92] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2 x h i‖… [ee033c] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [5b242f] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), LipschitzWith (f_2 t) (f t) ∧ ∀… [fcffcd] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (h : Fin k), ∃ i, (g h).getScalar i = true ∧… [c9761f] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (i : Fin k_2), \|v_TwoLayerNet.forward (v_Sa… [440269] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_TwoLayerNet.act = v_ActivationFunction ∧ ∀ (… [3b7392] | +4 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_Population.law (OpenTheory.TrainedRidge.boun… [0e0599] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | ∀ (t : Fin k), 0 ≤ f t ∧ ∀ (t : Fin k), 0 ≤ f_… [d0836b] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | MeasureTheory.AEStronglyMeasurable (fun z => ‖… [4d23e1] | +3 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [4b4012] | +5 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | f (OpenTheory.PreconditionedDescent.preconditi… [f09884] | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | v_Tensor_1.getScalar v_Fin = true | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 < r | +2 | `yes` |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [6437aa] | +5 | `yes` |
| `ctx_training_dynamics` | (OpenTheory.DeepResidualScaling.branchOutput v… [42f855] | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [d18ebb] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2), \|v_ConvNe… [7679d2] | +19 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [cc95f3] | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | r < 1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ t < k_1, ‖g (t + 1… [722fe2] | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [0b703b] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 ∧ 0 ≤ r_1 | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1), \|v_TwoLa… [bfee1a] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [7cb976] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [2f1787] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [4afd2c] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * ‖OpenTheory.ML… [20c5e9] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_4 | r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [f070f1] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [f7ada5] | +33 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_4 | 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_2 ∧… [4f9245] | +22 | `yes` |
| `ctx_training_dynamics` | ∀ (i : Fin k), ‖f i‖ ≤ r | ∀ (i : Fin k), ‖f i‖ ≤ r ∧ ∃ i, v_Tensor_2.get… [49c8a8] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [249e7d] | +13 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [cae64f] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [8d6a99] | +23 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [4a8fd8] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [27c8b0] | +17 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [10914a] | +5 | `yes` |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e59d86] | 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [243b7f] | +3 | `yes` |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e59d86] | v_Fin_1 ≠ v_Fin ∧ v_Tensor_1.getScalar v_Fin =… [8cb224] | +3 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [28044c] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [4507e6] | +4 | `yes` |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [833746] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [ec6998] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [7d8283] | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [f63ea3] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [7d8283] | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [2fdd81] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [537652] | +19 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [cd1c3f] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [9d2a18] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [b5e761] | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k ∧ 0 ≤ r | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [da0fb3] | +9 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ f v_Fin_1 = true ∧ ∀… [e043c5] | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧ ‖OpenThe… [3bb250] | +9 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPBatchTraj… [464cbe] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [4eac02] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [dc459e] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [80053f] | +11 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.σ… [feb796] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv f a - deriv f b\|… [526d63] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ 0 < r_1 | +12 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [294f9c] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (t : ℕ) (j : Fin k), (g x)… [bd12e6] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | 0 ≤ r ∧ v_Tensor.getScalar v_Fin = true ∧ ∀ (j… [5161ff] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ v_Tensor.getScalar v… [5ab37c] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r | v_Fin_1 ≠ v_Fin ∧ f_2 v_Fin_1 = true ∧ 0 ≤ r ∧… [c28f01] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [844254] | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [28044c] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [844254] | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [f7ada5] | +33 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [844254] | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [2d2774] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [844254] | 0 < k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i : Fin k_1),… [822861] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [844254] | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [e1d6f1] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [844254] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [bb1522] | +12 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [a4c8bd] | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [fee774] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [723bd2] | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [cd547d] | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧ ‖OpenThe… [3bb250] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [34a905] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧ ‖OpenThe… [3bb250] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [d71ebf] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [cae64f] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [cb6951] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPBatchTraj… [464cbe] | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * ‖OpenTheory.ML… [20c5e9] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [6cfa4b] | +12 | `non-tree` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true | ∃ i, v_Tensor_1.getScalar i = true ∧ (OpenTheo… [3621e7] | +2 | `yes` |
| `ctx_training_dynamics` | f (OpenTheory.PreconditionedDescent.preconditi… [b4b87a] | 2 * r_1 * (f v_Parameters - r) ≤ ∑ i, v_Parame… [14a6dc] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ r < r_1 | 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [293630] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [537652] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [844254] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [da0fb3] | +9 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧ ‖OpenThe… [3bb250] | +9 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_2 ∧ 0 < r_1 | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_2 ∧ (OpenTheory.Attention.rowWeights v_T… [4ab362] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [80053f] | +11 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d7df54] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_3 ∧ r ≤ r_1 ∧ 0 ≤ r_2 | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [6d483f] | +8 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheory.MLPFix… [1ef3bf] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 < k_1 ∧ MeasureTheory.Integrable (fun z => ‖… [72df5b] | +11 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧ ‖OpenThe… [b94caa] | +10 | `non-tree` |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖OpenTheory… [26d8b0] | MeasureTheory.Integrable (fun z => ‖OpenTheory… [134591] | +2 | `yes` |
| `ctx_training_dynamics` | LipschitzWith c f | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_3 h i‖ ≤… [cc8eec] | +3 | `yes` |
| `ctx_training_dynamics` | LipschitzWith c f | LipschitzWith c f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [fac476] | +3 | `yes` |
| `ctx_training_dynamics` | LipschitzWith c f | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [c7923e] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [52cfb8] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 + r * v_S… [59f0f2] | +17 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [10174a] | +29 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | MeasureTheory.Integrable (fun z => ‖OpenTheory… [26d8b0] | +32 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [f7ada5] | +31 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1… [7b2fdf] | +28 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [d937c3] | +29 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41e60f] | +24 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [2105ed] | +28 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [d8b5d7] | +20 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | MeasureTheory.Integrable (fun z => ‖OpenTheory… [994ae5] | +32 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_2 ∧… [4f9245] | +20 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [c843c9] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [95cbb7] | +22 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [da4392] | +15 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [296356] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 | r ≤ 2 / r_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 | +13 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1… [7b2fdf] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [f780b0] | +3 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ NeZero k… [1b44a3] | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [acc4cc] | +4 | `non-tree` |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < g i | f (OpenTheory.PreconditionedDescent.preconditi… [b4b87a] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [7fff61] | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [7dd854] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ (1 + r * r_1) ^ (2… [400b1d] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | 0 < r_2 ∧ 0 < k_1 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 < r… [68114a] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.initialOu… [3d7490] | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [7d8283] | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.initialOu… [3d7490] | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [2f1787] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [2105ed] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [e532d2] | +3 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [501a9a] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6afdb7] | +2 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true ∧ (OpenTheo… [3621e7] | ∃ i, v_Tensor_1.getScalar i = true ∧ ∀ (j : Fi… [3b435c] | +2 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true ∧ (OpenTheo… [3621e7] | 0 ≤ r_1 ∧ ∃ i, v_Tensor_1.getScalar i = true ∧… [c7ee4e] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [acc4cc] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [501a9a] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [cb6951] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [723bd2] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [c720ae] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [7fff61] | +5 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2),… [d00589] | +19 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [b22909] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [bd5b8a] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2 * r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +4 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ r_3 ≤ r_4 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [bb1522] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ OpenTheory.RidgeRisk.LabelNoise μ r_2 | 0 < r ∧ 0 < r_1 ∧ MeasureTheory.IsProbabilityM… [a088fd] | +2 | `yes` |
| `ctx_training_dynamics` | r ≠ 0 | r_1 ≠ 0 ∧ r ≠ 0 | +3 | `non-tree` |
| `ctx_training_dynamics` | r ≠ 0 | r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [839366] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [6cfa4b] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [55df90] | +2 | `yes` |
| `ctx_training_dynamics` | NeZero k | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2), \|v_ConvNe… [7679d2] | +8 | `non-tree` |
| `ctx_training_dynamics` | NeZero k | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ NeZero k… [1b44a3] | +18 | `yes` |
| `ctx_training_dynamics` | NeZero k | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2),… [d00589] | +13 | `non-tree` |
| `ctx_training_dynamics` | NeZero k | NeZero k ∧ Function.Injective f | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [524623] | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [9361ab] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [524623] | 0 < k_1 ∧ MeasureTheory.Integrable (fun z => ‖… [72df5b] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [089aa1] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [10174a] | +16 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [089aa1] | MeasureTheory.Integrable (fun z => ‖OpenTheory… [26d8b0] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [089aa1] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1… [7b2fdf] | +15 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [089aa1] | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [d937c3] | +16 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [089aa1] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [2105ed] | +15 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [089aa1] | MeasureTheory.Integrable (fun z => ‖OpenTheory… [994ae5] | +19 | `non-tree` |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖OpenTheory… [994ae5] | MeasureTheory.Integrable (fun z => ‖OpenTheory… [20c95a] | +2 | `yes` |
| `ctx_training_dynamics` | (OpenTheory.Attention.rowWeights v_Tensor_1 v_… [459d0a] | 0 ≤ r_2 ∧ (OpenTheory.Attention.rowWeights v_T… [4ab362] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 ∧ 0 ≤ r_1 | +3 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.σ… [feb796] | 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [4afd2c] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [b22909] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [510a18] | +2 | `yes` |
| `ctx_training_dynamics` | Continuous f | LipschitzWith c f | +1 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [10914a] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [6ab544] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [fee774] | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [d18ebb] | +3 | `non-tree` |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [09486d] | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [8fcc10] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 < r_1 ∧ OpenTheory.KernelRidge.kerne… [7e4518] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41e60f] | +16 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [d8b5d7] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [c843c9] | +11 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [da4392] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [296356] | +11 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 | r ≤ 2 / r_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 | +5 | `non-tree` |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [0431cc] | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [249e7d] | +16 | `non-tree` |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [0431cc] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [723bd2] | +14 | `non-tree` |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [0431cc] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [4a8fd8] | +9 | `non-tree` |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [0431cc] | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [27c8b0] | +20 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_1 | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [f0985d] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [7f6125] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r_1 | 0 ≤ r_2 ∧ 0 < r_1 | +3 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_1 | 0 ≤ r ∧ 0 < r_1 | +11 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_1 | 0 < k ∧ 0 < r_2 ∧ 0 < r_3 ∧ (r ^ 2 + r_1 ^ 2)… [86e39b] | +9 | `non-tree` |
| `ctx_training_dynamics` | 0 < r_1 | 0 < r ∧ 0 < r_1 | +13 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2 * r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ ‖v_Parameters_1‖ ≤ 2 * r ∧ 0 ≤ r ∧ ‖… [9fb973] | +7 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [7dd854] | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [5a10dd] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [28044c] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ NeZero k… [1b44a3] | +20 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [8d6a99] | +15 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 :… [b508f4] | +6 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [7dd854] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ ‖v_Parameters_1‖ ≤ 2 * r ∧ 0 ≤ r ∧ ‖… [9fb973] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [19d002] | +5 | `yes` |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [e709a3] | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [807ee9] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [f3c418] | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [833746] | +5 | `yes` |
| `ctx_training_dynamics` | v_Population.law (OpenTheory.TrainedRidge.boun… [0e0599] | 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [0b703b] | +14 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [c720ae] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [28044c] | +19 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [7fff61] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1), \|v_TwoLa… [bfee1a] | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 :… [b508f4] | +15 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [b22909] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [bd5b8a] | +11 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [bb1522] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [19d002] | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [f3c418] | +4 | `non-tree` |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true | v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e59d86] | +2 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ v_Tensor.getScalar v_Fin = true ∧ ∀ (j… [5161ff] | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (j : Fin k), v_Tensor.getS… [ee8ad1] | +3 | `yes` |
| `ctx_training_dynamics` | 0 ≤ r ∧ v_Tensor.getScalar v_Fin = true ∧ ∀ (j… [5161ff] | 0 < r_4 ∧ 0 < ↑k - 1 ∧ 0 ≤ r ∧ 0 < r_3 ∧ ∀ (j… [891724] | +6 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 < r ∧ ∀ (i : Fin k), 0 < f i | +5 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [f070f1] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [8fcc10] | +16 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [7d8283] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < r_2 ∧ 0 < r ∧ r < r_1 | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [524623] | +5 | `yes` |
| `ctx_training_dynamics` | 0 < r | 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [6d483f] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheory.MLPFix… [1ef3bf] | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [9ef663] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.IsOrthoProjector… [86b387] | +9 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧ ‖OpenThe… [b94caa] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 < r | 0 < r ∧ 0 < r_1 | +14 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 < r_1 ∧ OpenTheory.KernelRidge.kerne… [8c57be] | +2 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 + r * v_S… [59f0f2] | +7 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k ∧ 0 < r_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 < r_1 ∧ r_3 < r_4 | +8 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [f7ada5] | +21 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 < r_1 ∧ OpenTheory.RidgeRisk.LabelNoise μ r_2 | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [089aa1] | +3 | `yes` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_2 ∧… [4f9245] | +10 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_2 * ↑(OpenTheory… [efff06] | +6 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [95cbb7] | +12 | `non-tree` |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 | 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [d9b46b] | +4 | `non-tree` |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [d71ebf] | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [f626dc] | +3 | `yes` |
