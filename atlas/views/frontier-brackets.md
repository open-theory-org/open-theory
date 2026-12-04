# OpenTheory Frontier Compression & `[L_R, U_R]` Sharp-Rate Brackets

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

## Substantive Frontier Summary (Audit Toggle: OFF)

- **Frontiers Source:** `lean-graph` · **Frontier Grid Source:** `lean-graph` · **Brackets Source:** `lean-graph`
- **Top-Down Per-Proposition Frontiers:** 1514 targets (`true_ceiling`=1545, collapsed `inherited_true`=67287, `false_floor`=13, `open_frontier`=2)
- **Multi-Polarity `(Region × Claim Template)` Grid:** 2837 cells (`covered-proved`=832, `inherited-proved`=1988, `covered-disproved`=5, `inherited-disproved`=2, `covered-mixed`=10, `open-frontier`=0)
- **`[L_R, U_R]` Sharp Brackets:** 905 cells (`sealed`=0, `open-gap`=6, `upper-only`=865, `lower-only`=34, `open`=0)
- **Boundary Matrix Rows (Frontier-Compressed):** 1249 boundary/bracket rows (`35518` pure `inherited-ceiling` interior rows losslessly collapsed)
- **Collapsed Audit Items (`tier1-logical` & vacuity checks):** 43 *(see `audit-view.md` for full Audit Toggle view)*

## Nested Region × Mechanical Lean Target Observable Matrix

| Context | Nested Region | Mechanical Observable | Inherited Ceiling | `[L_R, U_R]` Sharp Bracket | Open Frontier | Bridge |
|---|---|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | Continuous f ∧ OpensMeasurableSpace α ∧ BorelSpace β | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [72834a] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.AdaptContext.adaptedModel` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.ennClassRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ E ⊆ E_1 | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [323905] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [323905] | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ctx.adaptLaw = ctx.pretrainSetting.law | `OpenTheory.Generative.AdaptContext.adaptEnnRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [9bf7e9] | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [cc289a] | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | r + r_2 ≠ 0 ∧ r_1 + r_2 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | r + r_2 ≠ 0 ∧ r_1 + r_2 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.minRidgeObj` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | r + r_2 ≠ 0 ∧ r_1 + r_2 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | 0 < r_2 ∧ r + r_2 ≤ r_1 ∧ 0 ≤ r ∧ 0 < r_3 | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [9ad868] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | 0 < r_2 ∧ r * r_4 ^ 2 < r_2 * r_3 ^ 2 ∧ 0 ≤ r… [84fc67] | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [c84494] | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [279a80] | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_1 | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ∃ i₀, v_TwoLayerNet.W₂ 0 i₀ ≠ 0 ∧ deriv v_TwoL… [eaeb6e] | `OpenTheory.MLPComparison.kernel` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | Continuous f ∧ OpensMeasurableSpace α ∧ BorelSpace β | `AEMeasurable` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | 0 < r_2 ∧ 0 ≤ r ∧ r < r_1 ∧ r_3 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | 0 < r_2 ∧ 0 ≤ r ∧ r < r_1 ∧ r_3 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.minRidgeObj` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [9856d3] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [d487e0] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [75d193] | `OpenTheory.FeatureStep.inputEnergy` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [6b49a3] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [523427] | `AEMeasurable` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | 0 < r_1 | `OpenTheory.Ridge.objective` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∑ w, g w = 1 ∧ ∑ w, g w * f_2 w ^ 2 = r_2 ^ 2… [bb5ef7] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (1 + r * v_SpectralGap.leading) ^ (2 * k) * r_… [f30b00] | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_full` | ⊤ (empty assumptions) | `pred:CostLeXZ` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_full` | ⊤ (empty assumptions) | `pred:LipschitzXY` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_full` | ⊤ (empty assumptions) | `pred:LipschitzXZ` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_full` | ⊤ (empty assumptions) | `pred:ProbLeX` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ CostLeYZ(g, B₂) | `pred:CostLeXZ` | `false-floor` | — | — | `white-box-checkable` (white-box) |
| `ctx_full` | ↳ ↳ CostLeYZ(g, B₂) ∧ CostLeXY(f, B₁) | `pred:CostLeXZ` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_full` | ↳ ProbLeX(E₂, δ₂) | `pred:ProbLeX` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ProbLeX(E₁, δ₁) ∧ ProbLeX(E₂, δ₂) | `pred:ProbLeX` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ContinuousXZ(compXYZ(g, f)) | `pred:MeasurableXZ` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `pred:ContinuousXZ` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:LipschitzXZ` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ MeasurableXY(f) | `pred:ContinuousXY` | `open-frontier` | `open` | 1 open (ContinuousXY(f)) | `bridge-open` (samples) |
| `ctx_full` | ↳ MeasurableXY(f) | `pred:LipschitzXY` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ MeasurableXY(f) | `pred:LipschitzXZ` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ContinuousXY(f) | `pred:LipschitzXY` | `false-floor` | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ContinuousXY(f) | `pred:LipschitzXZ` | `inherited-false` | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ContinuousXY(f) | `pred:MeasurableXY` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ ContinuousYZ(g) ∧ ContinuousXY(f) | `pred:ContinuousXZ` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:ContinuousXY` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:CostLeXY` | `open-frontier` | `open` | 1 open (CostLeXY(f, B₁)) | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:LipschitzXZ` | `false-floor` | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ CostLeXY(f, B₁) | `pred:CostLeXZ` | `false-floor` | — | — | `white-box-checkable` (white-box) |
| `ctx_full` | ↳ LipschitzYZ(L₂, g) | `pred:LipschitzXZ` | `false-floor` | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ProbLeX(E₁, δ₁) | `pred:ProbLeX` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Generative.MultiDistContext.groupEnnRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Generative.MultiDistContext.worstGroupEnnRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ k ≤ Fintype.card Bool | `MeasureTheory.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [7b6d3f] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasur… [3d5d66] | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ OpenTheory.Generative.WellPosedSetting s ∧ Mea… [461192] | `MeasureTheory.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nonempty β | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [84b8a1] | `Measurable` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ Nonempty γ ∧ Nonempty β | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ OpenTheory.Generative.WellPosedSetting s ∧ Ope… [b18524] | `OpenTheory.Probability.IsCoupling` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `AntitoneOn` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `Finset.filter` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=8) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `Inner.inner` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `MeasureTheory.Integrable` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `MeasureTheory.tvDist` | direct (2) | `lower-only` (L=4) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.binomCdf` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.count` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.cylinder` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.tailNumerator` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.DesignSampling.poolRate` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.IsCoupling` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.tvDist` | direct (3) | `lower-only` (L=23) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.wasserstein1` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.wasserstein2` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.wasserstein2Sq` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `bernsteinPolynomial` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ Function.Injective f | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [fa88ad] | `MeasureTheory.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [88211a] | `MeasureTheory.tvDist` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [99d87b] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [c28bf0] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ k ≤ k_1 | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 | `OpenTheory.BinomialTail.numErrors` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 | `Set.indicator` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Measurable (ℓ x) | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ OpenTheory.… [c53ef2] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ r < StatLea… [d73887] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ 0 < k_3 ∧ k_2 ≤ k_3 | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ Measurable (ℓ x) | `Measurable` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ r ∈ Set.Icc 0 1 | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ r ∈ Set.Icc 0 1 ∧ k_1 ≤ k_2 | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasurableSet E | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=4) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.BinomialTail.count` | direct (1) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.BinomialTail.cylinder` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [92d055] | `OpenTheory.Probability.tvDist` | direct (2) | `lower-only` (L=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 ∧… [ed0982] | `OpenTheory.BinomialTail.count` | direct (1) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure μ_1 | `MeasureTheory.tvDist` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | `MeasureTheory.etvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | `OpenTheory.Probability.tvDist` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ μ Set.univ = μ_1 Set.univ ∧ MeasureTheory.IsPr… [6c3c00] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | `MeasureTheory.etvDist` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | `OpenTheory.Probability.tvDist` | direct (3) | `lower-only` (L=5) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ ProbabilityT… [89253e] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ Measurable f… [4919b7] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ μ Set.univ = μ_1 Set.univ ∧ MeasureTheory.IsFi… [38d6cf] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasurableSet E ∧ MeasureTheory.IsFiniteMeasur… [663d56] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.BinomialTail.measureReal_mem_Icc` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ OpenTheory.Probability.IsCoupling μ μ_1 P ∧ Me… [67492f] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ OpenTheory.BinomialTail.count E v_Sample ≤ k ∧… [cb43c7] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | `OpenTheory.Probability.IsCoupling` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [9118b2] | `OpenTheory.Probability.tvDist` | direct (3) | `lower-only` (L=13) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ LipschitzWith c f ∧ ∀ (x : α), \|f x\| ≤ r ∧ M… [0f28fc] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [b54b2e] | `OpenTheory.Probability.tvDist` | direct (3) | `lower-only` (L=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [94b262] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [73544d] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [44f396] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (x_2 y : α), edist x_2 y ≤ e ∧ MeasureTheory… [4f4099] | `OpenTheory.Probability.wasserstein1` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (x_2 y : α), edist x_2 y ≤ e ∧ MeasureTheory… [4f4099] | `OpenTheory.Probability.wasserstein2Sq` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ Measurable fun p => edist p.1 p.2 ∧ MeasureThe… [0d6709] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (x : α), f x ≤ 1 ∧ ∀ (x : α), 0 ≤ f x ∧ Meas… [b2d62c] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun ω =>… [beba07] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [df7143] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ LipschitzWith c f ∧ OpenTheory.Probability.was… [5f089e] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Proba… [a1a500] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheory.IsPro… [23b55a] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (ω : α), e ≤ f ω + g ω ∧ MeasureTheory.IsPro… [81427d] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ OpenT… [31730a] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ OpenTheory.Probability.IsCoupling μ μ_1 P | `OpenTheory.Probability.IsCoupling` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ OpenTheory.Probability.IsCoupling μ μ_1 P | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ OpenTheory.Probability.IsCoupling μ μ_1 P | `OpenTheory.Probability.wasserstein2Sq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ NeZero k | `Finset.filter` | direct (2) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ NeZero k | `OpenTheory.DesignSampling.bad` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ NeZero k | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ NeZero k | `OpenTheory.DesignSampling.uniformPool` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ NeZero k ∧ ∀ (j : Fin k_3), 0 ≤ g j | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ NeZero k ∧ 0 ≤ r | `Finset.filter` | direct (1) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ NeZero k ∧ 0 ≤ r | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ Measurable f | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=3) | — | `bridge-open` (samples) |
| `ctx_instance_modularaddition` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Equivariant` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_instance_modularaddition` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.GroupLaw` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_instance_modularaddition` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Invariant` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_instance_modularaddition` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_instance_modularaddition` | ↳ NeZero p | `OpenTheory.Assumptions.Task.Deterministic` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_instance_modularaddition` | ↳ ↳ NeZero p ∧ OpenTheory.Assumptions.Population.Uniform P | `OpenTheory.Assumptions.Population.Probability` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_instance_parity` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Deterministic` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_instance_parity` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.FactorsThrough` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_instance_parity` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_instance_parity` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Junta` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `Continuous` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Architecture.ArchitectureExactly` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Architecture.ArchitectureExactlyPack` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Architecture.TorchMLP` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Architecture.UsesAttention` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.law` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Exact.Net.eval` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Generative.CoupledContext.swap` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Generative.PairedContext.left` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Generative.PairedContext.right` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Generative.SaddleContext.maximinVal` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Arch.apply` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Arch.numParams` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | direct (12) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Properties.affineMapAdd` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Properties.linearAffineMap` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Properties.matVecMulLinearMap` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Zoo.torchMlpParams` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Sound` | direct (2) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `Spec.matVecMulSpec` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Activation… [0dc0ca] | `OpenTheory.Assumptions.Architecture.ActivationsIn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Activation… [0dc0ca] | `OpenTheory.Assumptions.Architecture.UsesActivation` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_MLP.first.bias = 0 ∧ v_MLP.second.bias = 0 [e2a7b1] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ v_MLP.first.bias = 0 ∧ v_MLP.second.bias = 0 ∧ 0 < r | `OpenTheory.Torch.MLP.forward` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [cbc8f0] | `OpenTheory.Assumptions.Architecture.ActivationsAre` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [cbc8f0] | `OpenTheory.Assumptions.Architecture.DepthLE` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [cbc8f0] | `OpenTheory.Assumptions.Architecture.WidthLE` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.GatedMLP v… [1a164a] | `OpenTheory.Assumptions.Architecture.ActivationsAre` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Transforme… [abf608] | `OpenTheory.Assumptions.Architecture.ActivationsAre` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Transforme… [abf608] | `OpenTheory.Assumptions.Architecture.HeadsEq` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.DeepMLP v_… [9d7960] | `OpenTheory.Assumptions.Architecture.ActivationsAre` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ k_2 > 0 ∧ k > 0 ∧ OpenTheory.Assumptions.Archi… [64b17f] | `OpenTheory.Assumptions.Architecture.UsesAttention` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.SingleHead v_Arch f | `OpenTheory.Assumptions.Architecture.HeadsEq` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [dc4087] | `Measurable` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∃ decode, ∀ (θ : α), f θ = (OpenTheory.Grammar… [5af2a7] | `Continuous` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_List.length = k | `OpenTheory.Exact.InBox` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [a6f8c4] | `OpenTheory.Predicts` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.LSTM k k_1 k_2 f | `OpenTheory.Assumptions.Architecture.ActivationsInPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [d73839] | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∃ decode, ∀ (θ : α), f θ = (OpenTheory.Grammar… [f85a73] | `Continuous` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∀ (t : ℕ) (h : Fin t → α × β), ctx.learner t h = x | `OpenTheory.Generative.StreamContext.regret` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ k_1 > 0 ∧ k_3 > 0 ∧ OpenTheory.Assumptions.Arc… [b58b9f] | `OpenTheory.Assumptions.Architecture.CausalAttention` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [d78bbf] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | direct (2) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_LinearSpec.bias = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 ∧ v_Tensor_3 = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (2) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.HeadsEq k v_Arch f | `OpenTheory.Assumptions.Architecture.HeadsLE` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.HeadsEq k v_Arch f | `OpenTheory.Assumptions.Architecture.UsesAttention` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k), (f i).bias = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k), (f i).bias = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ ↳ v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k), (f i).b… [4b2c4e] | `OpenTheory.Grammar.Arch.apply` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ ∀ (i : Fin k), (f i).bias = 0 ∧ 0 < r | `OpenTheory.Grammar.Arch.apply` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.ResidualMLP k k_1 f | `OpenTheory.Assumptions.Architecture.HasResidual` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ k_1 > 0 ∧ OpenTheory.Assumptions.Architecture.… [bd8cf6] | `OpenTheory.Assumptions.Architecture.HeadsEqPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.CausalAtte… [8819ed] | `OpenTheory.Assumptions.Architecture.UsesAttentionPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∀ (θ : α), (g θ).second.bias = 0 ∧ ∀ (θ : α),… [002029] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Generative.GuardedSelectionBiased P f S | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∃ decode, ∀ (θ : α), f θ = (OpenTheory.Grammar… [120546] | `Continuous` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.CausalAtte… [1281ba] | `OpenTheory.Assumptions.Architecture.UsesAttention` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.coupledDatasets | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [efc118] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (2) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Activation… [c8900e] | `OpenTheory.Assumptions.Architecture.ActivationsInPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Activation… [c8900e] | `OpenTheory.Assumptions.Architecture.UsesActivationPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [962d84] | `OpenTheory.Assumptions.Architecture.ArchitectureIsPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Exact.InBox v_Box v_Tensor ∧ OpenTh… [298b22] | `OpenTheory.Predicts` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [1147a8] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∀ (θ : α), (g θ).first.bias = 0 ∧ ∀ (θ : α), f… [fd658c] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [63a507] | `OpenTheory.Exact.InBox` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.HeadsEqPac… [9fd40c] | `OpenTheory.Assumptions.Architecture.HeadsLEPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.HeadsEqPac… [9fd40c] | `OpenTheory.Assumptions.Architecture.UsesAttentionPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.GRU k k_1 k_2 f | `OpenTheory.Assumptions.Architecture.ActivationsInPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_MLP.first.bias = 0 ∧ v_MLP.second.bias = 0 [07a478] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.stream | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.RNN k k_1… [c8630d] | `OpenTheory.Assumptions.Architecture.ActivationsArePack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Assumptions.Architecture.RNN k k_1… [9a58af] | `OpenTheory.Assumptions.Architecture.Recurrent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∀ (θ : α), (f_2 θ).bias = 0 ∧ ∀ (θ : α), f θ =… [79d9a3] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.SingleHead… [56aee4] | `OpenTheory.Assumptions.Architecture.HeadsEqPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `Measurable` | direct (2) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `MeasureTheory.SMulInvariantMeasure` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Near` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.population` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Junta` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.TaskIn` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.taskDist` | direct (5) | `open-gap` (L=1, U=5) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.count` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Demo.card_params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Demo.pairLinear` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Demo.parity` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Invariance.orbitCount` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Invariance.plurality` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Junta.flipAt` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Junta.flipRej` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Lipschitz.lipschitzSet` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.LocalToGlobal` | direct (5) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.exampleLoss` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.exampleSetting` | direct (5) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.rej` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `ProbabilityTheory.uniformOn` | direct (2) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `ZMod.commRing` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∃ y, ∀ (y' : α), f y' ≤ f y | `OpenTheory.Bridge.Invariance.pick` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Setting.pointLoss` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [6690e7] | `OpenTheory.Bridge.Demo.FirstAccepts` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [30a03b] | `OpenTheory.Bridge.Demo.FirstAccepts` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [482fea] | `OpenTheory.Assumptions.Setting.risk` | direct (2) | `upper-only` (U=3) | — | `black-box-testable` (queries), `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [eaaa87] | `OpenTheory.Assumptions.taskDist` | direct (1) | `open-gap` (L=1, U=6) | — | `black-box-testable` (queries), `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5564f3] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [efabac] | `OpenTheory.Bridge.Accepts` | direct (2) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5b0ce1] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [6fb592] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [fba9a2] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (x_2 : α), x_2 + x_2 = 0 | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (x_2 : α), x_2 + x_2 = 0 | `OpenTheory.Bridge.LocalToGlobal` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (x_2 : α), x_2 + x_2 = 0 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ g ∈ E | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Deterministic s.ta… [43c4c7] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s_1.model = s.model ∧ ∀ (o : γ) (y : β), 0 ≤ s… [4bb6cb] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Deterministic s.ta… [efffe4] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (z : α × β), s.pointLoss x z = 0 ∨ s.pointLo… [d5393d] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.BinomialTail.binomCdf n k r ≤ r_2 ∧… [46e1b1] | `OpenTheory.Assumptions.Setting.empRisk` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (g : β), MeasurableSet (f g) | `Measurable` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Assumptions.taskDist` | direct (1) | `open-gap` (L=1, U=6) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1 ∧ Measur… [b8143e] | `MeasureTheory.Measure.prod` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ μ {ω₁ \| f ω₁ ∧ s ∉ OpenTheory.Assumptions.Nea… [9a594c] | `Inter.inter` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ (OpenTheory.Bridge.rej μ f g).toReal ≤ r - r_1… [700517] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.rej μ f g < e_1 → OpenTheory… [5c574b] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Assumptions.distToSet μ_1 g E ≤ e *… [a573b4] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.rej μ f g = 0 ∧ 0 ≤ r ∧ Meas… [d75397] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasure μ | `Measurable` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [6fffbf] | `OpenTheory.Bridge.Sampling.Accepts` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ℓ x ∈ v_Finset ∧ ∀ t ∈ v_Finset, Measurable t… [cb09c7] | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ MeasurableSet E ∧ 0 ≤ r ∧ MeasureTheory.IsProb… [dd7b58] | `OpenTheory.BinomialTail.count` | direct (2) | `upper-only` (U=4) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ r + r_1 ≤ (OpenTheory.Bridge.rej μ f g).toReal… [298d24] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [1ce3a7] | `OpenTheory.Bridge.Accepts` | direct (2) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal μ_1 μ f E e ∧… [ace6a9] | `OpenTheory.Bridge.Accepts` | direct (2) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [dcd08c] | `OpenTheory.Bridge.Sampling.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [dcd08c] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty β ∧ ProbabilityTheory.IsMarkovKernel κ | `Measurable` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ s.sampling E ≤ e ∧ ENNReal.ofReal \|(s.samplin… [aaa52b] | `OpenTheory.Assumptions.Setting.sampling` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (k : Fin k), ENNReal.ofReal (f_2 k + r) ≤ e_… [3f3f91] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f | `OpenTheory.Bridge.Junta.flipRej` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f | `OpenTheory.Bridge.flipCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f | `OpenTheory.Bridge.juntaCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.distToSet μ f E < e | `OpenTheory.Assumptions.taskDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [b2518f] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Invariant f g | `OpenTheory.Bridge.invarianceCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Lipschitz c f | `OpenTheory.Bridge.lipschitzCheck` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ g ∈ E, ∀ (hg : Measurable g), OpenTheory.Bri… [d0812d] | `OpenTheory.Bridge.RetaskBound` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasure S | `Measurable` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasure S | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasure S | `ProbabilityTheory.IsMarkovKernel` | direct (2) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.SFinite s.population ∧ OpenTheor… [7cee9e] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [481352] | `OpenTheory.Assumptions.TaskIn` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty γ ∧ Nonempty α ∧ Nonempty β ∧ Measure… [d33d78] | `Measurable` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p… [a705b7] | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | — | — | `black-box-testable` (queries), `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsFiniteMeasure μ | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [fdb22b] | `OpenTheory.Assumptions.ipmDist` | direct (4) | `upper-only` (U=5) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ f ∈ v_TestClass.tests ∧ MeasureTheory.IsFinite… [80d9dd] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [3bca6a] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ E.indicator 1 ∈ v_TestClass.tests ∧ Measurable… [646aae] | `OpenTheory.Assumptions.ipmDist` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ μ E ≤ e ∧ MeasureTheory.IsFiniteMeasure μ ∧ EN… [f049a2] | `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ v_TestClass.tests ⊆ v_TestClass_1.tests ∧ Meas… [c7cd84] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ t ∈ v_TestClass.tests, ∀ (x : α), \|t x\| ≤… [0db791] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ (fun x => 1) ∈ v_TestClass.tests ∧ MeasureTheo… [05caf6] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ e ≤ e_1 | `OpenTheory.Assumptions.Near` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ e ≤ e_1 | `OpenTheory.Assumptions.NearPopulation` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ e ≤ e_1 | `OpenTheory.Bridge.LocalToGlobal` | direct (2) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [80626d] | `OpenTheory.Assumptions.Holds` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Invariant (fun σ x… [6814db] | `OpenTheory.Bridge.symmetryCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (2) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [23d15a] | `OpenTheory.Assumptions.Architecture.DepthLE` | direct (1) | — | — | `black-box-testable` (queries), `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ s ∈ OpenTheory.Assumptions.Instances.Parity.re… [91021e] | `OpenTheory.Assumptions.Near` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ v_Finsetᶜ.Nonempty ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Assumptions.Holds` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Assumptions.Holds` | direct (3) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [5d558b] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Bridge.RiskRegular r_1 y ∧ ∀ g… [d7532f] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (f_1 : β → γ), ∃ g ∈ E, ↑{x \| f_1 x ≠ g x}.… [d01b39] | `OpenTheory.Bridge.LocalToGlobal` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty β ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [b375fb] | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | direct (1) | — | — | `black-box-testable` (queries), `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ Nonempty β ∧ MeasureTheory.IsFiniteMeasure P | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ v_TestClass.tests ⊆ v_TestClass_1.tests | `OpenTheory.Assumptions.NearPopulation` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.IsAddHom f | `OpenTheory.Assumptions.Architecture.Realizes` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.IsAddHom f | `OpenTheory.Bridge.Linearity.rej` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.IsAddHom f | `OpenTheory.Bridge.LinearityZMod.rej` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.IsAddHom f | `OpenTheory.Bridge.linearityCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Assumptions.Task.IsAddHom f ∧ NeZero p | `OpenTheory.Assumptions.Architecture.Realizes` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ NeZero p | `OpenTheory.Bridge.LinearityZMod.rej` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ NeZero p | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ NeZero p ∧ OpenTheory.Bridge.LinearityZMod.rej… [764b76] | `OpenTheory.Assumptions.Task.GroupLaw` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LinearityZMod.voteRate f v_P… [59cfa4] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [7c8412] | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ NeZero p ∧ 1 / 2 < OpenTheory.Bridge.Linearity… [eb1055] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (q : γ), f g q | `OpenTheory.Bridge.rej` | direct (1) | `upper-only` (U=4) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (q : γ), f g q ∧ 0 ≤ r | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ E ⊆ E_1 | `OpenTheory.Assumptions.Near` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ E ⊆ E_1 | `OpenTheory.Bridge.LocalToGlobal` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `Continuous` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `HSMul.hSMul` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `LipschitzWith` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `Measurable` | direct (3) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `OpenTheory.Assumptions.Setting.pointLoss` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `OpenTheory.Assumptions.Setting.population` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `OpenTheory.Assumptions.distToSet` | direct (2) | `upper-only` (U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `OpenTheory.Bridge.rej` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ f ∈ E ∧ Measurable f | `OpenTheory.Bridge.retask` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ Measura… [4cafd0] | `OpenTheory.Assumptions.Sampling.labelled` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ r_1 ∧ MeasureTheory.IsProbabilityMeasure S… [21bc6e] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [f61a97] | `MeasureTheory.Measure.bind` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | `OpenTheory.Assumptions.dataLaw` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (i : Fin n), (MeasureTheory.Measure.map (fun… [2e7f2b] | `MeasureTheory.Measure.bind` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Population.StdGaussian μ | `OpenTheory.Assumptions.Population.Gaussian` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ (decide (v_SubadditiveCost.costXY f ≤ k) && de… [9b141a] | `OpenTheory.Generative.SubadditiveCost.costXZ` | direct (1) | — | — | `black-box-testable` (queries), `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LinearityZMod.rej f < 1 / 6 | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [b0c98d] | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | direct (2) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | `Set.Nonempty` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s ∈ OpenTheory.Assumptions.Near e E ∧ E.Finite ∧ e ≠ ⊤ | `OpenTheory.Assumptions.Task.Deterministic` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [5706b4] | `Nonempty` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [05abad] | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej μ_1 f g < ENNReal.ofReal… [ba5e40] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `ConvexOn` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Function.Injective` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `LinearMap.IsSymmetric` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Measurable` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `MeasurableSingletonClass` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `MeasureTheory.IsProbabilityMeasure` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `MeasureTheory.Measure.map` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Module.finrank` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OfScientific.ofScientific` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.ActivationFunction.σ` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Architecture.FiniteClass` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.Bounded01` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.Nonneg` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.ZeroOne` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Population.Probability` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Sampling.Contaminated` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Sampling.IID` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.numErrors` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Checks.hornerState` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Checks.popTree` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Checks.popWord` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Dataset.empiricalRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.RepMixin.intervene` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.seqRolloutLaw` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.MLPBatchTrajectory.unflatten` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.PACBayes.IsDist` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.PACBayes.expect` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.PACBayes.kl` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.PACBayes.prodDist` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Pillars.Identifiable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Pillars.Universal` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.QuantizedMLP.centredPrior` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.QuantizedMLP.centredWeight` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.QuantizedMLP.classificationLoss` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.QuantizedMLP.log_twenty_le_three` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.QuantizedMLP.numerical_tail_le` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Ridge.grad` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Spec.Target` | direct (18) | `upper-only` (U=18) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.TrajectoryGeneralization.abs_min_one_sq_sub_le` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.TrajectoryGeneralization.clippedSqLoss` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.TransformerGeneralization.layerParameterPerturbationEnvelope` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.dotProduct` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.l2Norm` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.matVec` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.rademacherAvg` | direct (6) | `upper-only` (U=6) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.seedLaw` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Optim.Adam.State.stepCount` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Optim.AdamW.State.stepCount` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Optim.Step.parameters` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `ProbabilityTheory.uniformOn` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Singleton.singleton` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `StatLean.StatisticalLearning.empRisk` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `WithLp.ofLp` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `tsum` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 < k | `OpenTheory.Pillars.Identifiable` | direct (2) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f… [a1ff06] | `OpenTheory.TransformerGeneralization.transformerStackLip` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (x : α), \|f_2 x\| ≤ 1 ∧ OpenTheory.IsRadema… [0b09c4] | `OpenTheory.rademacherAvg` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ Nonempty α ∧ 0 < k | `OpenTheory.Pillars.Identifiable` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (i : Fin k), \|f i\| ≤ 1 ∧ 0 < k | `OpenTheory.abs_mean_le_of_abs_le_one` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 1 ≤ k | `OpenTheory.Generative.ge1_implies_pos` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k_1 ≤ k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ k ∧ 0 ≤ r_4 | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 ≤ r ∧ \|r_1\| ≤ r ∧ 1 ≤ k | `OpenTheory.BallCover.axisCoord` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (z : α), \|ℓ x z - ℓ y z\| ≤ r ∧ 1 ≤ k | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.Generative.ge2_implies_ge1` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.PACBayes.kl` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.QuantizedMLP.centre_mass_pos` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.QuantizedMLP.centredPrior` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.QuantizedMLP.centredWeight` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.ge5_implies_ge2` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ Nat.Prime k | `Nat.Prime` | `none` | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.ge5_implies_ge2` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ 0 ≤ r | `OpenTheory.gordonThreshold` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.BallCover.coverAxis` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Population.Uniform s.population | `MeasureTheory.IsProbabilityMeasure` | `inherited-false` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Population.Uniform s.population | `OpenTheory.Assumptions.Population.Probability` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [bf61ac] | `OpenTheory.Assumptions.Population.Probability` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [9b157f] | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Population.Dirac x μ | `OpenTheory.Assumptions.Population.FiniteSupport` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [d1a027] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [fcc01f] | `OpenTheory.Population.risk` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_Finset.Nonempty | `OpenTheory.PACBayes.IsDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_Finset.Nonempty | `StatLean.StatisticalLearning.IsERM` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [d58a30] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | `Set.iUnion` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ v_Finset.Nonempty ∧ r_1 * r_2 + (↑v_Arch.param… [335dee] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [11ec3e] | `Set.iUnion` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (v : Fin k), 0 < f v ∧ v_Finset.Nonempty | `OpenTheory.PACBayes.kl` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ NeZero k | `OpenTheory.Spec.Target` | direct (1) | `upper-only` (U=19) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ 0 ≤ r | `OpenTheory.Sound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [cdcdf9] | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [cdcdf9] | `OpenTheory.Sound` | direct (2) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ ∀ (s : Fin (k_2 + k_3)… [13a0d1] | `OpenTheory.Sound` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [897276] | `OpenTheory.Sound` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ k_1 ≤ k_2 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Sound` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ NeZero k_1 | `OpenTheory.Observable.mean` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ NeZero k_1 | `OpenTheory.Spec.Target` | direct (2) | `upper-only` (U=21) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ OpenTheory.RateGap.Cla… [175adb] | `OpenTheory.RateGap.Params.qA` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ OpenTheory.JudgedRate.Claim (fun i… [87026c] | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ OpenTheory.PoolRate.Claim (fun i =>… [8fa675] | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ OpenTheory.PoolRate.Claim (fun i =>… [e136f7] | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ LipschitzWith c f | `OpenTheory.predictionError` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ MeasureTheory.AEStronglyMeasurable (OpenTheory… [c8d58e] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Population.Uniform μ | `OpenTheory.Assumptions.Population.FiniteSupport` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform μ ∧ Nonempty α | `OpenTheory.Assumptions.Population.Probability` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass f | `OpenTheory.Assumptions.Architecture.CountableClass` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.TransformerGeneralization.transformerStackLip` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t ∧ 0 ≤ r | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.memUpdat… [156f6c] | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 ℓ | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne ℓ | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.IsProbabilityMeasure μ | `MeasureTheory.IsFiniteMeasure` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [8af05f] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 *… [b75afe] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [43eb4d] | `MeasureTheory.Integrable` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [43eb4d] | `OpenTheory.PACBayes.catoni` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [43eb4d] | `StatLean.StatisticalLearning.risk` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [b3bca9] | `OpenTheory.PACBayes.badEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [b3bca9] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [329980] | `OpenTheory.Sound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k >>> k_1 = 0 | `HShiftRight.hShiftRight` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↑k_1 * r_3 * r_4 ≥ Real.log ((↑k - 1) * r_1 /… [1b17d0] | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.Integrable f μ | `MeasureTheory.AEStronglyMeasurable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k_1 ≤ k_2 ∧ k < 2 ^ k_1 | `Finset.filter` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : α), ∑' (x : f i), ℓ i x ≤ 1 ∧ ∑' (i : α), g i ≤ 1 | `tsum` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.uniformOn v_Finset v_Fin ≠ 0 | `OpenTheory.PACBayes.uniformOn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_Algorithm.GradientDescent r f | `OpenTheory.Assumptions.Algorithm.Deterministic` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ √(2 * Real.log 2) < r | `OpenTheory.subGaussianOpTail` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Checks.poolCheck k k_1 k_2 k_3 k_4… [1ebfc3] | `OpenTheory.PoolRate.Claim` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Nonneg s.loss… [f6cbea] | `OpenTheory.Generative.ennRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.Bounded01 s.l… [b48a43] | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.Bounded01 s.l… [b48a43] | `OpenTheory.Generative.ennClassRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.Bounded01 s.l… [b48a43] | `OpenTheory.Generative.ennRisk` | `inherited-ceiling` | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k ≤ Fintype.card α | `Set.Nonempty` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ k ≤ Fintype.card α ∧ ProbabilityTheory.IsMarkovKernel κ | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k) (j : Fin k_1), \|v_Matrix i j\|… [62a12b] | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ r_1 ∈ Set.Icc 0 1 | `OpenTheory.PACBayes.catoni_base_pos` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ r_1 ∈ Set.Icc 0 1 | `OpenTheory.PACBayes.exp_neg_mul_le` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ r_1 ∈ Set.Icc 0 1 ∧ 0 < r | `OpenTheory.PACBayes.catoni` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 s.loss | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Objective.Nonneg` | `inherited-ceiling` | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Setting.pointLoss` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [fd86c8] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [ef615f] | `OpenTheory.Assumptions.Setting.bayesRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [ef615f] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1bcd9c] | `OpenTheory.BinomialTail.numErrors` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0aabbf] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [7ba512] | `OpenTheory.PACBayes.badEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0e7dc0] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [47087e] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [d00fea] | `entropyIntegralTrunc` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Assumptions.Sampling.IID` | direct (2) | `upper-only` (U=5) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [3bc804] | `OpenTheory.Assumptions.Sampling.Exchangeable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [3bc804] | `OpenTheory.Assumptions.Sampling.MDependent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [3bc804] | `OpenTheory.Assumptions.Sampling.Stationary` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [3bc804] | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k), ∑ v, ℓ i v = 1 | `OpenTheory.PACBayes.prodDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ OpenTheory.… [49d95d] | `OpenTheory.HeldOut.Claim` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (i : Fin k) (j : Fin k_1), \|v_Matrix i j\|… [ce5089] | `OpenTheory.frobeniusSq` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (a b : ℝ), \|f a - f b\| ≤ r * \|a - b\| | `OpenTheory.Generative.pos_real_implies_nonneg` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [58da37] | `OpenTheory.TransformerGeneralization.transformerParamLoss` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [1fc23e] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [2a053c] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (s : StatLean.StatisticalLearning.Sample β n… [81f661] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.subGaussianOpTail` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.TrajectoryGeneralization.paramLossLipConst` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.Sound` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ‖v_Prod.1‖ ≤ r_1 ∧ 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2… [551b1d] | `OpenTheory.Parameters` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `Function.Bijective` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k ≤ k_1 ∧ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.BallCover.coverAxis` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β), \|ℓ h z - ℓ g z\|… [f0c45d] | `IsCompact` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 < r | `OpenTheory.Generative.pos_real_implies_nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 < r | `OpenTheory.TrajectoryGeneralization.clippedSqLoss` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ r_2 ∈ Set.Icc 0 1 ∧ OpenTheory.PACBayes.catoni… [7c584a] | `OpenTheory.PACBayes.catoni` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 < r ∧ 1 ≤ n | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ h ∈ v_Finset, Measurable (supervisedLossClas… [fe472c] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a81926] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (h : OpenTheory.QuantizedMLP.Code k k_1), Me… [bfeac4] | `StatLean.StatisticalLearning.empRisk` | direct (2) | `upper-only` (U=6) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ‖x - y‖ ≤ r ∧ 0 ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ ‖v_Parameters_1‖ ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ᵐ (z : α) ∂v_Population.law, 0 ≤ f z ∧ f z ≤… [09c84a] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (a b : ℝ), \|v_ActivationFunction.σ a - v_Ac… [30d3e1] | `OpenTheory.ActivationFunction.σ` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.IsDist f ∧ ∀ (h : α), 0 < g h | `OpenTheory.PACBayes.expect` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ i v | `OpenTheory.PACBayes.prodDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [eaa764] | `OpenTheory.Sound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8c07ee] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a1c275] | `OpenTheory.BinomialTail.count` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [804eac] | `OpenTheory.Assumptions.Setting.law` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ \|OpenTheory.rademacherAvg g (fun i => -f_2 i)… [a855b0] | `OpenTheory.rademacherAvg` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : OpenTheory.QuantizedMLP.Code 118 4) (z… [11c547] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ s ∈ {s \| OpenTheory.Assumptions.Sampling.IID… [7f1112] | `OpenTheory.Assumptions.Setting.task` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Squared ℓ | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : α), \|ℓ x z\| ≤ r ∧ Measurable (ℓ x) | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.IsRademacherVec f | `OpenTheory.IsRademacherVec` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.IsRademacherSignVec f | `OpenTheory.IsRademacherSignVec` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.IsRademacherSignVec f | `OpenTheory.IsRademacherVec` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass s.model | `OpenTheory.Assumptions.Architecture.CountableClass` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8d3a92] | `OpenTheory.BinomialTail.occamEvent` | `inherited-ceiling` | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ f ≠ g | `OpenTheory.Generative.NativeRegionInconsistent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k_2 ≤ k_3 | `OpenTheory.Checks.tailFast` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ k_4 * OpenTheory.BinomialTail.tailNumerator k… [5b7e27] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k_4 * OpenTheory.BinomialTail.tailNumerator k… [0fe06a] | `OpenTheory.PoolRate.Claim` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Measurable f | `AEMeasurable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k_3 * OpenTheory.BinomialTail.tailNumerator v_… [1dd947] | `OpenTheory.HeldOut.Claim` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_Prod ∈ OpenTheory.Specs.Generative.m1CorePropositions | `OpenTheory.Generative.FormWF` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β) (z : α), ℓ h z ∈ Set.Icc 0 1 | `OpenTheory.PACBayes.sum_loss_mem` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [eddf55] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k), OpenTheory.PACBayes.IsDist (ℓ i) | `OpenTheory.PACBayes.IsDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i v ∧ ∀ (… [8d8ea1] | `OpenTheory.PACBayes.kl` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nontrivial α | `OpenTheory.Generative.NativeRegionInconsistent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : α), \|f z - g z\| ≤ r ∧ MeasureTheory.I… [c5da7b] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.IsProbabilityMeasure S | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.prodDist ℓ f ≠ 0 | `OpenTheory.PACBayes.prodDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [a254a1] | `OpenTheory.Population.risk` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (θ : α), 0 ≤ f θ ∧ ∑ θ, f θ = 1 | `OpenTheory.PACBayes.IsDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nonempty α | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nonempty α | `ProbabilityTheory.cond` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nonempty α | `Singleton.singleton` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ Nonempty α ∧ OpenTheory.Assumptions.Task.Deter… [b64eed] | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [8a163d] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_Chain.IgnoresPast ∧ v_Chain.IdenticalSteps ∧… [e4d40e] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Architecture.Temperatur… [affa58] | `OpenTheory.Assumptions.Architecture.EpsilonSampling` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Architecture.Temperatur… [affa58] | `OpenTheory.Assumptions.Architecture.MinP` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Architecture.Temperatur… [affa58] | `OpenTheory.Assumptions.Architecture.TopK` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Architecture.Greedy f ∧… [8fe712] | `OpenTheory.Assumptions.Architecture.TopK` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `Measurable` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Algorithm.Deterministic` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Algorithm.DeterministicInit` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Architecture.EquivariantModel` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Architecture.ModelRespects` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Canonical.chainLaw` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Canonical.snocPair` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Population.ContinuousUniform` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Population.Uniform` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.RandomSize.IsStoppingTime` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Region.ofAlgorithm` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Region.ofLoss` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Region.ofModel` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Region.ofPopulation` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Region.ofSampling` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Region.ofTask` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Region.pullback` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Region.satisfies` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Sampling.Independent` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.bayesRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.empRisk` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.excessRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.law` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.risk` | direct (5) | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.sampling` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.task` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Deterministic` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Equivariant` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.FactorsThrough` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Invariant` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Junta` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Generative.RandomSizeContext.stream` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Generative.WellPosedSetting` | direct (9) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Generative.ennClassRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Generative.seqRolloutLaw` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ Nonempty β | `OpenTheory.Assumptions.Task.FactorsThrough` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Sampling.Bootstrap f S | `OpenTheory.Assumptions.Sampling.Shifted` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ProbabilityTheory.IsMarkovKernel (v_AdaptivePr… [7e3ce2] | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ f ∈ E | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ v_Region ⊆ v_Region_1 | `OpenTheory.Pillars.minimaxExcess` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Pillars.Universal v_Region_1 f r ∧… [fe4618] | `OpenTheory.Pillars.Universal` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.NativeRegionInconsistent… [757577] | `OpenTheory.Generative.NativeRegionInconsistent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Pillars.Identifiable v_Region_1 f ∧… [fbfcd3] | `OpenTheory.Pillars.Identifiable` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ t ∈ E, Measurable t ∧ ∀ t ∈ E, ∀ (x : α), t… [f9aaa7] | `OpenTheory.Assumptions.TestClass.bound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ t ∈ E, Measurable t ∧ ∀ t ∈ E, ∀ (x : α), t… [f9aaa7] | `OpenTheory.Assumptions.TestClass.tests` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure v_AdaptiveP… [54c48f] | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ∀ (u : γ), v_AdaptiveProtocol.initData u = P ∧… [7ff2d4] | `OpenTheory.Assumptions.AdaptiveProtocol.exampleStream` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ MeasureTheory.IsProbabilityMeasure P ∧ Measure… [247d36] | `OpenTheory.Assumptions.AdaptiveProtocol.exampleStream` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `Measurable` | direct (3) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `MeasureTheory.IsFiniteMeasure` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `MeasureTheory.IsProbabilityMeasure` | direct (3) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `OpenTheory.Generative.WellPosedSetting` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ Nonempty α | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ v_Chain.IgnoresPast ∧ Nonempty α | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [24752f] | `OpenTheory.Assumptions.Task.FactorsThrough` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Dirac x μ | `OpenTheory.Assumptions.Population.Probability` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Sampling.ImportanceWeighted P Q S | `OpenTheory.Assumptions.Sampling.Shifted` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Assumptions.RandomSize.sizeLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsFiniteMeasure P ∧ OpenTheory.A… [47fa39] | `OpenTheory.Assumptions.Sampling.Independent` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ (s : OpenTheory.Assumptions.Setting α β γ α_… [edcdbe] | `OpenTheory.Generative.NativeSequentNonVacuous` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ (g_1 : α → ↑unitInterval → β), f g_1 → g g_1… [1f3d2e] | `OpenTheory.Assumptions.Task.ViaNoise` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ v_Chain.IgnoresPast | `OpenTheory.Assumptions.Canonical.Chain.Markov` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Probability… [30209f] | `MeasureTheory.IsFiniteMeasure` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Probability… [fb5546] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `Measurable` | direct (4) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `MeasureTheory.IsProbabilityMeasure` | direct (4) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Holds v_Region f ∧ Open… [91fa2f] | `OpenTheory.Generative.NativeSequentNonVacuous` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Architecture.ResidualMLP k k_1 f | `OpenTheory.Assumptions.Architecture.PiecewiseAffine` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasurableSet E | `OpenTheory.Assumptions.RandomSize.IsStoppingTime` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ s.empRisk f x ≤ s.empRisk f y + r_1 ∧ s.risk x… [89fb22] | `OpenTheory.Assumptions.Setting.excessRisk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.RandomSize.IsStoppingTime f | `OpenTheory.Assumptions.RandomSize.sizeLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Architecture.TorchMLP f | `OpenTheory.Assumptions.Architecture.InputLipschitz` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [529161] | `OpenTheory.Assumptions.Architecture.DeepMLP` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [529161] | `OpenTheory.Assumptions.Architecture.InputLipschitz` | `inherited-ceiling` | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [529161] | `OpenTheory.Assumptions.Architecture.PiecewiseAffine` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [529161] | `OpenTheory.Assumptions.Architecture.TorchMLP` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure P | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Assumptions.Stream.firstK` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Assumptions.Stream.ofKernels` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Sampling.SelectionBiased P f S | `OpenTheory.Assumptions.Sampling.Shifted` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ MeasureTh… [9d9430] | `OpenTheory.Generative.ennRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Deterministic κ g… [1de7d5] | `OpenTheory.Assumptions.Task.KernelInvariant` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.GroupLaw f | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Deterministic κ_1… [e47eb8] | `OpenTheory.Assumptions.Task.ViaNoise` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [218a9d] | `OpenTheory.Assumptions.Task.Junta` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ NeZero p | `Measurable` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ NeZero p | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `OpenTheory.Assumptions.Setting.law` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic s.ta… [b3ed8d] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsFiniteMeasure μ ∧ f ∈ v_TestClass.tests | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ E ⊆ E_1 | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ E ⊆ E_1 | `OpenTheory.Pillars.minimaxExcess` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ (t : ℕ) (d : α), Measurable (v_Algorithm.ste… [ccf83c] | `OpenTheory.Assumptions.Algorithm.stateLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.FourierSparse k f | `OpenTheory.Assumptions.Task.Sparse` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ Measurable f | `OpenTheory.Assumptions.RandomSize.sizeLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic κ f | `Measurable` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic κ f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Task.FactorsThrough f g… [44bfc2] | `OpenTheory.Assumptions.Task.KernelFactorsThrough` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ Measurable f ∧ ∀ (x_2 : α), κ x_2 = MeasureThe… [6f8236] | `OpenTheory.Assumptions.Task.ViaNoise` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure s.sampling | `MeasureTheory.IsFiniteMeasure` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Architecture.ModelIsHom… [46b65c] | `OpenTheory.Assumptions.Architecture.PositivelyHomogeneous` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Sampling.CovariateShift μ κ S | `OpenTheory.Assumptions.Sampling.Shifted` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ s.sampling = s_1.sampling | `OpenTheory.Assumptions.Setting.learningLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ s ∈ v_Region ∧ ∀ A ∈ E, MeasureTheory.IsProbab… [e2772e] | `OpenTheory.Pillars.minimaxExcess` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `ContDiff` | direct (2) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `ContinuousLinearMap.comp` | direct (6) | `upper-only` (U=6) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `EuclideanSpace.basisFun` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `HasDerivAt` | direct (8) | `upper-only` (U=8) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `Inner.inner` | direct (9) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `IsOpen` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `Matrix.trace` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `Matrix.transpose` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `Measurable` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `MeasureTheory.Measure.restrict` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `MeasureTheory.MeasureSpace.volume` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `Module.finrank` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `Norm.norm` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.BayesToy.Fode` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.BayesToy.Fode'` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.BayesToy.w` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.HilbertSchmidt.hs` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.Amat` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.Bmat` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.Zmat` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.cl` | direct (5) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.diagSol` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.eL` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.eR` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.gap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.gradField` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.prodBA` | direct (4) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.rotate` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.sqrt2_inv_sq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.wD` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Plateau.wvec` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.RankTruncation.gramL` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Riccati.Pc` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Riccati.Sop` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Riccati.Ytmap` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Riccati.expS` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Riccati.gvec` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Riccati.phi` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Riccati.proj` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Singular.box` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Singular.cube` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `OpenTheory.Singular.zetaIntegral` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `Orthonormal` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `Set.Ioi` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `WithLp.ofLp` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ OpenTheory.HilbertSchmidt.opn (OpenTheory.Rank… [be147a] | `LinearMap.IsSymmetric.eigenvalues` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_2 < r - r_1 ∧ r_1 < r_2 ∧ OpenTheory.Hilbert… [326b80] | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ r_2 < r - r_1 ∧ r_1 < r_2 ∧ (OpenTheory.RankTr… [27e162] | `OpenTheory.HilbertSchmidt.opn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (i : Fin k), -1 < ↑(g i) + 2 * ↑(f i) * r | `OpenTheory.Singular.monomialPrior` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ r_1 < \|r\| | `MeasureTheory.Measure.restrict` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `ContinuousAt` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `HasDerivAt` | direct (3) | `upper-only` (U=11) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `MeasureTheory.Integrable` | direct (6) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.Fode'` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.L1` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.L2` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.abs_mul_rpow` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.gauss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.postMean` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.q` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.q1` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.sq_mul_rpow` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.w` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.Plateau.exp_mul_log_inv` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.Riccati.exp_mul_log_inv'` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.Singular.box` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `ProbabilityTheory.stdGaussian` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.Riccati.phi` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ 0 < r_1 | `Set.Ioi` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r ∧ v_Matrix_2 * v_Matrix_2.transpose = 1… [f15706] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r_4 ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 ≤ r_… [25c8ee] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_1 ∧ r_1 ≤… [3555a2] | `ProbabilityTheory.stdGaussian` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r_2 ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ v_Matr… [d448c1] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ OpenTheory.Singular.IsRLCT f… [89d54e] | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ -1 < r_1 | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ r ^ 2 < r_1 | `OpenTheory.Plateau.mode` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ Module.finrank ℝ α = k ∧ Module.finran… [d14201] | `OpenTheory.HilbertSchmidt.hs` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ Module.finrank ℝ α = k ∧ Module.finran… [d14201] | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r < 1 ∧ 0 < r | `OpenTheory.Riccati.log_inv_nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ∀ a ∉ v_Finset, f… [3bb0b9] | `Set.Ioi` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ v_Matrix_2 * v_Matrix_2.transpose = 1… [1db9ac] | `Real.decidableLE` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ k_3 < k ∧ 0 < r ∧ v_Matrix_2 * v_Matrix_2.tran… [e1c910] | `OpenTheory.HilbertSchmidt.opn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_3 ∧ ∀ (k :… [ad66a1] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 1 < r * r_1 | `Set.Ioi` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ r < r_1 / (↑k + 1) | `OpenTheory.Singular.box` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r * \|∏ i, v_EuclideanSpace.ofLp i ^ f i\| ≤ 0 ∧ 0 < r | `WithLp.ofLp` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ r_2 ∈ Metric.ball r_1 1 ∧ ∀ (x : ℝ), \… [9e100f] | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ Measurable f ∧ ∀ (u : ℝ), \|f u\| ≤ 1… [f8ecc4] | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (k : ℕ), 0 ≤ f k | `OpenTheory.Plateau.lamD` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | `OpenTheory.Plateau.amp` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | `OpenTheory.Plateau.diagSol` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | `OpenTheory.Plateau.prodBA` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ ∀ (i : ℕ), r ^ 2 < f i | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ ∀ (i : ℕ), r ^ 2 < f i | `OpenTheory.Plateau.initState` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ g 0 = OpenTheory… [a89653] | `OpenTheory.Plateau.prodBA` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ \|r_1\| ≤ r_2 | `OpenTheory.BayesToy.w` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ 0 < r_… [604230] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ r * r_1 < 1 | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : Fin k), v_EuclideanSpace.ofLp i… [9976f3] | `Finset.prod` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ OpenTheory.Trunc… [3d64d0] | `ProbabilityTheory.stdGaussian` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ IsMonomialAt k f x | `OpenTheory.Singular.chartMonomial` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (i : Fin k), 0 < f i → r ≤ (↑(g i) + 1) / (2… [a6a4e4] | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r_2 ∧ Finite α ∧ ∀ (i : α), g i → 1 < f i… [d60c77] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ AnalyticOnNhd ℝ f ↑v_Opens ∧ ∀ x ∈ v_Opens, ∃ᶠ… [2200c3] | `IsManifold` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ tsupport g ⊆ ↑v_Opens ∧ Continuous g ∧ Analyti… [ec84b7] | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (i : Fin k), Measurable (ℓ i) | `Finset.prod` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ IsProperMap f ∧ Set.BijOn f (f ⁻¹' {x \| g ↑x… [935055] | `Function.Surjective` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_LinearMap.IsSymmetric ∧ ∀ (y : α), v_LinearM… [6175d5] | `Inner.inner` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (t : ℝ), HasDerivAt f (OpenTheory.Plateau.gr… [fcabe6] | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (t : ℝ), HasDerivAt f (OpenTheory.Plateau.gr… [fcabe6] | `OpenTheory.Plateau.gap` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ∀ (t : ℝ), HasDerivAt f (OpenTheory.Plateau.gr… [83977d] | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ k_2 ≤… [59ea9d] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ -1 < r | `MeasureTheory.Measure.restrict` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 ≤ r_1 ∧ -1 < r | `IntervalIntegrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ IsUnit v_ContinuousLinearMap ∧ v_ContinuousLin… [b84e03] | `IsUnit` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ IsUnit v_ContinuousLinearMap ∧ v_ContinuousLin… [9b8003] | `Inner.inner` | direct (2) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ ∀ (c : β), 0 ≤ g c ∧ IsUnit v_ContinuousLinear… [c4e8e7] | `Inner.inner` | direct (3) | `upper-only` (U=9) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ ∀ (c : β), 0 ≤ g c ∧ IsUnit v_ContinuousLinear… [c4e8e7] | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ ↳ 0 < g x ∧ ∀ (c : β), 0 ≤ g c ∧ IsUnit v_Contin… [a774e0] | `Inner.inner` | direct (1) | `upper-only` (U=10) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_ContinuousLinearMap = ContinuousLinearMap.id… [8f94b1] | `Inner.inner` | direct (2) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ \|r\| ≤ r_2 | `OpenTheory.BayesToy.exp_shift_le` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r_1 | `MeasureTheory.Measure.restrict` | direct (2) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r_1 | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 < r ∧ 0 < r_1 ∧ Module.finrank ℝ α = k ∧ ∀… [5d4a7c] | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ r_1 < r ∧ 1 ≤ r_2 ∧ 0 < r_1 ∧ Module.finrank ℝ… [92c96d] | `OpenTheory.HilbertSchmidt.hs` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ^ 2 < r ∧ 0 < r_1 | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ^ 2 < r ∧ 0 < r_1 | `OpenTheory.Plateau.coef_pos` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ^ 2 < r ∧ 0 < r_1 | `OpenTheory.Plateau.denom_ge_one` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ^ 2 < r ∧ 0 < r_1 | `OpenTheory.Plateau.mode` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_1 ∧ r = 0 | `MeasureTheory.Measure.restrict` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 < r ∧ 0 < r_1 ∧ ∀ (i : Fin k_1), ⋯.eigenva… [215b61] | `OpenTheory.HilbertSchmidt.hs` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 1 ≤ r ∧ 0 < f v_Fin | `Finset.prod` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 1 ≤ r ∧ 0 < f v_Fin | `OpenTheory.Singular.partition` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.Plateau… [796ff5] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ g r = f_2 r ∧ ContDiff ℝ 1 f ∧ ContinuousOn f_… [6ef9d6] | `Set.EqOn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (i : Fin k), v_EuclideanSpace.ofLp i ≠ 0 | `Finset.prod` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r_1 | `OpenTheory.Riccati.phi` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (z : ℝ), \|g z\| ≤ r_2 + r… [2e6597] | `OpenTheory.BayesToy.gauss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 1 ≤ r ∧ 0 < r_6 ∧ 0 ≤ r_7 ∧ 0 < r_5 ∧ 0 ≤ r_3… [41c82e] | `OpenTheory.TruncationRisk.kfun` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ r * r_1 < 1 ∧ 0 ≤ r_1 | `Set.Ioi` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.TruncationRisk.kfun` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ r_5 ∧ 0 ≤ r_4 | `OpenTheory.TruncationRisk.kfun` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ \|r - r_1\| ≤ r_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.TruncationRisk.abs_sq_sub_sq_le` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ Module.finrank ℝ α = k | `OpenTheory.Perturbation.Qbot` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | `Inner.inner` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | `Module.finrank` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ hA.eigenvalues hn v_… [2673a0] | `LinearMap.IsSymmetric.eigenvectorBasis` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ x ∈ hA.spectralSubsp… [0dc8a1] | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ r ∉ E ∧ v_LinearMap.IsSymmetric ∧ Module.finra… [7dfd44] | `LinearMap.IsSymmetric.spectralProjection` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α =… [ed5cd3] | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ x ∈ hA.spectralSubspace hn E ∧ v_LinearMap.IsS… [780429] | `Inner.inner` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α =… [665012] | `LinearMap.IsSymmetric.spectralProjection` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ x ∈ hA.spectralSubspace hn E ∧ v_LinearMap.IsS… [a6a8bf] | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ hA.eigenvalues hn v_… [18ff04] | `LinearMap.IsSymmetric.eigenvectorBasis` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | `OpenTheory.HilbertSchmidt.hs` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | `OpenTheory.TruncationRisk.tangent` | direct (3) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ Module.finrank ℝ α = k ∧ x ∈ ⋯.spectralSubspac… [3b006d] | `LinearMap.adjoint` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ f_2 ∈ OpenTheory.Singular.cube k | `OpenTheory.Singular.monomialPrior` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 1 ≤ k | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r | `HasDerivAt` | direct (2) | `upper-only` (U=10) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r | `IsUnit` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r | `MeasureTheory.Measure.restrict` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 ≤ r ∧ ∀ (i : Fin k_1) (j : Fin k), ↑i ≠ ↑j →… [a7879b] | `OpenTheory.Plateau.trainLoss` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ r_2 ≠ 0 | `HasDerivAt` | direct (1) | `upper-only` (U=9) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ r_1 ≠ 0 | `HasDerivAt` | direct (1) | `upper-only` (U=9) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ≠ 0 ∧ r ≠ 0 | `OpenTheory.Plateau.mode` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_Matrix_1 * v_Matrix_1.transpose = 1 ∧ v_Matr… [1513f4] | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_Matrix_1 * v_Matrix_1.transpose = 1 ∧ v_Matr… [c6238f] | `Matrix.transpose` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ y ∈ (extChartAt (modelWithCornersSelf ℝ (Eucli… [78e215] | `OpenTheory.Singular.chartMap` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r_2 ∧ r * r_1 < 1 | `Set.Ioi` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ \|r_1\| ≤ r_2 | `OpenTheory.BayesToy.abs_sub_le_of_abs_le` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ \|r_1\| ≤ r_2 | `OpenTheory.BayesToy.w` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ IsMonomialAt k (fun q => (fderiv ℝ (Subtype.va… [cfff14] | `Nonempty` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_EuclideanSpace ∈ (extChartAt (modelWithCorne… [f729c0] | `DifferentiableAt` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_Matrix * v_Matrix.transpose = 1 | `Matrix.transpose` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_Matrix * v_Matrix.transpose = 1 | `Orthonormal` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_Int_3 < v_Int ∧ v_Int_3 < v_Int_1 ∧ v_Int_3 < v_Int_2 | `OpenTheory.RRR.rlct8` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (z : ℝ), \|f z\| ≤ r + r_1 * z ^ 2 ∧ Measure… [ed731d] | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `Continuous` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `ContinuousLinearMap.comp` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `HasDerivAt` | direct (6) | `upper-only` (U=6) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `Inner.inner` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `Measurable` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `Norm.norm` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Attention.rowOutput` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.AttentionAblation.ablateSingleHead` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.AttentionLogitStability.weightL1Diff` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.ConvolutionalGeneralization.archComplexity` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.ConvolutionalGeneralization.convAtDisplacement` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.ConvolutionalGeneralization.flattenConv` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.ConvolutionalGeneralization.unflattenConv` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.DeepResidualScaling.deepResidual` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.FeatureStep.inputEnergy` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.FeatureStep.preactivation` | direct (5) | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.FeatureStep.replaceEntry` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.InContextRetrieval.bilinearScore` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.InContextRetrieval.exp_neg_trajectory_margin_eq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.InContextRetrieval.scoreTrajectory` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.JointPLConvergence.unregGrad` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.JointPLConvergence.unregMSE` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPBatchTrajectory.batchDesign` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPBatchTrajectory.batchOutput` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPBatchTrajectory.linearBatchStep` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPBatchTrajectory.nonlinearBatchStep` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPBatchTrajectory.unflatten` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPComparison.kernel` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPComparison.predictionStep` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPEndpoint.ridgeWeights` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPFixedDesign.design` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPFixedDesign.flatten` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPFixedDesign.initialOutput` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPTrajectory.atDisplacement` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPTrajectory.linearizedForward` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPTrajectory.preShift` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MLPTrajectory.regularizedStep` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MuPScaling.input_dim_pos` | direct (4) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.NTKScaling.input_dim_pos` | `none` | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.NTKScaling.width_pos` | `none` | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.l1Norm` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.optimalDiagStep` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.realSign` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.SpectralGap.leading` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.TangentStep.tangentOutput` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.TrainedRidge.boundedSet` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.TrainedRidge.normalizedLoss` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.TwoLayerNet.act` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.TwoLayerNet.forward` | direct (5) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.alignment` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.dotProduct` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.empiricalApproxError` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.frobeniusSq` | direct (1) | `open-gap` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.l2Norm` | direct (9) | `upper-only` (U=9) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.residualStep` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `TorchLean.Tensor.getScalar` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `WithLp.ofLp` | direct (5) | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r_1 ≠ 0 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≠ 0 ∧ r ≠ 0 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (h : Fin k) (i : Fin k_1), ‖f_3 h i - f_4 h… [3bec47] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [61dbd7] | `OpenTheory.FeatureStep.preactivation` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [4312a9] | `OpenTheory.l2Norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ t < k_1, ‖g (t + 1) - f (g t)‖ ≤ r ∧ ∀ (a b… [8b65fb] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [136dfd] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∀ (z : γ), ∀ h ∈ v_Finset, v_ContinuousLinearM… [cb02a9] | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∃ i, v_Tensor_2.getScalar i = true | `OpenTheory.Attention.rowOutput` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∀ (i : Fin k), ‖f i‖ ≤ r ∧ ∃ i, v_Tensor_2.get… [49c8a8] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ (OpenTheory.Attention.rowWeights v_Tensor_1 v_… [459d0a] | `OpenTheory.AttentionLogitStability.weightL1Diff` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [e709a3] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [807ee9] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [28044c] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [4507e6] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [7d8283] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [f63ea3] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [2fdd81] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [cc95f3] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [10174a] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPBatchTraj… [464cbe] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ MeasureTheory.Integrable (fun z => ‖OpenTheory… [26d8b0] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun z => ‖OpenTheory… [134591] | `Norm.norm` | direct (1) | `upper-only` (U=9) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [f7ada5] | `Norm.norm` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [f7ada5] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [d937c3] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41e60f] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [e532d2] | `Norm.norm` | direct (1) | `upper-only` (U=10) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [8d6a99] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [6cfa4b] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [6cfa4b] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [55df90] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ MeasureTheory.Integrable (fun z => ‖OpenTheory… [994ae5] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun z => ‖OpenTheory… [20c95a] | `Norm.norm` | direct (1) | `upper-only` (U=9) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d7df54] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [09486d] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [09486d] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [8fcc10] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheory.MLPFix… [1ef3bf] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [f780b0] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [9ef663] | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [9ef663] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [2f1787] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [d9b46b] | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧ ‖OpenThe… [b94caa] | `Norm.norm` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ v_ActivationFunction.σ 0 ≠ 0 ∧ ∀ (i : Fin k_1)… [44582d] | `OpenTheory.TwoLayerNet.act` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∃ m net_sig, net_sig.act = v_ActivationFunctio… [b58f95] | `OpenTheory.TwoLayerNet.act` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k), 0 < f i | `OpenTheory.PreconditionedDescent.coordProgress` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ ∀ (i : Fin k), 0 < f i | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ ∀ (i : Fin k), 0 < f i | `WithLp.ofLp` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ ∀ (i : Fin k), 0 < f i ∧ ∀ (i : Fin k), f i ≤ r | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ ∀ (i : Fin k), 0 < f i ∧ ∀ (i : Fin k), f i ≤ r | `WithLp.ofLp` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Parameters.ofLp v_Fin ≠ 0 ∧ f v_Fin < r ∧ ∀… [79d623] | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Parameters.ofLp v_Fin ≠ 0 ∧ f v_Fin < r ∧ ∀… [79d623] | `WithLp.ofLp` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ k_1 ≤ k | `OpenTheory.subspaceLiftWeights` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [cd0d98] | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k_1), (g v_Fin).getScalar i = false | `OpenTheory.AttentionAblation.headContribution` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ t < k_1, (OpenTheory.DeepResidualScaling.bra… [25b81b] | `OpenTheory.DeepResidualScaling.deepResidual` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters_1‖ ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_1 | `Matrix` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_1 | `OpenTheory.alignment` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_1 | `OpenTheory.frobeniusSq` | direct (2) | `open-gap` (L=1, U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [d8b5d7] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [dc459e] | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.IsOrthoProjector… [86b387] | `OpenTheory.frobeniusSq` | direct (1) | `open-gap` (L=1, U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [c843c9] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [95cbb7] | `OpenTheory.SpectralGap.bulk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [95cbb7] | `OpenTheory.SpectralGap.leading` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [296356] | `OpenTheory.SpectralGap.gap` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∃ i, (g v_Fin).getScalar i = true ∧ ∀ (i : Fin… [9fa50b] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 | `OpenTheory.MLPEndpoint.endpoint` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [249e7d] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ \|1 - r_1 * (OpenTheory.MLPCompariso… [bfb4bd] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 2 * r_1 * (f x - r) ≤ ‖y‖ ^ 2 ∧ f (x… [054081] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [293630] | `OpenTheory.JointPLConvergence.feature_learning_contraction_rate_strict_improvement` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < r_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 < r_1 ∧ r_3 < r_4 | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [cd547d] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ (1 + r * r_1) ^ (2… [400b1d] | `OpenTheory.MultiStepSpectralBias.multistep_kernel_strict_growth` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 < k_1 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 < r… [68114a] | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [0b703b] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [27c8b0] | `OpenTheory.TwoLayerNet.forward` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_2 * ↑(OpenTheory… [efff06] | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < r_2 ∧ 0 < r_3 ∧ (r ^ 2 + r_1 ^ 2)… [86e39b] | `OpenTheory.JointPLConvergence.joint_vs_single_layer_contraction_strict_improvement` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ g h | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (i j : Fin k_1), ∑ l, ℓ i l * OpenTheory.coo… [a54dba] | `OpenTheory.TwoLayerNet.act` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ v_Fin_1 ≠ v_Fin | `OpenTheory.FeatureStep.preactivation` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [9d2a18] | `OpenTheory.InContextRetrieval.scoreTrajectory` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ v_Tensor_1.getScalar v_Fin =… [8cb224] | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ f v_Fin_1 = true ∧ ∀… [e043c5] | `OpenTheory.InContextRetrieval.bilinearScore` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [7cb976] | `OpenTheory.InContextRetrieval.bilinearScore` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ v_Tensor.getScalar v… [5ab37c] | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ f_2 v_Fin_1 = true ∧ 0 ≤ r ∧… [c28f01] | `OpenTheory.InContextRetrieval.scoreStep` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [d18ebb] | `OpenTheory.l2Norm` | direct (1) | `upper-only` (U=12) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPContractive.nonlinearRate` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [f070f1] | `OpenTheory.MLPContractive.nonlinearRate` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_2 ∧… [4f9245] | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2 h i‖ ≤… [bf399c] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k), ‖f i‖ ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [cae64f] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [cb6951] | `OpenTheory.MLPTrajectory.linearizedForward` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [723bd2] | `OpenTheory.MLPComparison.linearPrediction` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [4a8fd8] | `OpenTheory.MLPComparison.linearPrediction` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [10914a] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [6ab544] | `OpenTheory.FeatureStep.outputResidual` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (a b : ℝ), \|f a - f b\| ≤ \|a - b\| ∧ ∀ t <… [1c9f0c] | `Nat.iterate` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finset, v_ContinuousLinearMap (OpenThe… [1db93d] | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [537652] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [cd1c3f] | `OpenTheory.l2Norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [2efc8f] | `OpenTheory.l2Norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [b5e761] | `OpenTheory.TransformerGeneralization.transformerParamLoss` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2), \|v_ConvNe… [7679d2] | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r < 1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ t < k_1, ‖g (t + 1… [722fe2] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPLocalSharpness.mlpOutputCurv` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPLocalSharpness.mlpOutputLip` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [c720ae] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [7fff61] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [7dd854] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [5a10dd] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2),… [d00589] | `OpenTheory.ConvolutionalGeneralization.convForward` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [b22909] | `Norm.norm` | direct (3) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [510a18] | `Norm.norm` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [bd5b8a] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [bd5b8a] | `OpenTheory.TwoLayerNet.forward` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2 * r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.TrainedRidge.normalizedLoss` | direct (2) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ ‖v_Parameters_1‖ ≤ 2 * r ∧ 0 ≤ r ∧ ‖… [9fb973] | `OpenTheory.TrainedRidge.normalizedLoss` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPBatchTrajectory.batchGrowth` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPContractive.nonlinearStepConst` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPResidual.growth` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 :… [b508f4] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [19d002] | `OpenTheory.TrajectoryGeneralization.paramLoss` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ r_3 ≤ r_4 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1), \|v_TwoLa… [bfee1a] | `OpenTheory.TwoLayerNet.forward` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [4afd2c] | `OpenTheory.l2Norm` | direct (3) | `upper-only` (U=11) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * ‖OpenTheory.ML… [20c5e9] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 ≤ r | `OpenTheory.DeepResidualScaling.one_add_div_pow_le_exp` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [da0fb3] | `OpenTheory.MLPContractive.uniformNormEnvelope` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [da0fb3] | `OpenTheory.MLPContractive.uniformResidualEnvelope` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [da0fb3] | `OpenTheory.MLPContractive.uniformShiftEnvelope` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧ ‖OpenThe… [3bb250] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [34a905] | `Norm.norm` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [34a905] | `OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [34a905] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [d71ebf] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [f626dc] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [f626dc] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [4eac02] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [80053f] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.σ… [feb796] | `OpenTheory.l2Norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv f a - deriv f b\|… [526d63] | `deriv` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `ContinuousLinearMap.comp` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `Function.Bijective` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `Inner.inner` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.KernelRidge.kernelHessian` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.KernelRidge.kernelInv` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.Ridge.hessian` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.hessianInv` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ OpenTheory.KernelRidge.kerne… [7e4518] | `OpenTheory.KernelRidge.kernelSmoother` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [294f9c] | `OpenTheory.MLPTrajectory.linearizedForward` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (t : ℕ) (j : Fin k), (g x)… [bd12e6] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [e5c95b] | `OpenTheory.rademacherAvg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ v_Tensor.getScalar v_Fin = true ∧ ∀ (j… [5161ff] | `TorchLean.Tensor.getScalar` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (j : Fin k), v_Tensor.getS… [ee8ad1] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_4 ∧ 0 < ↑k - 1 ∧ 0 ≤ r ∧ 0 < r_3 ∧ ∀ (j… [891724] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [a4c8bd] | `OpenTheory.l2Norm` | direct (1) | `upper-only` (U=10) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [fee774] | `OpenTheory.l2Norm` | direct (1) | `upper-only` (U=11) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k_1), v_Dataset i ∈ OpenTheory.Trai… [f1bfa0] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k_1) (y : α), ‖f v_Parameters t y -… [fd870b] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∃ i, v_Tensor_1.getScalar i = true | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∃ i, v_Tensor_1.getScalar i = true ∧ (OpenTheo… [3621e7] | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ∃ i, v_Tensor_1.getScalar i = true ∧ ∀ (j : Fi… [3b435c] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_1 ∧ ∃ i, v_Tensor_1.getScalar i = true ∧… [c7ee4e] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [30c58c] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_2 | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPContractive.nonlinearRate` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [acc4cc] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [501a9a] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6afdb7] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [f3c418] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [833746] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [ec6998] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [844254] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [2d2774] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i : Fin k_1),… [822861] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [e1d6f1] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [bb1522] | `OpenTheory.MLPComparison.kernel` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [52cfb8] | `OpenTheory.EmpiricalRisk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 + r * v_S… [59f0f2] | `OpenTheory.SpectralGap.bulk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 + r * v_S… [59f0f2] | `OpenTheory.SpectralGap.leading` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1… [7b2fdf] | `Norm.norm` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [2105ed] | `Norm.norm` | direct (2) | `upper-only` (U=8) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [da4392] | `OpenTheory.SpectralGap.gap` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r ≤ 2 / r_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ (OpenTheory.Attention.rowWeights v_T… [4ab362] | `OpenTheory.AttentionLogitStability.weightL1Diff` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ r ≤ r_1 ∧ 0 ≤ r_2 | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [6d483f] | `OpenTheory.TrajectoryGeneralization.paramLoss` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun z => ‖… [72df5b] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k), 0 < g i | `OpenTheory.PreconditionedDescent.coordProgress` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ f (OpenTheory.PreconditionedDescent.preconditi… [b4b87a] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 2 * r_1 * (f v_Parameters - r) ≤ ∑ i, v_Parame… [14a6dc] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [231b32] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [611d64] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.initialOu… [3d7490] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [cd5cb4] | `HSMul.hSMul` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (a b : ℝ), \|v_TwoLayerNet.act.σ a - v_TwoLa… [7cf31e] | `OpenTheory.TwoLayerNet.forward` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ r_5 ≤ r_6 ∧ 0 ≤ r_4 | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 | `Module.finrank` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 | `OpenTheory.PreconditionedDescent.coordProgress` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [839366] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [2b9499] | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | direct (3) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.convForward` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.convPreShift` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.convPreactivation` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.cyclicPatch` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.spatialShift` | direct (3) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ NeZero k… [1b44a3] | `OpenTheory.ConvolutionalGeneralization.convParamLoss` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ NeZero k ∧ Function.Injective f | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [83abeb] | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ Continuous f | `Measurable` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ LipschitzWith c f | `Continuous` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_3 h i‖ ≤… [cc8eec] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ LipschitzWith c f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [fac476] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.archComplexity` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [0431cc] | `OpenTheory.MLPComparison.predictionStep` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∃ i, (g v_Fin).getScalar i = true ∧ ∀ (i : Fin… [18e887] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.Ridge.objective` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [f0985d] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [7f6125] | `OpenTheory.LocalSharpnessDescent.pl_trajectory_geometric_convergence` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `LinearMap.IsSymmetric` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `Norm.norm` | direct (2) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.Ridge.grad` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.Ridge.objective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.degreesOfFreedom` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.hat` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.ridgeSolution` | direct (3) | `upper-only` (U=3) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ OpenTheory.KernelRidge.kerne… [8c57be] | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ OpenTheory.RidgeRisk.LabelNoise μ r_2 | `Norm.norm` | direct (2) | `upper-only` (U=7) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ MeasureTheory.IsProbabilityM… [a088fd] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [089aa1] | `Norm.norm` | direct (2) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ 0 < OpenTheory.Precon… [965d92] | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2 x h i‖… [ee033c] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [5b242f] | `OpenTheory.FeatureStep.preactivation` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), LipschitzWith (f_2 t) (f t) ∧ ∀… [fcffcd] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (h : Fin k), ∃ i, (g h).getScalar i = true ∧… [c9761f] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k_2), \|v_TwoLayerNet.forward (v_Sa… [440269] | `OpenTheory.empiricalApproxError` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ v_TwoLayerNet.act = v_ActivationFunction ∧ ∀ (… [3b7392] | `OpenTheory.empiricalApproxError` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ f t ∧ ∀ (t : Fin k), 0 ≤ f_… [d0836b] | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun z => ‖… [4d23e1] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [4b4012] | `OpenTheory.FeatureStep.preactivation` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [f09884] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e59d86] | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [243b7f] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r | `OpenTheory.SpectralGap.bulk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [524623] | `Norm.norm` | direct (2) | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [9361ab] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [6437aa] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |

## Top-Down Frontier Compression Summary

| Context | Mechanical Observable | Target Claim | True Ceiling | Inherited (Collapsed) | False Floor | Open Frontier |
|---|---|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (MeasureTheory.Measure.map … | `055e066f`, `5872834a` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `Measurable` | ∃ f_pop g_task κ, (∀ (i : α), Measurable (f_pop i) ∧ Meas… | `bd9bf7e9` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (κ x) | `32323905` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdaptContext.adaptEnnRisk` | ctx.adaptEnnRisk ctx.zeroDelta = OpenTheory.Generative.en… | `dfb159af` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdaptContext.adaptedModel` | ctx.adaptedModel ctx.zeroDelta = ctx.pretrainSetting.mode… | `4d0bbbb4` | 4 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | ctx.minimaxRegret E_1 k ≤ ctx.minimaxRegret E k | `0c5cf831` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ennClassRisk` | Filter.Tendsto (OpenTheory.Generative.ScaleContext.const … | `4d0bbbb4` | 4 | — | 0 |
| `ctx_expanded_assumptions` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel κ | `32323905` | 0 | — | 0 |
| `ctx_feature_learning` | `AEMeasurable` | AEMeasurable f μ | `ba51e7f5`, `50523427` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq` | r_1 < r_2 ∧ OpenTheory.FeatureLearningAdvantage.biasSq r_… | `f8f30b00` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq` | r_3 ^ 2 * r_4 ^ 2 * r_2 * (2 * r + r_2 + 2 * r_3) / ((r +… | `f7a18902` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq` | OpenTheory.FeatureLearningAdvantage.biasSq r_1 r_2 r_3 < … | `7156382f` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq` | OpenTheory.FeatureLearningAdvantage.biasSq r r_2 r_3 - Op… | `ee4604c7` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.minRidgeObj` | OpenTheory.FeatureLearningAdvantage.minRidgeObj r_1 r_2 r… | `7156382f` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.minRidgeObj` | OpenTheory.FeatureLearningAdvantage.minRidgeObj r r_2 r_3… | `ee4604c7` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE r_1 … | `f2cc289a`, `b584fc67` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE r r_… | `ee4604c7` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.inputEnergy` | OpenTheory.FeatureStep.preactivation v_TwoLayerNet f v_Fi… | `f175d193` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `079ad868` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `f89856d3` | 3 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `bd6b49a3` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | g v_Fin * (OpenTheory.FeatureStep.preactivation (OpenTheo… | `9ad487e0` | 1 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.MLPComparison.kernel` | OpenTheory.MLPComparison.kernel v_TwoLayerNet f < OpenThe… | `e7eaeb6e` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.MLPEndpoint.endpoint` | ∑ w, g w * (OpenTheory.MLPEndpoint.endpoint v_TwoLayerNet… | `2cbb5ef7` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Ridge.objective` | OpenTheory.Ridge.objective (OpenTheory.MLPEndpoint.design… | `e92b5616` | 3 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix - v_Matrix * v_Matrix_2)… | `65c84494` | 1 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix - v_Matrix * v_Matrix_1)… | `23278ad1` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix_1 - v_Matrix_1 * v_Matri… | `3e279a80` | 0 | — | 0 |
| `ctx_full` | `pred:ContinuousXY` | ContinuousXY(f) | `a18fbda5` | 1 | — | 1 |
| `ctx_full` | `pred:ContinuousXZ` | ContinuousXZ(compXYZ(g, f)) | `8c7c8da0`, `51d70fa3` | 1 | — | 0 |
| `ctx_full` | `pred:CostLeXY` | CostLeXY(f, B₁) | — | 0 | — | 1 |
| `ctx_full` | `pred:CostLeXZ` | CostLeXZ(compXYZ(g, f), natAdd(B₂, B₁)) | `a0f21506` | 0 | `cc0f4b18`, `9247e638` | 0 |
| `ctx_full` | `pred:LipschitzXY` | LipschitzXY(L₁, f) | — | 0 | `4fe1cf11` | 0 |
| `ctx_full` | `pred:LipschitzXZ` | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `0779b2b5` | 0 | `8b6ac5ac`, `a18fbda5` | 0 |
| `ctx_full` | `pred:MeasurableXY` | MeasurableXY(f) | `4fe1cf11` | 3 | — | 0 |
| `ctx_full` | `pred:MeasurableXZ` | MeasurableXZ(compXYZ(g, f)) | `2e0078b9` | 3 | — | 0 |
| `ctx_full` | `pred:ProbLeX` | ProbLeX(unionX(E₁, E₂), ennrealAdd(δ₁, δ₂)) | `625c5315` | 0 | `789d36dc`, `3a7fd217` | 0 |
| `ctx_generative_dro` | `Measurable` | ∃ f_pop g_task κ, (∀ (g : α), Measurable (f_pop g) ∧ Meas… | `3cd6bd7e` | 0 | — | 0 |
| `ctx_generative_dro` | `Measurable` | ∃ z_map dec_map, Measurable z_map ∧ MeasureTheory.Measure… | `b284b8a1` | 0 | — | 0 |
| `ctx_generative_dro` | `Measurable` | ∃ enc_map, ∀ (φ : α_3), Measurable (Function.uncurry (enc… | `c09032d8` | 2 | — | 0 |
| `ctx_generative_dro` | `Measurable` | ∃ f_data f_gen, Measurable f_data ∧ MeasureTheory.Measure… | `d83d5d66` | 0 | — | 0 |
| `ctx_generative_dro` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (ctx.marginalGen x) | `c07b6d3f` | 0 | — | 0 |
| `ctx_generative_dro` | `MeasureTheory.tvDist` | MeasureTheory.tvDist μ μ_1 ≤ MeasureTheory.tvDist μ (Open… | `131fe889` | 0 | — | 0 |
| `ctx_generative_dro` | `MeasureTheory.tvDist` | MeasureTheory.tvDist s.population s_1.population = ∫ (x :… | `3b461192` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.MultiDistContext.groupEnnRisk` | ctx.groupEnnRisk x y ≤ ctx.worstGroupEnnRisk y | `02b6120b` | 8 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.MultiDistContext.worstGroupEnnRisk` | (OpenTheory.Generative.MultiDistContext.ofSetting s).wors… | `02b6120b` | 8 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.IsCoupling` | OpenTheory.Probability.IsCoupling s.population s.law (Mea… | `69b18524` | 0 | — | 0 |
| `ctx_info_theory` | `AntitoneOn` | AntitoneOn (OpenTheory.BinomialTail.binomCdf k k_1) (Set.… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `Finset.filter` | ↑{idx \| OpenTheory.BinomialTail.binomCdf k_1 (OpenTheory… | `4a0897b1` | 0 | — | 0 |
| `ctx_info_theory` | `Finset.filter` | ∑ A with A.card ≤ k_1, r ^ A.card * (1 - r) ^ (k - A.card… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `Finset.filter` | {seed \| OpenTheory.DesignSampling.derive seed ∈ v_Finset… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `Finset.filter` | {v \| OpenTheory.DesignSampling.deriveIndex v = v_Fin}.ca… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | ENNReal.ofReal (r / 2) * (1 - ENNReal.ofReal √((Informati… | `f094b262` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | 1 - √((InformationTheory.klDiv μ μ_1).toReal / 2) ≤ μ.rea… | `8b44f396` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (MeasureTheory.Measure.map f s.po… | `c6c28bf0` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (MeasureTheory.Measure.map f μ) (… | `894919b7` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (s.population.bind ⇑κ) (s_1.popul… | `c699d87b` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv μ μ = 0 | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (μ.bind ⇑κ) (μ_1.bind ⇑κ) ≤ Infor… | `e789253e` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | ENNReal.ofReal (r / 2) * (1 - ENNReal.ofReal √((Informati… | `df73544d` | 0 | — | 0 |
| `ctx_info_theory` | `Inner.inner` | ∫ (x_5 : α), inner ℝ x x_5 * inner ℝ y x_5 ∂ProbabilityTh… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `Measurable` | MeasurableSet {z \| ℓ x z = 1} | `bdb0e261` | 4 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun x_8 => ‖v_LinearMap x_8‖ ^ … | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun x_5 => (1 + ‖x_5‖) ^ k) (Pr… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun x_5 => ‖x_5‖ ^ k) (Probabil… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun x_5 => inner ℝ x x_5 * inne… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure P | `af67492f` | 0 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.etvDist` | MeasureTheory.etvDist μ μ_1 ≤ 2 * OpenTheory.Probability.… | `d44b8c6e`, `7db4c81b` | 5 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | MeasureTheory.tvDist μ μ = 0 | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | 0 ≤ MeasureTheory.tvDist μ μ_1 | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | MeasureTheory.tvDist s.population s_1.population = ∫ (x :… | `4efa88ad`, `3788211a` | 2 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | MeasureTheory.tvDist μ μ_2 ≤ MeasureTheory.tvDist μ μ_1 +… | `4c961cd0` | 7 | — | 0 |
| `ctx_info_theory` | `Norm.norm` | ∫ (x_5 : α), ‖v_LinearMap x_5‖ ^ 2 ∂ProbabilityTheory.std… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf 0 k r = 1 | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| OpenTh… | `1fc72fd9` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | 0 ≤ OpenTheory.BinomialTail.binomCdf k k_1 r | `c0b5a88f` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf k k_1 (↑k_2 / ↑k_3) = ↑(… | `b49ccf61` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf k k_1 r ≤ OpenTheory.Bin… | `b997b941` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | v_Sample ∈ {s \| OpenTheory.BinomialTail.binomCdf n (Open… | `ccd73887` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| OpenTh… | `82d70c19` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | v_Sample ∈ {s \| OpenTheory.BinomialTail.binomCdf n (Open… | `72cb43c7` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf k k_1 r = Polynomial.eva… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.count` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| OpenTh… | `b8ed0982` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.count` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| OpenTh… | `82d70c19` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.count` | OpenTheory.BinomialTail.count E v_Sample ≤ n | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.count` | {s \| OpenTheory.BinomialTail.count E s ≤ k} = ⋃ A ∈ {A \… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.cylinder` | (StatLean.StatisticalLearning.sampleLaw μ n).real (OpenTh… | `82d70c19` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.cylinder` | v_Sample ∈ OpenTheory.BinomialTail.cylinder E v_Finset ↔ … | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.measureReal_mem_Icc` | μ.real E ∈ Set.Icc 0 1 | `bfef2045` | 26 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.numErrors` | ↑(OpenTheory.BinomialTail.numErrors ℓ v_Sample x) = ↑n * … | `71926132` | 4 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.tailNumerator` | OpenTheory.BinomialTail.tailNumerator k k_1 k_2 k_3 = ∑ i… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.bad` | OpenTheory.DesignSampling.bad f r ⊆ {seed \| OpenTheory.B… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f ∈ Set.Icc 0 1 | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f = (OpenTheory.Design… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.poolRate` | (OpenTheory.DesignSampling.poolRate fun j => ¬f j) = 1 - … | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (⋃ j, OpenTheory.Desig… | `10a05080` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac {s \| OpenTheory.Desig… | `2d0d8399` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (OpenTheory.DesignSamp… | `4a0897b1` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (E ∪ E_1) ≤ OpenTheory… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac {s \| OpenTheory.Desig… | `8be1af8b` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.uniformPool` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Desig… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.uniformPool` | (OpenTheory.DesignSampling.uniformPool k).real {j \| f j}… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.IsCoupling` | OpenTheory.Probability.IsCoupling μ_1 μ (MeasureTheory.Me… | `eb5978de` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.IsCoupling` | OpenTheory.Probability.IsCoupling μ μ (MeasureTheory.Meas… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.IsCoupling` | OpenTheory.Probability.IsCoupling μ μ_1 (μ.prod μ_1) | `249118b2` | 16 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal \|(μ E).toReal - (μ_1 E).toReal\| ≤ OpenTh… | `a5d6bdda` | 5 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ = 0 | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 2 * (OpenTheory.Probability.tvDist μ μ_1).toReal ^ 2 ≤ (I… | `10b54b2e` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 2 * (OpenTheory.Probability.tvDist μ μ_1).toReal = Measur… | `249118b2` | 16 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | \|(μ E).toReal - (μ_1 E).toReal\| ≤ (OpenTheory.Probabili… | `58663d56` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist μ μ_1).toReal ≤ √((Informa… | `10b54b2e` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 ≤ ENNReal.ofReal √((I… | `10b54b2e` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_2 ≤ OpenTheory.Probabil… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 ≤ max (μ Set.univ) (μ… | `d44b8c6e`, `7db4c81b` | 5 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 1 - (OpenTheory.Probability.tvDist μ μ_1).toReal ≤ μ.real… | `3c92d055` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 2 * OpenTheory.Probability.tvDist μ μ_1 ≤ MeasureTheory.e… | `5438d6cf`, `516c3c00` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (r / 2) * (1 - OpenTheory.Probability.tvDi… | `ab23b55a` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (μ.bind ⇑κ) (μ_1.bind ⇑κ) ≤… | `dba1a500`, `de31730a` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (MeasureTheory.Measure.map … | `d4c42928` | 7 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 = OpenTheory.Probabil… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (2 * (OpenTheory.Probability.tvDist μ μ_1)… | `249118b2` | 16 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 ≤ 1 | `249118b2` | 16 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (r / 2) * (1 - OpenTheory.Probability.tvDi… | `17beba07` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\| ≤ (OpenTheory… | `4fb2d62c` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 ≠ ⊤ | `d44b8c6e`, `7db4c81b` | 5 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | e * (1 - OpenTheory.Probability.tvDist μ μ_1) ≤ ∫⁻ (ω : α… | `ec81427d` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 = 0 ↔ μ = μ_1 | `d44b8c6e`, `7db4c81b` | 5 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 1 - OpenTheory.Probability.tvDist μ μ_1 ≤ μ E + μ_1 Eᶜ | `3c92d055` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ_1 ≤ OpenTheory.Pr… | `170d6709` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ = 0 | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ_1 = OpenTheory.Pr… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ_1 ≤ e * OpenTheor… | `244f4099` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\| ≤ ↑c * (OpenT… | `315f089e` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | ENNReal.ofReal \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\… | `010f28fc`, `0cdf7143` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ_1 ≤ ∫⁻ (p : α × α… | `eb5978de` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2` | OpenTheory.Probability.wasserstein2 μ μ_1 = OpenTheory.Pr… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2` | OpenTheory.Probability.wasserstein2 μ μ = 0 | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2Sq` | OpenTheory.Probability.wasserstein2Sq μ μ = 0 | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2Sq` | OpenTheory.Probability.wasserstein2Sq μ μ_1 ≤ e ^ 2 * Ope… | `244f4099` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2Sq` | OpenTheory.Probability.wasserstein2Sq μ μ_1 ≤ ∫⁻ (p : α ×… | `eb5978de` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2Sq` | OpenTheory.Probability.wasserstein2Sq μ μ_1 = OpenTheory.… | `ddf1aff1` | 51 | — | 0 |
| `ctx_info_theory` | `Set.indicator` | ℓ x = {z \| ℓ x z = 1}.indicator 1 | `71926132` | 4 | — | 0 |
| `ctx_info_theory` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| StatLe… | `22c53ef2` | 0 | — | 0 |
| `ctx_info_theory` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk μ ℓ x = μ.real {z \| ℓ … | `ff2b3189` | 3 | — | 0 |
| `ctx_info_theory` | `bernsteinPolynomial` | Polynomial.derivative (∑ ν ∈ Finset.range (k_1 + 1), bern… | `ddf1aff1` | 51 | — | 0 |
| `ctx_instance_modularaddition` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability P | `bda573a2` | 0 | — | 0 |
| `ctx_instance_modularaddition` | `OpenTheory.Assumptions.Task.Deterministic` | OpenTheory.Assumptions.Task.Deterministic (OpenTheory.Ass… | `ecb04865` | 1 | — | 0 |
| `ctx_instance_modularaddition` | `OpenTheory.Assumptions.Task.Equivariant` | OpenTheory.Assumptions.Task.Equivariant (fun g x => (x.1 … | `b549df82` | 2 | — | 0 |
| `ctx_instance_modularaddition` | `OpenTheory.Assumptions.Task.GroupLaw` | OpenTheory.Assumptions.Task.GroupLaw (OpenTheory.Assumpti… | `b549df82` | 2 | — | 0 |
| `ctx_instance_modularaddition` | `OpenTheory.Assumptions.Task.Invariant` | OpenTheory.Assumptions.Task.Invariant (fun g x => (x.1 + … | `b549df82` | 2 | — | 0 |
| `ctx_instance_modularaddition` | `OpenTheory.Assumptions.Task.IsAddHom` | OpenTheory.Assumptions.Task.IsAddHom (OpenTheory.Assumpti… | `b549df82` | 2 | — | 0 |
| `ctx_instance_parity` | `OpenTheory.Assumptions.Task.Deterministic` | OpenTheory.Assumptions.Task.Deterministic (OpenTheory.Ass… | `dce88a07` | 0 | — | 0 |
| `ctx_instance_parity` | `OpenTheory.Assumptions.Task.FactorsThrough` | OpenTheory.Assumptions.Task.FactorsThrough (OpenTheory.As… | `dce88a07` | 0 | — | 0 |
| `ctx_instance_parity` | `OpenTheory.Assumptions.Task.IsAddHom` | OpenTheory.Assumptions.Task.IsAddHom (OpenTheory.Assumpti… | `dce88a07` | 0 | — | 0 |
| `ctx_instance_parity` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta v_Finset (OpenTheory.As… | `dce88a07` | 0 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous ((OpenTheory.Grammar.Properties.deepReluMlp k … | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous ((OpenTheory.Grammar.Zoo.residualMlp k k_1).ap… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous (f x) ∧ ∃ s, ∀ (x_1 : TorchLean.Tensor ℝ [k]),… | `e95af2a7` | 0 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous (f x) ∧ ∃ s, ∀ (x_1 : TorchLean.Tensor ℝ [k_1]… | `e2120546` | 0 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous ((OpenTheory.Grammar.Zoo.mlp k k_1 k_2).apply … | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous (f x) ∧ ∃ s, ∀ (x_1 : TorchLean.Tensor ℝ [k]),… | `faf85a73` | 0 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous ((OpenTheory.Grammar.Properties.deepReluMlpHea… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `HSMul.hSMul` | f x (r • v_Tensor) = r • f x v_Tensor | `9e002029`, `75fd658c`, `1b79d9a3` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ f_pop g_task κ₁ κ₂, Measurable f_pop ∧ MeasureTheory.Me… | `0bdc4087` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure ((∫⁻ (z : α × β), f z … | `c9b98d5c` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure ctx.swap.coupledDatase… | `2787662a` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure S | `ceb2a198`, `c9b98d5c`, `1f1147a8` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure ((1 - e) • P + e • Q) | `ceb2a198` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (ctx.prefixSampling k) | `31c0c637` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ActivationsAre` | OpenTheory.Assumptions.Architecture.ActivationsAre Activa… | `79cbc8f0` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ActivationsAre` | OpenTheory.Assumptions.Architecture.ActivationsAre Activa… | `07abf608` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ActivationsAre` | OpenTheory.Assumptions.Architecture.ActivationsAre v_Kind… | `9b1a164a` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ActivationsAre` | OpenTheory.Assumptions.Architecture.ActivationsAre v_Kind… | `639d7960` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ActivationsArePack` | OpenTheory.Assumptions.Architecture.ActivationsArePack Ac… | `04c8630d` | 1 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ActivationsIn` | OpenTheory.Assumptions.Architecture.ActivationsIn [v_Kind… | `a00dc0ca` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ActivationsInPack` | OpenTheory.Assumptions.Architecture.ActivationsInPack [v_… | `a2c8900e` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ActivationsInPack` | OpenTheory.Assumptions.Architecture.ActivationsInPack [Ac… | `8dfdb750` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ActivationsInPack` | OpenTheory.Assumptions.Architecture.ActivationsInPack [Ac… | `ba210b0f` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ArchitectureExactly` | OpenTheory.Assumptions.Architecture.ArchitectureExactly v… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ArchitectureExactlyPack` | OpenTheory.Assumptions.Architecture.ArchitectureExactlyPa… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | OpenTheory.Assumptions.Architecture.ArchitectureIs v_Arch… | `f4d73839` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ArchitectureIsPack` | OpenTheory.Assumptions.Architecture.ArchitectureIsPack v_… | `6c962d84` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.CausalAttention` | OpenTheory.Assumptions.Architecture.CausalAttention (Open… | `8fb58b9f` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.DepthLE` | OpenTheory.Assumptions.Architecture.DepthLE 2 (OpenTheory… | `79cbc8f0` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.HasResidual` | OpenTheory.Assumptions.Architecture.HasResidual (OpenTheo… | `f9460687` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.HeadsEq` | OpenTheory.Assumptions.Architecture.HeadsEq k_2 (OpenTheo… | `07abf608` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.HeadsEq` | OpenTheory.Assumptions.Architecture.HeadsEq 1 v_Arch f | `76b3b5bd` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.HeadsEqPack` | OpenTheory.Assumptions.Architecture.HeadsEqPack k_2 (Open… | `e8bd8cf6` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.HeadsEqPack` | OpenTheory.Assumptions.Architecture.HeadsEqPack 1 v_Arch f | `4456aee4` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.HeadsLE` | OpenTheory.Assumptions.Architecture.HeadsLE k v_Arch f | `eacaf15d` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.HeadsLEPack` | OpenTheory.Assumptions.Architecture.HeadsLEPack k v_Arch f | `199fd40c` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.Recurrent` | OpenTheory.Assumptions.Architecture.Recurrent (OpenTheory… | `e89a58af` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.TorchMLP` | OpenTheory.Assumptions.Architecture.TorchMLP f ↔ OpenTheo… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesActivation` | OpenTheory.Assumptions.Architecture.UsesActivation v_Kind… | `a00dc0ca` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesActivationPack` | OpenTheory.Assumptions.Architecture.UsesActivationPack v_… | `a2c8900e` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesAttention` | ¬OpenTheory.Assumptions.Architecture.UsesAttention (OpenT… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesAttention` | OpenTheory.Assumptions.Architecture.UsesAttention (OpenTh… | `f764b17f` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesAttention` | OpenTheory.Assumptions.Architecture.UsesAttention v_Arch f | `eacaf15d`, `261281ba` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesAttentionPack` | OpenTheory.Assumptions.Architecture.UsesAttentionPack v_A… | `928819ed`, `199fd40c` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.WidthLE` | OpenTheory.Assumptions.Architecture.WidthLE (max k (max k… | `79cbc8f0` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Setting.law` | ctx.left.law = ctx.right.law | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.InBox` | (∃ x, OpenTheory.Exact.InBox v_Box x) ∧ ∀ (x : TorchLean.… | `6f63a507` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.InBox` | OpenTheory.Exact.InBox (OpenTheory.OnRegion.ball v_List v… | `b5f3b694` | 1 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.Net.eval` | (OpenTheory.Exact.reluMLP k [k_1] k_2).eval ((v_LinearPar… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.CoupledContext.swap` | ctx.swap.swap = ctx | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.PairedContext.left` | (OpenTheory.Generative.PairedContext.ofSettingWithAlgorit… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.PairedContext.right` | (OpenTheory.Generative.PairedContext.ofSettingWithAlgorit… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.SaddleContext.maximinVal` | ctx.maximinVal ≤ ctx.minimaxVal | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.StreamContext.regret` | ctx.regret f k x = 0 | `3c80a205` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.apply` | (OpenTheory.Grammar.Properties.deepReluMlp k k_1).apply (… | `300a22a5` | 1 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.apply` | (OpenTheory.Grammar.Properties.deepReluMlpHead k k_1 k_2)… | `f24b2c4e` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.apply` | (OpenTheory.Grammar.Properties.reluLayer k).apply (OpenTh… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (NN.GraphSpec.Models.ml… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine (f ∘ g) | `9dd78bbf` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine v_MLP.res… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine (Spec.lin… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine id | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ⇑v_Affine… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ⇑v_Linear… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine Activatio… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine v_MLP.for… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine fun x => … | `9dd78bbf` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous (Sp… | `dd4b9c60` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous v_M… | `7be2a7b1` | 1 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ⇑v_… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous fun… | `21efc118` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `effc1ea3` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous (f … | `21efc118` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous id | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `5138a956` | 1 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `7fedef9c` | 3 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `bfbe5c85` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous Act… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `bfbe5c85` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous v_M… | `8f07a478` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.affineMapAdd` | (OpenTheory.Grammar.Properties.affineMapAdd v_AffineMap v… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.linearAffineMap` | (OpenTheory.Grammar.Properties.linearAffineMap v_LinearSp… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.matVecMulLinearMap` | (OpenTheory.Grammar.Properties.matVecMulLinearMap v_Tenso… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Zoo.torchMlpParams` | OpenTheory.Grammar.Zoo.torchMlpParams (OpenTheory.Assumpt… | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Predicts` | OpenTheory.Predicts (v_Net.eval v_Params v_Tensor) v_Fin | `0ea6f8c4` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Predicts` | OpenTheory.Predicts v_Tensor v_Fin | `92298b22` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Sound` | OpenTheory.Sound (MeasureTheory.Measure.dirac ()) (fun x … | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Sound` | OpenTheory.Sound (MeasureTheory.Measure.dirac ()) (fun x … | `998a6efd` | 51 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Torch.MLP.forward` | { first := { weights := r • v_MLP.first.weights, bias := … | `447248b1` | 0 | — | 0 |
| `ctx_l3_contexts` | `Spec.matVecMulSpec` | Spec.matVecMulSpec (r • v_Tensor) v_Tensor_1 = r • Spec.m… | `998a6efd` | 51 | — | 0 |
| `ctx_setting_bridge_near` | `Continuous` | ∃ g, ∃ (hg : Measurable g), ¬Continuous g ∧ ∀ (n : ℕ) (φ … | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `HSMul.hSMul` | ∫⁻ (x : α), f x ∂μ = ∫⁻ (x_6 : α), (∑ g, f (g • x_6)) * (… | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `Inter.inter` | (μ.prod μ_1) {p \| f p.1 ∧ g p.2 ∧ s ∉ OpenTheory.Assumpt… | `689a594c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `LipschitzWith` | ∃ g, ∃ (hg : Measurable g), (∀ (L' : NNReal), ¬LipschitzW… | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | Measurable (OpenTheory.Bridge.Invariance.plurality γ f) | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ f, Measurable f ∧ MeasureTheory.Measure.map f MeasureTh… | `16aa3ed4` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ f_init f_pol f_env f_upd, Measurable f_init ∧ MeasureTh… | `b2d33d78` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | Measurable fun x_2 => ↑{g \| x_2 ∈ f g}.card | `06dd3e76` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ g, Measurable g ∧ f =ᵐ[μ] g ∧ ¬Continuous g | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ F, Measurable F ∧ MeasureTheory.Measure.map F MeasureTh… | `504098ad` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ g, Measurable (Function.uncurry g) ∧ ∀ (x_4 : α), Measu… | `f0532c22` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ g, Measurable g ∧ f =ᵐ[μ] g ∧ ∀ (L : NNReal), ¬Lipschit… | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | Measurable (OpenTheory.Bridge.exampleSetting.pointLoss ()) | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | Measurable fun ρ => StatLean.StatisticalLearning.sampleLa… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ prompt κ, MeasureTheory.IsProbabilityMeasure prompt ∧ (… | `504098ad` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ P_1 κ f g, MeasureTheory.IsProbabilityMeasure P_1 ∧ Pro… | `1cb2518f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ prompt κ f_prompt g_next, MeasureTheory.IsProbabilityMe… | `504098ad` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.law | `1aefffe4` | 3 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.Measure.bind` | S.bind (OpenTheory.Assumptions.Sampling.labelled (Probabi… | `fef61a97`, `282e7f2b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.Measure.prod` | (μ.prod μ_1) E_2 ≤ e + e_1 | `0ab8143e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.SMulInvariantMeasure` | MeasureTheory.SMulInvariantMeasure (Equiv.Perm α)ᵈᵐᵃ (α →… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.SMulInvariantMeasure` | MeasureTheory.SMulInvariantMeasure (Equiv.Perm α)ᵈᵐᵃ (α →… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `Nonempty` | Nonempty γ | `c75706b4` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | OpenTheory.Assumptions.Architecture.ArchitectureIs v_Arch… | `efb375fb` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.DepthLE` | OpenTheory.Assumptions.Architecture.DepthLE k v_Arch f ∧ … | `0b23d15a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.Realizes` | OpenTheory.Assumptions.Architecture.Realizes OpenTheory.B… | `4484659b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.Realizes` | OpenTheory.Assumptions.Architecture.Realizes OpenTheory.B… | `d86dd026` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `3424c0cc` | 4 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `f3fd7056` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `4880626d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `f3fd7056` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Near` | s ∈ OpenTheory.Assumptions.Near 0 {g \| OpenTheory.Assump… | `2291021e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Near` | OpenTheory.Assumptions.Near e E ⊆ OpenTheory.Assumptions.… | `f9d94fc4` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Near` | OpenTheory.Assumptions.Near e E ⊆ OpenTheory.Assumptions.… | `027029f6` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Near` | OpenTheory.Assumptions.Near ⊤ E = {s \| ∃ f, OpenTheory.A… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.NearPopulation` | OpenTheory.Assumptions.NearPopulation v_TestClass_1 e E ⊆… | `2e25bc1a` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.NearPopulation` | OpenTheory.Assumptions.NearPopulation v_TestClass e E ⊆ O… | `f9d94fc4` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | `f4a705b7` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Population.Gaussian` | OpenTheory.Assumptions.Population.Gaussian μ | `4b3a17fd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | ∫⁻ (d : Fin n → α × β), A d ∂S ≤ e | `2bb0c98d` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.labelled` | OpenTheory.Assumptions.Sampling.labelled (ProbabilityTheo… | `074cafd0` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.empRisk` | s.sampling {S \| s.empRisk S x ≤ r_1 ∧ r < s.risk x} ≤ EN… | `f746e1b1` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.pointLoss` | s.pointLoss x v_Prod ∈ Set.Icc 0 1 | `d7c80800` | 9 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.pointLoss` | (OpenTheory.Bridge.retask s hg).pointLoss = s.pointLoss | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.population` | {s \| s.population ∈ E ∧ MeasureTheory.IsFiniteMeasure s.… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.population` | (OpenTheory.Bridge.retask s hg).population = s.population | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk x ≤ s.risk y + r + 2 * r_1 * e.toReal | `d6d7532f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk x = (OpenTheory.Assumptions.taskDist s.population … | `84482fea` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {S \| r + 2 * √(Real.log (2 * ↑(Fintype.card γ… | `eb6fb592` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | \|s.risk x - s_1.risk x\| ≤ r * (OpenTheory.Assumptions.t… | `1b4bb6cb` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk x = ∫ (x_6 : α), s.loss (s.model x x_6) (f x_6) ∂s… | `7b43c4c7`, `267cee9e` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {S \| r + 2 * r_1 < s.risk (A S)} ≤ ENNReal.of… | `925b0ce1` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk x ≤ r + r_1 * e.toReal | `e45d558b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.sampling` | s_1.sampling E ≤ e + e_1 | `0eaaa52b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Deterministic` | ∃ f, OpenTheory.Assumptions.Task.Deterministic s.task f ∧… | `d8890dc0` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.GroupLaw` | ∃ g, OpenTheory.Assumptions.Task.GroupLaw ⇑g ∧ OpenTheory… | `40764b76` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.IsAddHom` | ∃ g, OpenTheory.Assumptions.Task.IsAddHom ⇑g ∧ (∀ (x_3 : … | `d4bdc4f9` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.IsAddHom` | ∃ g, OpenTheory.Assumptions.Task.IsAddHom ⇑g ∧ OpenTheory… | `c140c74f` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.IsAddHom` | OpenTheory.Assumptions.Task.IsAddHom (OpenTheory.Bridge.D… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta v_Finset fun x => f (Op… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Junta` | ∃ g, OpenTheory.Assumptions.Task.Junta v_Finset g ∧ OpenT… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Junta` | ∃ g, OpenTheory.Assumptions.Task.Junta v_Finset g ∧ OpenT… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.TaskIn` | OpenTheory.Assumptions.TaskIn E ⊆ OpenTheory.Assumptions.… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.TaskIn` | OpenTheory.Assumptions.TaskIn E ⊆ OpenTheory.Assumptions.… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.TaskIn` | ∃ s' ∈ OpenTheory.Assumptions.TaskIn E, s'.population = s… | `0c481352` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.dataLaw` | StatLean.StatisticalLearning.sampleLaw (OpenTheory.Assump… | `4c0b69d6` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f E ≤ OpenTheory.Assum… | `c05ac4fe` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet S f (OpenTheory.Bridge.s… | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet (ProbabilityTheory.unifo… | `7005abad` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f (OpenTheory.Bridge.I… | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet (ProbabilityTheory.unifo… | `f47c8412` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f E ≤ OpenTheory.Assum… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 = OpenTh… | `78fdb22b` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_2 ≤ OpenTh… | `2f3bca6a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 ≤ OpenTh… | `a5c7cd84` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | ENNReal.ofReal \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\… | `3380d9dd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ = 0 | `da9839fb` | 8 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 ≤ ENNRea… | `78fdb22b` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 ≤ ENNRea… | `110db791` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 = 0 ↔ ∀ … | `78fdb22b` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | ENNReal.ofReal \|μ.real Set.univ - μ_1.real Set.univ\| ≤ … | `3e05caf6` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | μ_1 E ≤ e + OpenTheory.Assumptions.ipmDist v_TestClass μ … | `90646aae` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 ≠ ⊤ | `78fdb22b` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f g = 0 ↔ f =ᵐ[μ] g | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist (ProbabilityTheory.unifor… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f g = OpenTheory.Assump… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f g ≤ 1 | `11aa4778` | 17 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | ∃ g ∈ E, OpenTheory.Assumptions.taskDist μ f g < e | `286c74fa` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | ENNReal.ofReal ((OpenTheory.Assumptions.taskDist s.popula… | `8feaaa87` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f f = 0 | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f f_2 ≤ OpenTheory.Assu… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.binomCdf` | s.sampling {S \| OpenTheory.BinomialTail.binomCdf n (Open… | `b6d5393d` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.count` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| ↑n * (… | `0add7b58` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.count` | OpenTheory.BinomialTail.count E v_Sample + OpenTheory.Bin… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.count` | ↑(OpenTheory.BinomialTail.count E v_Sample) = ∑ i, E.indi… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.count` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| ↑(Open… | `0add7b58` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw ((ProbabilityTheo… | `5a581d6a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| OpenT… | `e2298d24` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ_1 n) {qs \| ∃ k… | `603f3f91` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `a8efabac` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Bridg… | `7a1ce3a7` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| OpenT… | `6b5c574b`, `aba573b4`, `89ace6a9` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `4b889c6a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | have η := (3 - √5) / 2 * (r + r_1); have gap := 2 * √(Rea… | `a8efabac` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (OpenTheory.Bridge.Demo.groupLawQueryLaw p k) {qs \| Open… | `d7e07f7e` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| OpenT… | `89ace6a9` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `d23336d6` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw ((MeasureTheory.M… | `7a1ce3a7` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `c2f9cfc8` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `45eb1055` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| ¬Open… | `77700517` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw μ n_1).prod s.sa… | `325564f3` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `ec59cfa4` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| ¬Open… | `8dd75397` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | OpenTheory.Bridge.Accepts f g r f_2 | `24614be5` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `8c9ca606` | 3 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `5bfba9a2` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (S.prod (Probabil… | `6521bc6e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ_1 n) {qs \| Ope… | `81ba5e40` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.FirstAccepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `9230a03b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.FirstAccepts` | ((StatLean.StatisticalLearning.sampleLaw μ n_1).prod s.sa… | `9a6690e7` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.card_params` | Fintype.card (Fin k → ZMod 2) = 2 ^ k | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.pairLinear` | OpenTheory.Bridge.Demo.pairLinear (1, 1) = OpenTheory.Ass… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.parity` | (OpenTheory.Bridge.Demo.parity fun i => if i ∈ v_Finset t… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` | μ_1 E ≤ e + e_1 | `aef049a2` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.orbitCount` | ∃ y, ∀ (y' : β), OpenTheory.Bridge.Invariance.orbitCount … | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.orbitCount` | OpenTheory.Bridge.Invariance.orbitCount γ f x y ≤ OpenThe… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.orbitCount` | OpenTheory.Bridge.Invariance.orbitCount γ f (x • y) = Ope… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.pick` | OpenTheory.Bridge.Invariance.pick f x = OpenTheory.Bridge… | `951fd2dc` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.plurality` | OpenTheory.Bridge.Invariance.plurality γ f (x • y) = Open… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.plurality` | OpenTheory.Bridge.Invariance.plurality γ f ∈ OpenTheory.B… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Junta.flipAt` | OpenTheory.Bridge.Junta.flipAt x (OpenTheory.Bridge.Junta… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Junta.flipRej` | 0 ≤ OpenTheory.Bridge.Junta.flipRej v_Finset f | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Junta.flipRej` | OpenTheory.Bridge.Junta.flipRej v_Finset f = 0 | `8651af9f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Junta.flipRej` | OpenTheory.Bridge.Junta.flipRej v_Finset f = 0 ↔ OpenTheo… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Linearity.rej` | OpenTheory.Bridge.Linearity.rej f = 0 | `d86dd026` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LinearityZMod.rej` | OpenTheory.Bridge.LinearityZMod.rej f = 0 | `d86dd026` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LinearityZMod.rej` | OpenTheory.Bridge.LinearityZMod.rej (OpenTheory.Assumptio… | `1f30155e` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Lipschitz.lipschitzSet` | ∃ g ∈ OpenTheory.Bridge.Lipschitz.lipschitzSet α c, {x \|… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e_1 | `731375a2` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal μ (OpenTheory.Bridge.Inva… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `c140c74f` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal S (S.prod (ProbabilityThe… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E_1 e | `b771804a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `add01b39` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.RetaskBound` | s ∈ OpenTheory.Bridge.RetaskBound E x r | `2dd0812d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Sampling.Accepts` | (OpenTheory.Bridge.Sampling.twoSampleLaw μ μ_1 k) {x_3 \|… | `01dcd08c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Sampling.Accepts` | (OpenTheory.Bridge.Sampling.twoSampleLaw μ μ_1 k) {x \| ¬… | `3d6fffbf` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleLoss` | OpenTheory.Bridge.exampleLoss u u = 0 | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleLoss` | 0 ≤ OpenTheory.Bridge.exampleLoss u u_1 ∧ OpenTheory.Brid… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∈ OpenTheory.Assumptions… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∈ OpenTheory.Bridge.Risk… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∉ OpenTheory.Assumptions… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∈ OpenTheory.Assumptions… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∈ OpenTheory.Bridge.Reta… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.flipCheck` | OpenTheory.Bridge.flipCheck v_Finset f v_Prod | `8651af9f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.invarianceCheck` | OpenTheory.Bridge.invarianceCheck f g v_Prod | `f0cad1fe` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.juntaCheck` | OpenTheory.Bridge.juntaCheck v_Finset f v_Prod | `8651af9f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.linearityCheck` | OpenTheory.Bridge.linearityCheck f v_Prod | `d86dd026` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.lipschitzCheck` | OpenTheory.Bridge.lipschitzCheck c f v_Prod | `ea44adcb` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej (ProbabilityTheory.uniformOn Set.un… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej μ f g = 0 | `1a51e12f` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej (ProbabilityTheory.uniformOn Set.un… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej (ProbabilityTheory.uniformOn Set.un… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej (OpenTheory.Bridge.Invariance.query… | `10cde306` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.retask` | OpenTheory.Bridge.retask s hg ∈ OpenTheory.Assumptions.Ta… | `bdf610ae` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.symmetryCheck` | OpenTheory.Bridge.symmetryCheck f v_Prod | `666814db` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.SubadditiveCost.costXZ` | v_SubadditiveCost.costXZ (g ∘ f) ≤ k_1 + k | `f79b141a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ∃ κ h, (∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (… | `504098ad` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ∃ κ, (∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (κ … | `504098ad` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ∃ P_1 κ, ProbabilityTheory.IsMarkovKernel κ ∧ OpenTheory.… | `a2e8d7f5` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Assumptions.… | `1f30155e` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel κ | `02987379` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.uniformOn` | (ProbabilityTheory.uniformOn Set.univ) {x \| f x} = ENNRe… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.uniformOn` | (ProbabilityTheory.uniformOn Set.univ) {g \| f g} = ↑(Fin… | `1164bac7` | 106 | — | 0 |
| `ctx_setting_bridge_near` | `Set.Nonempty` | E.Nonempty | `6b9d319a` | 4 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | ENNReal.ofReal \|StatLean.StatisticalLearning.risk μ ℓ x … | `88cb09c7` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | 1 - 4 * ↑v_Finset.card * ENNReal.ofReal (Real.exp (-2 * ↑… | `01dcd08c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ZMod.commRing` | f + f = 0 | `1164bac7` | 106 | — | 0 |
| `ctx_setting_iid` | `AEMeasurable` | AEMeasurable f μ | `b6c9e255` | 0 | — | 0 |
| `ctx_setting_iid` | `ConvexOn` | ConvexOn ℝ (Set.Icc 0 1) (OpenTheory.PACBayes.catoni r) | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Finset.filter` | {i \| OpenTheory.PoolRate.bitsOf k k_1 i = true}.card = ∑… | `e872e7fa` | 0 | — | 0 |
| `ctx_setting_iid` | `Function.Bijective` | Function.Bijective ⇑(OpenTheory.Ridge.hessian v_Continuou… | `20014c4b` | 5 | — | 0 |
| `ctx_setting_iid` | `Function.Injective` | Function.Injective (Fin.natAdd k) | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `HShiftRight.hShiftRight` | k < 2 ^ k_1 | `3e528a2e` | 0 | — | 0 |
| `ctx_setting_iid` | `IsCompact` | ∃ models, (∀ g ∈ models, g ∈ E) ∧ ∀ h ∈ E, ∃ g ∈ models, … | `bbf0c45d` | 0 | — | 0 |
| `ctx_setting_iid` | `LinearMap.IsSymmetric` | (↑(OpenTheory.Ridge.hessian v_ContinuousLinearMap r r_1))… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Measurable` | Measurable (OpenTheory.QuantizedMLP.classificationLoss v_… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `MeasurableSingletonClass` | MeasurableSingletonClass OpenTheory.QuantizedMLP.Observat… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.AEStronglyMeasurable` | MeasureTheory.AEStronglyMeasurable f μ | `2dbc8f5e` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (ℓ x) μ | `0643eb4d` | 2 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (s.pointLoss x) s.law | `adb48a43` | 1 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun s => Real.exp (r - r_1 * ∑ … | `0643eb4d` | 2 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure μ | `2edc762d` | 6 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | ∃ ρ, MeasureTheory.IsProbabilityMeasure ρ ∧ OpenTheory.As… | `b1e4d40e` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `58072b83` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.sampling | `8d8c07ee` | 11 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `27e5af89` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `27e5af89` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Assumption… | `232e4966` | 8 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.law | `848a163d` | 0 | `78b64eed`, `f89b157f` | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure ((ProbabilityTheory.un… | `a97a44b7` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Measure.map` | MeasureTheory.Measure.map (Function.eval v_Fin) (MeasureT… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Module.finrank` | Module.finrank ℝ ↥(↑v_ContinuousLinearMap).range ≤ k | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Module.finrank` | Module.finrank ℝ ↥(↑v_ContinuousLinearMap).range ≤ k_1 | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Module.finrank` | Module.finrank ℝ (OpenTheory.Parameters k) = k | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ‖v_Parameters_1 - OpenTheory.BallCover.radialProj r v_Par… | `4ef4d064` | 0 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ‖OpenTheory.BallCover.radialProj r v_Parameters‖ ≤ r | `2dbda10a` | 44 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ∃ models, (∀ g ∈ models, ‖g‖ ≤ r) ∧ models.card ≤ (OpenTh… | `20014c4b` | 5 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ‖x - x_2✝‖ ^ 2 ≤ 2 * ‖y - x_2✝‖ ^ 2 + 2 * r ^ 2 | `5da47738` | 0 | — | 0 |
| `ctx_setting_iid` | `OfScientific.ofScientific` | Real.log (1 / (1 / 20 / 8)) ≤ 3 + 3 * 0.6931471808 | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.ActivationFunction.σ` | ∃ L, \|v_ActivationFunction.σ (OpenTheory.dotProduct f g)… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.ActivationFunction.σ` | \|v_ActivationFunction.σ (OpenTheory.dotProduct f g) - v_… | `4c30d3e1` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Algorithm.Deterministic` | v_Algorithm.Deterministic fun x_3 d => Optim.GD.step r (f… | `c9555c0f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.CountableClass` | OpenTheory.Assumptions.Architecture.CountableClass f | `47dbce2d` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.CountableClass` | OpenTheory.Assumptions.Architecture.CountableClass s.model | `6fbc825a` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.EpsilonSampling` | OpenTheory.Assumptions.Architecture.EpsilonSampling 0 r f | `85affa58` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.FiniteClass` | OpenTheory.Assumptions.Architecture.FiniteClass OpenTheor… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.FiniteClass` | OpenTheory.Assumptions.Architecture.FiniteClass (OpenTheo… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.MinP` | OpenTheory.Assumptions.Architecture.MinP 0 r f | `85affa58` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.TopK` | OpenTheory.Assumptions.Architecture.TopK (Fintype.card α)… | `85affa58` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.TopK` | OpenTheory.Assumptions.Architecture.TopK 1 r f | `5a8fe712` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | `42658c85` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 (OpenTheory.Ge… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | `a2eb12b2` | 6 | `615a09fc` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 OpenTheory.Gen… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Nonneg` | OpenTheory.Assumptions.Objective.Nonneg s.loss | `60f46753` | 13 | `615a09fc` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Nonneg` | OpenTheory.Assumptions.Objective.Nonneg ℓ | `39e76167`, `7323d31a` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.ZeroOne` | OpenTheory.Assumptions.Objective.ZeroOne (OpenTheory.Gene… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.ZeroOne` | OpenTheory.Assumptions.Objective.ZeroOne OpenTheory.Gener… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Population.FiniteSupport` | OpenTheory.Assumptions.Population.FiniteSupport μ | `147816c2`, `81b6a464` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability μ | `a4c892bf` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability s.population | `43bf61ac` | 1 | `b7129ad9` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.Contaminated` | OpenTheory.Assumptions.Sampling.Contaminated P Q 0 S ↔ Op… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.Exchangeable` | OpenTheory.Assumptions.Sampling.Exchangeable S | `343bc804` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID P (OpenTheory.Assumpt… | `60300bf7` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID (OpenTheory.Generativ… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID P S ↔ S = OpenTheory.… | `60300bf7` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID OpenTheory.Generative… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID P S ↔ OpenTheory.Assu… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.MDependent` | OpenTheory.Assumptions.Sampling.MDependent k S | `343bc804` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.Stationary` | OpenTheory.Assumptions.Sampling.Stationary S | `343bc804` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.bayesRisk` | s.bayesRisk ≤ 0 | `38ef615f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.law` | s.law = s_1.law | `02804eac` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.pointLoss` | s.pointLoss x v_Prod ∈ Set.Icc 0 1 | `a2eb12b2` | 6 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.pointLoss` | s.pointLoss x v_Prod = 0 ∨ s.pointLoss x v_Prod = 1 | `a2eb12b2` | 6 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d \| 4 * A_1 d + 6 * √(2 * Real.log (2 / r_1)… | `7847087e` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d \| ∃ θ, 2 * r + √(2 * Real.log (1 / r_1) / … | `b10e7dc0` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.risk x ≤ s.excessRisk x | `38ef615f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d \| ∃ θ, r < \|s.empRisk d θ - s.risk θ\|} ≤… | `01a81926` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d \| ∃ θ, r < \|s.empRisk d θ - s.risk θ\|} ≤… | `4cfd86c8` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.task` | ⇑s.task =ᵐ[s.population] ⇑s_1.task | `667f1112` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BallCover.axisCoord` | ∃ i, \|r_1 - OpenTheory.BallCover.axisCoord r k i\| ≤ 2 *… | `5204f5d6` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BallCover.coverAxis` | OpenTheory.BallCover.coverAxis r r_1 k ≤ OpenTheory.BallC… | `16ad36b0` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BallCover.coverAxis` | (OpenTheory.BallCover.coverAxis r r_1 (k * k_1) + 1) ^ (k… | `2608f410` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf k k_1 (↑k_2 / ↑k_3) ≤ 1 … | `8f5b7e27` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.count` | s.sampling {d \| OpenTheory.BinomialTail.count E d ≤ k} =… | `26a1c275` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.numErrors` | OpenTheory.BinomialTail.numErrors (OpenTheory.QuantizedML… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.numErrors` | s.sampling {d \| OpenTheory.BinomialTail.numErrors s.poin… | `641bcd9c` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | (StatLean.StatisticalLearning.sampleLaw μ n) (OpenTheory.… | `e98af05f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | s.sampling (OpenTheory.BinomialTail.occamEvent s.pointLos… | `9e0aabbf` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | v_Sample ∈ OpenTheory.BinomialTail.occamEvent ℓ μ f n r_1 | `dab75afe` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Checks.hornerState` | OpenTheory.Checks.hornerState k k_1 k_2 k_3 = (k_3, k.cho… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Checks.popTree` | OpenTheory.Checks.popTree k k_1 = ∑ i ∈ Finset.range (64 … | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Checks.popWord` | OpenTheory.Checks.popWord k k_1 = ∑ i ∈ Finset.range k, i… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Checks.tailFast` | OpenTheory.Checks.tailFast k k_1 k_2 k_3 = OpenTheory.Bin… | `6e175879` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Dataset.empiricalRisk` | v_Dataset.empiricalRisk (ℓ x) ℓ_1 = empiricalRisk k (supe… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f = ↑{j \| f j}.card /… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f ≤ r + r_1 + r_2 - 1 … | `4ee136f7` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f ≤ r + r_1 ∨ f_2 ∈ Op… | `1b87026c` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f ≤ r ∨ g ∈ OpenTheory… | `828fa675` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (OpenTheory.JudgedRate… | `9f0e68e8` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (OpenTheory.RateGap.ba… | `49cdcdf9` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.FormWF` | OpenTheory.Generative.FormWF OpenTheory.Generative.sig₀ O… | `f8f53679` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.NativeRegionInconsistent` | OpenTheory.Generative.NativeRegionInconsistent {s \| Open… | `decb3e24` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.NativeRegionInconsistent` | OpenTheory.Generative.NativeRegionInconsistent {s \| Open… | `e65b3c8d` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.RepMixin.intervene` | v_RepMixin.intervene id x y = v_RepMixin.head x (v_RepMix… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ennClassRisk` | OpenTheory.Generative.ennClassRisk s ≤ 1 | `adb48a43` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ennRisk` | OpenTheory.Generative.ennRisk s x = ENNReal.ofReal (s.ris… | `6cf6cbea` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ge1_implies_pos` | 0 < k | `cd816290` | 8 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ge2_implies_ge1` | 1 ≤ k | `ffc8f567` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ge5_implies_ge2` | 2 ≤ k | `2a15cf0a`, `098d5ee5` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.pos_real_implies_nonneg` | 0 ≤ r | `9fdb8342`, `5c26cdcd` | 13 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.seqRolloutLaw` | OpenTheory.Generative.seqRolloutLaw S v_SeqChain = S | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.HeldOut.Claim` | OpenTheory.HeldOut.Claim ℓ x v_Sample k r r_1 | `1449d95d` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.HeldOut.Claim` | OpenTheory.HeldOut.Claim (OpenTheory.QuantizedMLP.classif… | `771dd947` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.IsRademacherSignVec` | OpenTheory.IsRademacherSignVec fun i => -f i | `6c417163` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.IsRademacherSignVec` | \|f v_Fin\| = 1 | `6c417163` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.IsRademacherVec` | OpenTheory.IsRademacherVec fun i => -f i | `48bea34b` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.IsRademacherVec` | OpenTheory.IsRademacherVec f | `6c417163` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.MLPBatchTrajectory.unflatten` | OpenTheory.MLPBatchTrajectory.unflatten (v_Parameters - v… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Observable.mean` | (OpenTheory.Observable.property (OpenTheory.RateGap.pairE… | `baa346e9` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Observable.mean` | (OpenTheory.Observable.property (OpenTheory.RateGap.pairE… | `baa346e9` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist f | `73210506` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist (OpenTheory.PACBayes.dirac x) | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist (OpenTheory.PACBayes.prodDist … | `6a09c2fa` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist (OpenTheory.PACBayes.uniformOn… | `a697cffc` | 5 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.badEvent` | s.sampling (OpenTheory.PACBayes.badEvent s.pointLoss s.la… | `d67ba512` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.badEvent` | (StatLean.StatisticalLearning.sampleLaw μ n) (OpenTheory.… | `69b3bca9` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.catoni` | ∫ (s : StatLean.StatisticalLearning.Sample α n), Real.exp… | `0643eb4d` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.catoni` | OpenTheory.PACBayes.catoni r r_1 ≤ r_2 ↔ r_1 ≤ (1 - Real.… | `e5e646af` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.catoni` | r_2 ≤ (1 - 1 / r_3) / (1 - 1 / r_4) | `b87c584a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.catoni_base_pos` | 0 < 1 - (1 - Real.exp (-r)) * r_1 | `859ab390` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.exp_neg_mul_le` | Real.exp (-r * r_1) ≤ 1 - (1 - Real.exp (-r)) * r_1 | `859ab390` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.expect` | OpenTheory.PACBayes.expect f f_2 ≤ OpenTheory.PACBayes.kl… | `598a5710` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.expect` | OpenTheory.PACBayes.expect (OpenTheory.PACBayes.dirac x) … | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.uniformOn v_F… | `40505403` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.dirac v_Code)… | `ffc8f567` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.dirac x) f = … | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.prodDist ℓ) (… | `a58d8ea1` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.prodDist` | 0 < OpenTheory.PACBayes.prodDist ℓ f | `14ef2ac9` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.prodDist` | ∑ h, OpenTheory.PACBayes.prodDist ℓ h = ∏ i, ∑ v, ℓ i v | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.prodDist` | ∑ h, OpenTheory.PACBayes.prodDist ℓ h * f (h v_Fin) = ∑ v… | `6c191b56` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.prodDist` | ℓ v_Fin (f v_Fin) ≠ 0 | `9d79ee01` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.sum_loss_mem` | ∑ i, ℓ x (v_Sample i) ∈ Set.Icc 0 ↑n | `d186a706` | 3 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.uniformOn` | v_Fin ∈ v_Finset | `1986a74d` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Parameters` | \|inner ℝ v_Parameters v_Prod.1 - v_Prod.2\| ≤ 2 * r * r_… | `4c551b1d` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s \| OpenTheory.Assumpti… | `c8aaf34a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | ¬OpenTheory.Pillars.Identifiable {s \| OpenTheory.Assumpt… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s \| OpenTheory.Assumpti… | `51dc8589` | 15 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s \| OpenTheory.Assumpti… | `51dc8589` | 15 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Universal` | OpenTheory.Pillars.Universal {s \| OpenTheory.Assumptions… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PoolRate.Claim` | OpenTheory.PoolRate.Claim (OpenTheory.PoolRate.bitsOf k k… | `4a1ebfc3` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PoolRate.Claim` | OpenTheory.PoolRate.Claim f k_1 (↑k_2 / ↑k_3) (1 / ↑k_4) | `ab0fe06a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.IntegrableLoss` | v_Population.IntegrableLoss (OpenTheory.predictionError f… | `97c8d58e` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.IntegrableLoss` | v_Population.IntegrableLoss (ℓ x) | `27517dfc` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.IntegrableLoss` | v_Population.IntegrableLoss f ∧ v_Population.risk f ≤ v_P… | `2809c84a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | \|v_Population.risk f - v_Population.risk g\| ≤ r | `64c5da7b` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | v_Population.risk (ℓ x) = populationRisk ℓ v_Population.l… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `0ba254a1` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `f1fcc01f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | v_Population.risk (supervisedLossClass ℓ ℓ_1 x) - v_Popul… | `daeddf55` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `91d58a30` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `9cd1a027` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `2bfe472c` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centre_mass_pos` | 0 < 1 - 3 / 2 ^ k | `ffc8f567` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centredPrior` | 0 < OpenTheory.QuantizedMLP.centredPrior k v_Code v_Code_1 | `ffc8f567` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centredPrior` | ∑ h, OpenTheory.QuantizedMLP.centredPrior k v_Code h = 1 | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centredWeight` | 0 < OpenTheory.QuantizedMLP.centredWeight k v_Code v_Fin … | `ffc8f567` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centredWeight` | ∑ v, OpenTheory.QuantizedMLP.centredWeight k v_Code v_Fin… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.classificationLoss` | OpenTheory.QuantizedMLP.classificationLoss v_Arch v_Code … | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.classificationLoss` | OpenTheory.QuantizedMLP.classificationLoss v_Arch v_Code … | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.log_twenty_le_three` | Real.log 20 ≤ 3 | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.numerical_tail_le` | 2 * 4 ^ 118 * Real.exp (-2 * 1400 * (1 / 4) ^ 2) ≤ 1 / 20 | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.RateGap.Params.qA` | 1 - v_Params.qA ≤ OpenTheory.DesignSampling.poolRate f ∧ … | `a1175adb` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Ridge.grad` | OpenTheory.Ridge.grad v_ContinuousLinearMap v_Parameters … | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw k_1 k_2) (fun seed k… | `61bdd93e` | 6 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (StatLean.StatisticalLearning.sampleLaw … | `b7329980` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw k_1 k_3) (fun s ps =… | `e78aac40` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) (fu… | `49cdcdf9` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) (fu… | `49cdcdf9` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) (fu… | `3f897276` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw k_1 k_3) (fun s ps =… | `9b499001` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound s.sampling (fun S kp => OpenTheory.Binom… | `20eaa764` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) f_2… | `e313a0d1` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property (OpenTheor… | `baa346e9` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair v_… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair v_… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair (O… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property v_Property… | `5df5e817` | 12 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property v_Property… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := (OpenTheory.Doma… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair (O… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property (OpenTheor… | `baa346e9` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property v_Property… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair v_… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := (OpenTheory.Doma… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.abs_min_one_sq_sub_le` | \|min 1 (r ^ 2) - min 1 (r_1 ^ 2)\| ≤ 2 * \|r - r_1\| | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.clippedSqLoss` | OpenTheory.TrajectoryGeneralization.clippedSqLoss r r_1 r… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.clippedSqLoss` | \|OpenTheory.TrajectoryGeneralization.clippedSqLoss r r_1… | `5c26cdcd` | 13 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.paramLossLipConst` | 0 ≤ OpenTheory.TrajectoryGeneralization.paramLossLipConst… | `f0b14bf2` | 5 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | ∃ models, (∀ g ∈ models, g ∈ OpenTheory.TrajectoryGeneral… | `611fc23e` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := r * OpenTheory.TransformerGeneralization.transf… | `7181f661` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | v_Parameters ∈ OpenTheory.TrajectoryGeneralization.trajec… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := r * OpenTheory.TransformerGeneralization.transf… | `862a053c` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | 2 * ((↑k - 1) * r_1 * Real.exp (-r_2 - ↑k_1 * r_3 * r_4))… | `111b17d0` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | OpenTheory.TransformerGeneralization.iclTotalRiskBound r … | `8f0a3eec` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.layerParameterPerturbationEnvelope` | OpenTheory.TransformerGeneralization.layerParameterPertur… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | 0 ≤ OpenTheory.TransformerGeneralization.transformerLossL… | `523603e5` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.transformerParamLoss` | \|OpenTheory.TransformerGeneralization.transformerParamLo… | `c758da37` | 3 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.transformerStackLip` | OpenTheory.TransformerGeneralization.transformerStackLip … | `5ea1ff06` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.transformerStackLip` | 0 ≤ OpenTheory.TransformerGeneralization.transformerStack… | `f5771416` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.abs_mean_le_of_abs_le_one` | \|(↑k)⁻¹ * ∑ i, f i\| ≤ 1 | `8263f689` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.dotProduct` | \|OpenTheory.dotProduct f g - OpenTheory.dotProduct f f_2… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.dotProduct` | OpenTheory.dotProduct f g - OpenTheory.dotProduct f f_2 =… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.dotProduct` | \|OpenTheory.dotProduct f g\| ≤ OpenTheory.l2Norm f * Ope… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq v_Matrix ≤ ↑k * ↑k_1 * r ^ 2 | `8ace5089` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.frobeniusSq` | √(OpenTheory.frobeniusSq v_Matrix) ≤ √↑k ∧ √(OpenTheory.f… | `4c62a12b` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.frobeniusSq` | √(OpenTheory.frobeniusSq v_Matrix) ≤ √↑k * √↑k_1 * r | `8ace5089` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.gordonThreshold` | 0 < √↑k + √↑k_1 ∧ √↑k + √↑k_1 ≤ OpenTheory.gordonThreshol… | `6c8d9d07` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.l2Norm` | OpenTheory.l2Norm (OpenTheory.matVec v_Matrix f) ≤ √(Open… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.l2Norm` | OpenTheory.l2Norm f = ‖WithLp.toLp 2 f‖ | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.l2Norm` | OpenTheory.l2Norm f ^ 2 = ∑ j, f j ^ 2 | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.l2Norm` | 0 ≤ OpenTheory.l2Norm f | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.matVec` | OpenTheory.matVec v_Matrix f v_Fin = OpenTheory.dotProduc… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.predictionError` | OpenTheory.predictionError f g f_2 x ≤ 3 * (↑c ^ 2 * ‖g x… | `aafc609e` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | (OpenTheory.rademacherAvg f g fun x => ∑ k ∈ v_Finset, ℓ … | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg f g f_2\| ≤ 1 | `370b09c4` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | (OpenTheory.rademacherAvg f g fun x => r * f_2 x) = r * O… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg ℓ f fun x => OpenTheory.dotPro… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | (OpenTheory.rademacherAvg ℓ f fun x => OpenTheory.dotProd… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|(↑k)⁻¹ * ∑ i, f_2 i * (f_3 (f i) - f_3 (g i))\| ≤ \|Ope… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | (↑k)⁻¹ * ∑ i, f_2 i * (f_3 (f i) - f_3 (g i)) = OpenTheor… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|(↑k)⁻¹ * ∑ i, f_2 i * (f_3 (f i) - f_3 (g i))\| ≤ 2 * r | `1ca855b0` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.seedLaw` | (OpenTheory.seedLaw n k) E = ENNReal.ofReal (OpenTheory.D… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.subGaussianOpTail` | 0 < OpenTheory.subGaussianOpTail r ∧ OpenTheory.subGaussi… | `e6802bc5` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.subGaussianOpTail` | OpenTheory.subGaussianOpTail r ≤ OpenTheory.subGaussianOp… | `7132ef2d` | 0 | — | 0 |
| `ctx_setting_iid` | `Optim.Adam.State.stepCount` | (OpenTheory.Generative.adamStep f 0 x { optimizerState :=… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Optim.Adam.State.stepCount` | (OpenTheory.Generative.iterStep (OpenTheory.Generative.ad… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Optim.AdamW.State.stepCount` | (OpenTheory.Generative.iterStep (OpenTheory.Generative.ad… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Optim.AdamW.State.stepCount` | (OpenTheory.Generative.adamWStep f 0 x { optimizerState :… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Optim.Step.parameters` | (OpenTheory.Generative.sgdStep f k x v_SGDState).paramete… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.IsMarkovKernel` | ∃ κ, (∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (κ … | `343bc804` | 0 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Generative.a… | `6c156f6c` | 0 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.cond` | (OpenTheory.Assumptions.Architecture.softmaxLaw r f)[\|{x… | `232e4966` | 8 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.uniformOn` | ∫ (x : Bool), f x ∂ProbabilityTheory.uniformOn Set.univ =… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Set.Nonempty` | {x \| Function.Injective x}.Nonempty | `24d64cc8` | 1 | — | 0 |
| `ctx_setting_iid` | `Set.iUnion` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `d05f5a8a` | 1 | — | 0 |
| `ctx_setting_iid` | `Set.iUnion` | (StatLean.StatisticalLearning.sampleLaw μ n) (⋃ t ∈ v_Fin… | `0211ec3e` | 0 | — | 0 |
| `ctx_setting_iid` | `Singleton.singleton` | (ProbabilityTheory.uniformOn Set.univ) {u} = 2⁻¹ | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `Singleton.singleton` | (OpenTheory.Assumptions.Architecture.softmaxLaw r f) {x} … | `232e4966` | 8 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.IsERM` | StatLean.StatisticalLearning.IsERM (↑v_Finset) ℓ f (OpenT… | `a697cffc` | 5 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | ↑n * StatLean.StatisticalLearning.empRisk ℓ v_Sample x = … | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| r * ↑n… | `69b3bca9` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | StatLean.StatisticalLearning.empRisk (OpenTheory.Quantize… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `7abfeac4` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `7abfeac4` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `eb335dee` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | \|StatLean.StatisticalLearning.empRisk ℓ f x - StatLean.S… | `b3d0e50c` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `ca58ed6c` | 5 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `e611c547` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk μ ℓ x ∈ Set.Icc 0 1 | `0643eb4d` | 2 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.risk` | ∫ (z : α), Real.exp (-r * ℓ x z) ∂μ ≤ 1 - (1 - Real.exp (… | `0643eb4d` | 2 | — | 0 |
| `ctx_setting_iid` | `WithLp.ofLp` | \|v_Parameters.ofLp v_Fin\| ≤ ‖v_Parameters‖ | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `entropyIntegralTrunc` | s.sampling {d \| ∃ θ, 2 * (4 * r + 12 / √↑n * entropyInte… | `a5d00fea` | 0 | — | 0 |
| `ctx_setting_iid` | `tsum` | ∑' (x_1 : α), OpenTheory.BinomialTail.uniformWeight E x_1… | `615a09fc` | 153 | — | 0 |
| `ctx_setting_iid` | `tsum` | ∑' (p : (i : α) × f i), g p.fst * ℓ p.fst p.snd ≤ 1 | `6ec8e8f2` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (OpenTheory.Assumptions.Canonical.initLast k) | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (OpenTheory.Assumptions.Instances.ModularAddit… | `007dc98e` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable fun d => (OpenTheory.Generative.stdWithoutRepl… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (s.pointLoss x) | `9cb48543` | 2 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable ((OpenTheory.Generative.stdWithoutReplacementS… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (OpenTheory.Assumptions.Canonical.snocPair k) | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable fun d => s.algorithm.paramLaw d k_1 | `9cb48543` | 2 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable fun d => (OpenTheory.Generative.stdWithoutRepl… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable fun d => s.algorithm.stateLaw d k_1 | `9cb48543` | 2 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable f | `be64a66b` | 1 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (s.algorithm.step k_1 f) | `9cb48543` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.Integrable` | MeasureTheory.Integrable f μ | `e6bc51a6` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure s.sampling | `6dab1b9a` | 3 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure (OpenTheory.Generative.stdW… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure s.population | `0730209f` | 4 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Assumption… | `faa48bb3` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (s.algorithm.stateLaw … | `9cb48543` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Assumption… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (s.sampling.bind fun d… | `9cb48543` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure ((OpenTheory.Generativ… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.sampling | `9cb48543` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure v_AdaptiveProtocol.joi… | `7e54c48f` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (s.algorithm.paramLaw … | `9cb48543` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | ∃ μ, (∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (… | `0e8afad3` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Assumption… | `faa48bb3` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | (∃ ρ, MeasureTheory.IsProbabilityMeasure ρ ∧ S = MeasureT… | `335447f0` | 1 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.law | `7ffb5546` | 3 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure v_AdaptiveProtocol.ini… | `7e54c48f` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.AdaptiveProtocol.exampleStream` | v_AdaptiveProtocol.exampleStream = OpenTheory.Assumptions… | `c27ff2d4` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.AdaptiveProtocol.exampleStream` | v_AdaptiveProtocol.exampleStream = OpenTheory.Assumptions… | `6f247d36` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.Deterministic` | (OpenTheory.Generative.adamWAlgorithm r r_1 r_2 r_3 r_4 v… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.Deterministic` | (OpenTheory.Generative.momentumAlgorithm r r_1 v_Tensor f… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.Deterministic` | (OpenTheory.Generative.sgdAlgorithm r v_Tensor f).Determi… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.Deterministic` | (OpenTheory.Generative.adamAlgorithm r r_1 r_2 r_3 v_Tens… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.DeterministicInit` | (OpenTheory.Generative.adamAlgorithm r r_1 r_2 r_3 v_Tens… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.DeterministicInit` | (OpenTheory.Generative.sgdAlgorithm r v_Tensor f).Determi… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.stateLaw` | v_Algorithm.stateLaw y k = MeasureTheory.Measure.dirac (O… | `aaccf83c` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.DeepMLP` | OpenTheory.Assumptions.Architecture.DeepMLP Activation.Ki… | `d5529161` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.EquivariantModel` | OpenTheory.Assumptions.Architecture.EquivariantModel (fun… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.InputLipschitz` | OpenTheory.Assumptions.Architecture.InputLipschitz f | `11b54c3f` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.ModelRespects` | OpenTheory.Assumptions.Architecture.ModelRespects (MulAct… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.PiecewiseAffine` | OpenTheory.Assumptions.Architecture.PiecewiseAffine f | `d5529161`, `eb3f7d0a` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.PositivelyHomogeneous` | OpenTheory.Assumptions.Architecture.PositivelyHomogeneous… | `b146b65c` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.TorchMLP` | OpenTheory.Assumptions.Architecture.TorchMLP f | `d5529161` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.Chain.Markov` | v_Chain.Markov | `28370048` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.chainLaw` | (OpenTheory.Assumptions.Canonical.chainLaw fun i => Proba… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.chainLaw` | OpenTheory.Assumptions.Canonical.chainLaw v_Chain = Measu… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.chainLaw` | OpenTheory.Assumptions.Canonical.chainLaw v_Chain = Measu… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.snocPair` | OpenTheory.Assumptions.Canonical.snocPair k (OpenTheory.A… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.ContinuousUniform` | OpenTheory.Assumptions.Population.ContinuousUniform μ E μ… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability (OpenTheory… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability μ | `b7136e26` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability s.population | `9cb48543` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Uniform` | OpenTheory.Assumptions.Population.Uniform (OpenTheory.Gen… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Uniform` | OpenTheory.Assumptions.Population.Uniform OpenTheory.Gene… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.IsStoppingTime` | OpenTheory.Assumptions.RandomSize.IsStoppingTime fun ω =>… | `c8cbf701` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.IsStoppingTime` | OpenTheory.Assumptions.RandomSize.IsStoppingTime fun x =>… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.sizeLaw` | OpenTheory.Assumptions.RandomSize.sizeLaw (OpenTheory.Ass… | `0b622431` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.sizeLaw` | OpenTheory.Assumptions.RandomSize.sizeLaw (OpenTheory.Ass… | `7155823b` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.sizeLaw` | OpenTheory.Assumptions.RandomSize.sizeLaw (OpenTheory.Ass… | `f07f7c5c` | 3 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofAlgorithm` | s ∈ OpenTheory.Assumptions.Region.ofAlgorithm f ↔ f s.alg… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofLoss` | s ∈ OpenTheory.Assumptions.Region.ofLoss f ↔ f s.loss | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofModel` | s ∈ OpenTheory.Assumptions.Region.ofModel f ↔ f s.model | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofPopulation` | s ∈ OpenTheory.Assumptions.Region.ofPopulation f ↔ f s.po… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofSampling` | s ∈ OpenTheory.Assumptions.Region.ofSampling f ↔ f s.samp… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofTask` | s ∈ OpenTheory.Assumptions.Region.ofTask f ↔ f s.task | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.pullback` | s ∈ OpenTheory.Assumptions.Region.pullback f v_Region ↔ f… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.satisfies` | s ∈ OpenTheory.Assumptions.Region.satisfies f ↔ f s | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Independent` | OpenTheory.Assumptions.Sampling.Independent f S ↔ S = Ope… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Independent` | OpenTheory.Assumptions.Sampling.Independent (fun i => P[\… | `9647fa39` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Shifted` | OpenTheory.Assumptions.Sampling.Shifted ((∫⁻ (z : α × β),… | `c02ca27e` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Shifted` | OpenTheory.Assumptions.Sampling.Shifted (OpenTheory.Assum… | `4fd345f9` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Shifted` | OpenTheory.Assumptions.Sampling.Shifted (OpenTheory.Assum… | `020fd183` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Shifted` | OpenTheory.Assumptions.Sampling.Shifted Q S | `28153556` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.bayesRisk` | (OpenTheory.Generative.fairCoinNoisySetting k).bayesRisk … | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.empRisk` | (OpenTheory.Generative.shiftedAdversarialSetting k).empRi… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.empRisk` | (OpenTheory.Generative.shiftedAdversarialSetting n).sampl… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.excessRisk` | s.excessRisk x = s.risk y - s.bayesRisk + (s.empRisk f x … | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.excessRisk` | s.excessRisk x ≤ s.approxError + r + r_1 + r_2 + r_3 | `2789fb22` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.law` | (s.withAlgorithm (OpenTheory.Generative.sgdAlgorithm r v_… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.law` | s.law = MeasureTheory.Measure.map (fun x => (x, f x)) s.p… | `0c287e66` | 3 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.learningLaw` | (s.withAlgorithm v_Algorithm).learningLaw k = (s_1.withAl… | `dc0a5438` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | OpenTheory.Generative.scaledMeasureSetting.risk u = 2 | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | 2 < \|OpenTheory.Generative.unboundedLossSetting.empRisk … | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | OpenTheory.Generative.unboundedLossSetting.risk u = 5 | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | (OpenTheory.Generative.fairCoinNoisySetting k).risk u = 1… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | s.risk x = ∫ (x_6 : α), s.loss (s.model x x_6) (f x_6) ∂s… | `12b3ed8d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | (OpenTheory.Generative.shiftedAdversarialSetting k).risk … | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.sampling` | (OpenTheory.Generative.diracPopConstSetting n).sampling =… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.task` | (OpenTheory.Generative.diracPopConstSetting k).task ≠ (Op… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Stream.firstK` | OpenTheory.Assumptions.Stream.firstK n (OpenTheory.Assump… | `faa48bb3` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Stream.ofKernels` | (OpenTheory.Assumptions.Stream.ofKernels P fun x_2 => Pro… | `faa48bb3` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Deterministic` | OpenTheory.Assumptions.Task.Deterministic (OpenTheory.Gen… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Deterministic` | OpenTheory.Assumptions.Task.Deterministic OpenTheory.Gene… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Equivariant` | OpenTheory.Assumptions.Task.Equivariant (fun m x_2 => m •… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.FactorsThrough` | OpenTheory.Assumptions.Task.FactorsThrough f g ↔ OpenTheo… | `98b45b04` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.FactorsThrough` | OpenTheory.Assumptions.Task.FactorsThrough f g ↔ OpenTheo… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.FactorsThrough` | OpenTheory.Assumptions.Task.FactorsThrough f fun x i => x… | `8224752f` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Invariant` | OpenTheory.Assumptions.Task.Invariant (fun g x_2 => g • x… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Invariant` | OpenTheory.Assumptions.Task.Invariant f g ↔ OpenTheory.As… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.IsAddHom` | OpenTheory.Assumptions.Task.IsAddHom f | `64bac714` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta v_Finset f ↔ OpenTheory… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta v_Finset_1 f | `fb218a9d` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.KernelFactorsThrough` | OpenTheory.Assumptions.Task.KernelFactorsThrough κ g | `e544bfc2` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.KernelInvariant` | OpenTheory.Assumptions.Task.KernelInvariant f κ | `ce1de7d5` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Sparse` | OpenTheory.Assumptions.Task.Sparse ℂ (Set.range fun ψ => … | `b84e6b5c` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.ViaNoise` | OpenTheory.Assumptions.Task.ViaNoise (fun g => ∀ (x : α) … | `cfe47eb8`, `1d6f8236` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.ViaNoise` | OpenTheory.Assumptions.Task.ViaNoise g κ | `771f3d2e` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.TestClass.bound` | (OpenTheory.Assumptions.TestClass.ofUnitInterval E hm hb)… | `91f9aaa7` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.TestClass.tests` | (OpenTheory.Assumptions.TestClass.ofUnitInterval E hm hb)… | `91f9aaa7` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f ∅ = ⊤ | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f E = 0 | `dcc4634d` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f E_1 ≤ OpenTheory.Ass… | `e048d3db` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.NativeRegionInconsistent` | OpenTheory.Generative.NativeRegionInconsistent v_Region | `73757577` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.NativeSequentNonVacuous` | OpenTheory.Generative.NativeSequentNonVacuous v_Region f | `9391fa2f` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.NativeSequentNonVacuous` | OpenTheory.Generative.NativeSequentNonVacuous (v_Region ∩… | `98edcdbe` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.RandomSizeContext.stream` | ∀ᵐ (ω : ℕ → α × β) ∂ctx.stream, ctx.stoppingTime ω = ↑(ct… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting OpenTheory.Generat… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting OpenTheory.Generat… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.ennClassRisk` | OpenTheory.Generative.ennClassRisk s ≤ OpenTheory.Generat… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.ennRisk` | OpenTheory.Generative.ennRisk s x = ENNReal.ofReal (s.ris… | `be9d9430` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.seqRolloutLaw` | OpenTheory.Generative.seqRolloutLaw S v_SeqChain = Measur… | `a0a69828` | 69 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable v_Region f | `9afbfcd3` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.Universal` | OpenTheory.Pillars.Universal v_Region f r | `31fe4618` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.minimaxExcess` | OpenTheory.Pillars.minimaxExcess v_Region E_1 k_1 ≤ OpenT… | `e048d3db` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.minimaxExcess` | OpenTheory.Pillars.minimaxExcess v_Region E k_1 ≤ OpenThe… | `4727d203` | 4 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.minimaxExcess` | ENNReal.ofReal (r / 2) ≤ OpenTheory.Pillars.minimaxExcess… | `f5e2772e` | 0 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Assumptions.… | `007dc98e` | 0 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Generative.s… | `865b3e31` | 0 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel s.task | `0c287e66`, `9cb48543` | 3 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (v_AdaptiveProtocol.step… | `8b7e3ce2` | 0 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel κ | `be64a66b` | 1 | — | 0 |
| `ctx_setting_wellposed` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk (OpenTheory.Generative.… | `a0a69828` | 69 | — | 0 |
| `ctx_singular_slt` | `ContDiff` | ContDiff ℝ 1 (OpenTheory.Riccati.ricField v_ContinuousLin… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `ContDiff` | ContDiff ℝ 1 (OpenTheory.Plateau.gradField v_Matrix) | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `ContinuousAt` | ContinuousAt (OpenTheory.BayesToy.Fode r r_1) 0 | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `ContinuousLinearMap.comp` | OpenTheory.Riccati.Ytmap v_OrthonormalBasis f v_Continuou… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `ContinuousLinearMap.comp` | (∑ a, f a • OpenTheory.Riccati.proj (v_OrthonormalBasis a… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `ContinuousLinearMap.comp` | OpenTheory.Riccati.Sop v_OrthonormalBasis f ∘SL OpenTheor… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `ContinuousLinearMap.comp` | ContinuousLinearMap.adjoint v_ContinuousLinearMap ∘SL Ope… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `ContinuousLinearMap.comp` | OpenTheory.Riccati.proj (v_OrthonormalBasis x) ∘SL OpenTh… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `ContinuousLinearMap.comp` | OpenTheory.Riccati.expS v_OrthonormalBasis f r ∘SL OpenTh… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `DifferentiableAt` | DifferentiableAt ℝ (OpenTheory.Singular.chartMap f x) v_E… | `63f729c0` | 0 | — | 0 |
| `ctx_singular_slt` | `EuclideanSpace.basisFun` | (OpenTheory.TruncationRank.noiseOp v_OrthonormalBasis v_O… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Finset.prod` | \|∏ i, v_EuclideanSpace.ofLp i ^ g i\| * \|∏ i, v_Euclide… | `3caafc40` | 0 | — | 0 |
| `ctx_singular_slt` | `Finset.prod` | 0 < \|∏ i, v_EuclideanSpace.ofLp i ^ f i\| | `3caafc40` | 0 | — | 0 |
| `ctx_singular_slt` | `Finset.prod` | ∫⁻ (y : EuclideanSpace ℝ (Fin k)) in OpenTheory.Singular.… | `2b5cb1ca` | 0 | — | 0 |
| `ctx_singular_slt` | `Finset.prod` | ENNReal.ofReal ((Real.exp (-1) * ∏ i, 1 / (↑(g i) + 1)) *… | `5343d86d` | 0 | — | 0 |
| `ctx_singular_slt` | `Finset.prod` | ∫⁻ (x : Fin k → ℝ), ∏ i, ℓ i (x i) ∂MeasureTheory.Measure… | `2b5cb1ca` | 0 | — | 0 |
| `ctx_singular_slt` | `Finset.prod` | ∫⁻ (y : EuclideanSpace ℝ (Fin k)) in OpenTheory.Singular.… | `619976f3` | 0 | — | 0 |
| `ctx_singular_slt` | `Function.Surjective` | Function.Surjective f | `bb935055` | 0 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.Riccati.phi r) (Real.exp (2 * r * … | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.BayesToy.Fode r r_1) (OpenTheory.B… | `27138e4f` | 0 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.Riccati.Ytmap v_OrthonormalBasis f… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.BayesToy.L1 r) (OpenTheory.BayesTo… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.Plateau.amp f r t k) (Ope… | `0d66b544` | 2 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (fun s => OpenTheory.Plateau.Pop (f s)) (OpenT… | `a483977d` | 0 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (fun v => v * \|v\| ^ (r - 1)) (r * \|r_1\| ^ … | `677bd95a` | 1 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.Plateau.diagSol f r) (OpenTheory.P… | `f1e2f782` | 1 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt OpenTheory.BayesToy.gauss (-r * OpenTheory.Bay… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.BayesToy.q r) (OpenTheory.BayesToy… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.BayesToy.q1 r) (OpenTheory.BayesTo… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.Riccati.Pc v_OrthonormalBasis f v_… | `9fefd090` | 5 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.Riccati.Ymap v_OrthonormalBasis f … | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.Plateau.mode r r_1) (2 * OpenTheor… | `69de9c53` | 0 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (fun z => OpenTheory.BayesToy.w r z r_2) ((r_2… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (fun s => Ring.inverse (OpenTheory.Riccati.Gop… | `9fefd090` | 5 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (fun s => OpenTheory.Plateau.cl (OpenTheory.Pl… | `67fcabe6` | 1 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (fun z => (r_2 - z) * OpenTheory.BayesToy.w r … | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.Riccati.Gop v_OrthonormalBasis f v… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (OpenTheory.Riccati.expS v_OrthonormalBasis f)… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `HasDerivAt` | HasDerivAt (fun s => OpenTheory.Plateau.rotate v_Matrix v… | `ed1513f4` | 0 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (OpenTheory.Plateau.eL v_Fin) (OpenTheory.Plateau… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (v_OrthonormalBasis x) ((OpenTheory.Riccati.Pc v_… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (v_ContinuousLinearMap x) y = inner ℝ x (v_Contin… | `088f94b1` | 3 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (OpenTheory.Plateau.eL v_Fin) (OpenTheory.Plateau… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (v_ContinuousLinearMap x) x = ‖x‖ ^ 2 + ∑ c, g c … | `088f94b1` | 3 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (OpenTheory.Plateau.eR v_Fin) (OpenTheory.Plateau… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (v_LinearMap x) x = ∑ i, hA.eigenvalues hn i * in… | `53725b0c` | 8 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ x (v_ContinuousLinearMap_1 y) ^ 2 ≤ inner ℝ x (v_… | `72c4e8e7` | 1 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ x (v_LinearMap x) = ‖v_LinearMap x‖ ^ 2 | `c36175d5` | 0 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (r • f x) (v_ContinuousLinearMap_1 (r • f x)) ≤ r… | `d1a774e0` | 0 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ x y = inner ℝ (v_ContinuousLinearMap_1 x) y + ∑ c… | `759b8003` | 2 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ v_EuclideanSpace (v_ContinuousLinearMap v_Euclide… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | 0 ≤ inner ℝ x (v_ContinuousLinearMap_1 x) | `72c4e8e7` | 1 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (OpenTheory.Plateau.wD (Sum.inl v_Fin)) (OpenTheo… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (OpenTheory.Plateau.wD (Sum.inl v_Fin)) (OpenTheo… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (v_LinearMap x) x ≤ r * ‖x‖ ^ 2 | `b4780429` | 0 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (OpenTheory.Plateau.eR v_Fin) (OpenTheory.Plateau… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ x (v_ContinuousLinearMap_1 x) ≤ ‖x‖ ^ 2 | `72c4e8e7` | 1 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (v_OrthonormalBasis x) ((OpenTheory.Riccati.expS … | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Inner.inner` | inner ℝ (v_ContinuousLinearMap_1 x) y = inner ℝ x (v_Cont… | `759b8003` | 2 | — | 0 |
| `ctx_singular_slt` | `IntervalIntegrable` | IntervalIntegrable (fun t => \|t\| ^ r) MeasureTheory.vol… | `2a7d9d8c` | 0 | — | 0 |
| `ctx_singular_slt` | `IsManifold` | ∃ M x x_1 π, IsManifold (modelWithCornersSelf ℝ (Euclidea… | `772200c3` | 1 | — | 0 |
| `ctx_singular_slt` | `IsOpen` | IsOpen (OpenTheory.Singular.box v_EuclideanSpace r) | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `IsUnit` | IsUnit (OpenTheory.Riccati.Gop v_OrthonormalBasis f v_Con… | `9fefd090` | 5 | — | 0 |
| `ctx_singular_slt` | `IsUnit` | v_ContinuousLinearMap (v_ContinuousLinearMap_1 x) = x | `31b84e03` | 3 | — | 0 |
| `ctx_singular_slt` | `LinearMap.IsSymmetric.eigenvalues` | ⋯.eigenvalues hF v_Fin ≤ r_1 ∨ r - r_1 ≤ ⋯.eigenvalues hF… | `e4be147a` | 2 | — | 0 |
| `ctx_singular_slt` | `LinearMap.IsSymmetric.eigenvectorBasis` | (hA.spectralProjection hn E) ((hA.eigenvectorBasis hn) v_… | `972673a0` | 0 | — | 0 |
| `ctx_singular_slt` | `LinearMap.IsSymmetric.eigenvectorBasis` | (hA.spectralProjection hn E) ((hA.eigenvectorBasis hn) v_… | `9718ff04` | 0 | — | 0 |
| `ctx_singular_slt` | `LinearMap.IsSymmetric.spectralProjection` | (hA.spectralProjection hn E) x = 0 | `a87dfd44` | 0 | — | 0 |
| `ctx_singular_slt` | `LinearMap.IsSymmetric.spectralProjection` | (hA.spectralProjection hn E) x = x | `cf665012` | 0 | — | 0 |
| `ctx_singular_slt` | `LinearMap.adjoint` | (LinearMap.adjoint v_LinearMap) x ∈ ⋯.spectralSubspace hE… | `2f3b006d` | 0 | — | 0 |
| `ctx_singular_slt` | `Matrix.trace` | ∑ i, ∑ j, v_Matrix i j ^ 2 = (v_Matrix * v_Matrix.transpo… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Matrix.transpose` | \|(v_Matrix * v_Matrix_2 * v_Matrix_1.transpose) v_Fin v_… | `18c6238f` | 0 | — | 0 |
| `ctx_singular_slt` | `Matrix.transpose` | \|v_Matrix v_Fin v_Fin_1\| ≤ 1 | `d2462f4c` | 0 | — | 0 |
| `ctx_singular_slt` | `Matrix.transpose` | (OpenTheory.Plateau.Smat v_Matrix).transpose = OpenTheory… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Matrix.transpose` | OpenTheory.Plateau.diagData f * (OpenTheory.Plateau.diagD… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Measurable` | Measurable (OpenTheory.BayesToy.w r r_1) | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Measurable` | Measurable (OpenTheory.Singular.monomialPrior f) | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Measurable` | Measurable (OpenTheory.Singular.monomialLoss f) | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (OpenTheory.BayesToy.Fode r r_1)… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun z => f z * OpenTheory.Bayes… | `83ed731d` | 0 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun u => f u * OpenTheory.Bayes… | `f4f8ecc4` | 0 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (OpenTheory.BayesToy.dom r r_1) … | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun u => \|u\| ^ r_1 * Real.exp… | `225060b2` | 0 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (OpenTheory.BayesToy.w r r_1) Me… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun u => (u - r_1) * OpenTheory… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun u => ((u - r_1) ^ 2 - 1) * … | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (OpenTheory.BayesToy.Fode' r r_1… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | ∫⁻ (a : α) in ⋃ i ∈ v_Finset, f i, g a ∂μ ≤ ∑ i ∈ v_Finse… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | ∫ (x : ℝ) in Set.Ioo 0 1, x ^ r = 1 / (r + 1) | `1711a162` | 1 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | ∫⁻ (t : ℝ) in Set.Ioo (r - r_1) (r + r_1), ENNReal.ofReal… | `168414b2` | 0 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | MeasureTheory.volume.restrict (OpenTheory.Singular.cube n… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | ∫⁻ (x : ℝ) in Set.Ioo 0 r_1, ENNReal.ofReal (x ^ r) < ⊤ ↔… | `17e81b54` | 11 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | ∫⁻ (x : ℝ) in Set.Ioo 0 1, ENNReal.ofReal (x ^ r) < ⊤ ↔ -… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | 0 < ∫⁻ (t : ℝ) in Set.Ioo (r - r_1) (r + r_1), ENNReal.of… | `17e81b54` | 11 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | ∫⁻ (t : ℝ) in Set.Ioo (r - r_1) (r + r_1), ENNReal.ofReal… | `72dd015c` | 0 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | 0 < ∫⁻ (x : ℝ) in Set.Ioo 0 1, ENNReal.ofReal (x ^ r) | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.Measure.restrict` | ∫⁻ (x : ℝ) in Set.Ioo 0 r, ENNReal.ofReal (x ^ k) = ENNRe… | `9fefd090` | 5 | — | 0 |
| `ctx_singular_slt` | `MeasureTheory.MeasureSpace.volume` | ∀ᵐ (y : EuclideanSpace ℝ (Fin k)), ∀ (i : Fin k), y.ofLp … | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Module.finrank` | Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Module.finrank` | Module.finrank ℝ ↥(hA.spectralSubspace hn E) = OpenTheory… | `53725b0c` | 8 | — | 0 |
| `ctx_singular_slt` | `Nonempty` | Nonempty (OpenTheory.Singular.LocalBox f g f_2 x) | `f9cfff14` | 0 | — | 0 |
| `ctx_singular_slt` | `Norm.norm` | ‖f r_2 * OpenTheory.BayesToy.w r r_2 r_3‖ ≤ (3 + 2 * (\|r… | `1e9e100f` | 0 | — | 0 |
| `ctx_singular_slt` | `Norm.norm` | r * ‖x‖ ^ 2 ≤ inner ℝ (v_LinearMap x) x | `180dc8a1`, `1ea6a8bf` | 0 | — | 0 |
| `ctx_singular_slt` | `Norm.norm` | ∑ k_1, ‖(hA.spectralProjection hn E) (v_OrthonormalBasis … | `53725b0c` | 8 | — | 0 |
| `ctx_singular_slt` | `Norm.norm` | ‖OpenTheory.Plateau.eR v_Fin‖ = 1 | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Norm.norm` | ‖x‖ ^ 2 ≤ inner ℝ ((OpenTheory.Riccati.Gop v_OrthonormalB… | `9fefd090` | 5 | — | 0 |
| `ctx_singular_slt` | `Norm.norm` | ‖v_ContinuousLinearMap_1 x‖ ^ 2 ≤ inner ℝ x (v_Continuous… | `72c4e8e7` | 1 | — | 0 |
| `ctx_singular_slt` | `Norm.norm` | (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin k_1… | `17e81b54` | 11 | — | 0 |
| `ctx_singular_slt` | `Norm.norm` | ‖OpenTheory.Plateau.eL v_Fin‖ = 1 | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.Fode` | OpenTheory.BayesToy.Fode r r_1 0 = 0 | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.Fode'` | ∫ (u : ℝ), OpenTheory.BayesToy.Fode' r r_1 u = 0 | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.Fode'` | OpenTheory.BayesToy.Fode' r r_1 r_2 = (r - 1) * OpenTheor… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.L1` | \|OpenTheory.BayesToy.L1 r r_1\| ≤ \|r_1\| + √r | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.L1` | OpenTheory.BayesToy.L1 r r_1 ^ 2 ≤ r - r_1 * OpenTheory.B… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.L2` | \|OpenTheory.BayesToy.L2 r r_1\| ≤ \|r - 1\| + 3 * r + 4 … | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.L2` | OpenTheory.BayesToy.L2 r r_1 = r - 1 - r_1 * OpenTheory.B… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.abs_mul_rpow` | \|r_1\| * \|r_1\| ^ (r - 1) = \|r_1\| ^ r | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.abs_sub_le_of_abs_le` | \|r - r_1\| ≤ \|r\| + r_2 | `ad633b7e` | 1 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.exp_shift_le` | Real.exp (-((r - r_1) ^ 2 / 2)) ≤ Real.exp (r_2 ^ 2 / 2) … | `3e9ad012` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.gauss` | ∫ (z : ℝ), g z * OpenTheory.BayesToy.gauss z = ∫ (z : ℝ),… | `422e6597` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.gauss` | ∫ (z : ℝ), (z + OpenTheory.BayesToy.L1 r z) ^ 2 * OpenThe… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.postMean` | ∫ (z : ℝ), OpenTheory.BayesToy.postMean r z ^ 2 ∂Probabil… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.postMean` | OpenTheory.BayesToy.postMean r r_1 = r_1 + OpenTheory.Bay… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.q` | 0 < OpenTheory.BayesToy.q r r_1 | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.q1` | OpenTheory.BayesToy.q1 r r_1 ^ 2 ≤ OpenTheory.BayesToy.q … | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.q1` | OpenTheory.BayesToy.q2 r r_1 + r_1 * OpenTheory.BayesToy.… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.sq_mul_rpow` | r_1 ^ 2 * \|r_1\| ^ (r - 1) = \|r_1\| ^ (r + 1) | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.w` | OpenTheory.BayesToy.w r r_1 r_3 ≤ Real.exp (r_2 ^ 2 / 2) … | `ad633b7e` | 1 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.w` | (1 + (\|r_3\| + r_2) ^ 2) * OpenTheory.BayesToy.w r r_1 r… | `f5549f2a` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.w` | 0 ≤ OpenTheory.BayesToy.w r r_1 r_2 | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.BayesToy.w` | ∫ (u : ℝ), (u - r_1) ^ 2 * OpenTheory.BayesToy.w r r_1 u … | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | OpenTheory.HilbertSchmidt.hs v_OrthonormalBasis v_LinearM… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | ∑ a, OpenTheory.HilbertSchmidt.hs v_OrthonormalBasis (Ope… | `52d14201` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | OpenTheory.HilbertSchmidt.hs v_OrthonormalBasis (r • v_Li… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | OpenTheory.HilbertSchmidt.hs v_OrthonormalBasis (OpenTheo… | `3fbfded4` | 6 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | Filter.Tendsto (fun n => ∫⁻ (x_6 : α_3), ENNReal.ofReal (… | `0c215b61` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | OpenTheory.HilbertSchmidt.hs v_OrthonormalBasis (r_2 • (O… | `1a92c96d` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | OpenTheory.HilbertSchmidt.hs v_OrthonormalBasis (OpenTheo… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | ∃ c, 0 ≤ c ∧ ∀ (x_4 : α_3), OpenTheory.HilbertSchmidt.hs … | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.opn` | f k_3 ^ 2 < r / 2 | `62e1c910` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.opn` | (r_2 ≤ r_3 → r - r_1 ≤ r_3) ∧ (r_3 < r_2 → r_3 ≤ r_1) | `c527e162` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Perturbation.Qbot` | (OpenTheory.Perturbation.Qbot hE v_LinearMap r) ((OpenThe… | `b75a064e` | 16 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.Amat` | OpenTheory.Plateau.Amat (OpenTheory.Plateau.gradField v_M… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.Bmat` | OpenTheory.Plateau.Amat (OpenTheory.Plateau.gradField v_M… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.Bmat` | OpenTheory.Plateau.Bmat (OpenTheory.Plateau.gradField v_M… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.Zmat` | OpenTheory.Plateau.Zmat (r • v_State) = r • OpenTheory.Pl… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.Zmat` | (OpenTheory.Plateau.Zmat v_State).transpose * OpenTheory.… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.amp` | OpenTheory.Plateau.amp f r 0 k = r | `0d66b544` | 2 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.amp` | OpenTheory.Plateau.amp f r r_1 k * OpenTheory.Plateau.amp… | `0d66b544` | 2 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.cl` | OpenTheory.Plateau.cl (r • v_Matrix) = r • OpenTheory.Pla… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.cl` | OpenTheory.Plateau.cl (v_Matrix * v_Matrix_1) = OpenTheor… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.cl` | OpenTheory.Plateau.cl (v_Matrix - v_Matrix_1) = OpenTheor… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.cl` | OpenTheory.Plateau.cl (v_Matrix + v_Matrix_1) = OpenTheor… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.cl` | ContinuousLinearMap.adjoint (OpenTheory.Plateau.cl v_Matr… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.coef_pos` | 0 < r / r_1 ^ 2 - 1 | `69de9c53` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.denom_ge_one` | 1 ≤ 1 + (r / r_1 ^ 2 - 1) * Real.exp (-2 * r * r_2) | `69de9c53` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.diagSol` | (OpenTheory.Plateau.diagSol f r r_1).2 v_Fin v_Fin_1 = if… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.diagSol` | (OpenTheory.Plateau.diagSol f r r_1).1 v_Fin v_Fin_1 = if… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.diagSol` | OpenTheory.Plateau.diagSol f r 0 = OpenTheory.Plateau.ini… | `0d66b544` | 2 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.eL` | (OpenTheory.Plateau.cl (OpenTheory.Plateau.Smat (OpenTheo… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.eR` | (OpenTheory.Plateau.cl (OpenTheory.Plateau.Smat (OpenTheo… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.exp_mul_log_inv` | Real.exp (-r_1 * Real.log (1 / r)) = r ^ r_1 | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.gap` | OpenTheory.Plateau.gap (r • v_State) = r ^ 2 • OpenTheory… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.gap` | OpenTheory.Plateau.gap (f r) = OpenTheory.Plateau.gap (f … | `67fcabe6` | 1 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.gradField` | OpenTheory.Plateau.gradField v_Matrix v_State = ((Matrix.… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.initState` | ∃ f_1, f_1 0 = OpenTheory.Plateau.initState r ∧ ∀ (t : ℝ)… | `f1e2f782` | 1 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.lamD` | (∑ a, ∑ b, inner ℝ (OpenTheory.Plateau.wD a) (OpenTheory.… | `d88d3829` | 2 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.mode` | 0 ≤ OpenTheory.Plateau.mode r r_1 r_2 ∧ OpenTheory.Platea… | `69de9c53` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.mode` | 0 < OpenTheory.Plateau.mode r_1 r r_2 | `e363983f` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.mode` | 0 ≤ r - OpenTheory.Plateau.mode r r_1 r_2 ∧ r - OpenTheor… | `69de9c53` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.mode` | OpenTheory.Plateau.mode r r_1 0 = r_1 ^ 2 | `0b730d31` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.prodBA` | Matrix.of (OpenTheory.Plateau.prodBA (OpenTheory.Plateau.… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.prodBA` | OpenTheory.Plateau.prodBA (OpenTheory.Plateau.diagSol f r… | `0d66b544` | 2 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.prodBA` | Matrix.of (OpenTheory.Plateau.prodBA v_State) = Matrix.of… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.prodBA` | OpenTheory.Plateau.prodBA (g r_2) v_Fin v_Fin_1 = if ↑v_F… | `36a89653` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.prodBA` | OpenTheory.Plateau.prodBA v_State v_Fin v_Fin_1 = inner ℝ… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.prodBA` | 1 / 2 * (v_Matrix v_Fin v_Fin_1 - OpenTheory.Plateau.prod… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.rotate` | OpenTheory.Plateau.rotate v_Matrix v_Matrix_1 (r • v_Stat… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.sqrt2_inv_sq` | (√2)⁻¹ * (√2)⁻¹ = 1 / 2 | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.trainLoss` | OpenTheory.Plateau.trainLoss v_Matrix v_State ≤ 1 / 2 * (… | `51a7879b` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.wD` | OpenTheory.Plateau.wD v_Sum = OpenTheory.Plateau.wvec v_S… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Plateau.wvec` | (OpenTheory.Plateau.cl (OpenTheory.Plateau.Smat (OpenTheo… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.RRR.rlct8` | 4 * v_Int_3 * (v_Int + v_Int_1 - v_Int_3) + 4 ≤ OpenTheor… | `4eddfe39` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.RankTruncation.gramL` | OpenTheory.RankTruncation.gramL (Matrix.toEuclideanLin v_… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.Pc` | OpenTheory.Riccati.Pc v_OrthonormalBasis f v_ContinuousLi… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.Sop` | OpenTheory.Riccati.Sop OpenTheory.Plateau.wD (OpenTheory.… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.Ytmap` | (OpenTheory.Riccati.Ytmap v_OrthonormalBasis f v_Continuo… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.expS` | (OpenTheory.Riccati.expS v_OrthonormalBasis f r) (v_Ortho… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.expS` | OpenTheory.Riccati.expS v_OrthonormalBasis f 0 = Continuo… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.exp_mul_log_inv'` | Real.exp (r_1 * Real.log (1 / r)) = r ^ (-r_1) | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.gvec` | OpenTheory.Riccati.gvec v_OrthonormalBasis (r • v_Continu… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.log_inv_nonneg` | 0 ≤ Real.log (1 / r) | `53bbd9a5` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.phi` | 0 < OpenTheory.Riccati.phi r r_1 | `09b4facb` | 5 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.phi` | OpenTheory.Riccati.phi r r_1 ≤ r_1 * Real.exp (2 * max r … | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.phi` | 0 ≤ OpenTheory.Riccati.phi r r_1 | `b2c3a0f4` | 9 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.phi` | OpenTheory.Riccati.phi r 0 = 0 | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.proj` | ∑ a, OpenTheory.Riccati.proj (v_OrthonormalBasis a) = Con… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Riccati.proj` | (OpenTheory.Riccati.proj x) y = inner ℝ x y • x | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.IsRLCT` | r = r_1 | `fc89d54e` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.IsRLCT` | OpenTheory.Singular.IsRLCT (OpenTheory.Singular.monomialL… | `57a6a4e4` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.IsRLCT` | ∃ lam, 0 < lam ∧ OpenTheory.Singular.IsRLCT f g MeasureTh… | `0eec84b7` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.IsRLCT` | OpenTheory.Singular.IsRLCT (OpenTheory.Singular.monomialL… | `95232a3e` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.box` | OpenTheory.Singular.box v_EuclideanSpace r ⊆ Metric.ball … | `86aff37a` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.box` | v_EuclideanSpace ∈ OpenTheory.Singular.box v_EuclideanSpa… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.box` | OpenTheory.Singular.box v_EuclideanSpace r = WithLp.ofLp … | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.chartMap` | OpenTheory.Singular.chartMap f x (↑(extChartAt (modelWith… | `8578e215` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.chartMonomial` | ∃ α_1 c C, 0 < c ∧ 0 < C ∧ ∀ᶠ (q : α) in nhds x, c * \|Op… | `e4e81847` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.cube` | MeasurableSet (OpenTheory.Singular.cube k) | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.monomialPrior` | ∫ (y : Fin k → ℝ) in OpenTheory.Singular.cube k, OpenTheo… | `5d3ecff0` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.monomialPrior` | ENNReal.ofReal (OpenTheory.Singular.monomialLoss f f_2) ^… | `9eb2bdff` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.monomialPrior` | OpenTheory.Singular.monomialLoss f f_2 ^ r * OpenTheory.S… | `9eb2bdff` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.partition` | -Real.log (OpenTheory.Singular.partition f g r) ≤ (↑(g v_… | `5343d86d` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.zetaIntegral` | OpenTheory.Singular.zetaIntegral (OpenTheory.Singular.mon… | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRank.countIn` | ↑(OpenTheory.TruncationRank.countIn hA hn Eᶜ) = ↑k - ↑(Op… | `53725b0c` | 8 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRank.countIn` | OpenTheory.TruncationRank.countIn ⋯ hF (Set.Ici r) = Open… | `52d14201` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRank.countIn` | k_1 ≤ OpenTheory.TruncationRank.countIn hA hn E | `33ed5cd3` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRank.countIn` | OpenTheory.TruncationRank.countIn ⋯ hF (Set.Ici r_2) = Op… | `f1326b80` | 1 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRank.countIn` | Filter.Tendsto (fun n => ∫⁻ (x_6 : EuclideanSpace ℝ (α_3 … | `5b5d4a7c` | 1 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRisk.abs_sq_sub_sq_le` | \|r ^ 2 - r_1 ^ 2\| ≤ r_2 * (2 * r_1 + r_2) | `373d2019` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRisk.kfun` | OpenTheory.TruncationRisk.kfun r r_1 r_2 r_3 (r_4 * r_5) … | `addb94ef` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRisk.kfun` | 0 ≤ OpenTheory.TruncationRisk.kfun r r_1 r_2 r_3 r_4 | `e16d8711` | 1 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRisk.kfun` | r * (r_7 / r_5 * (r_8 / r_5) * r_4 + (r_7 / r_5 + r_7 / r… | `af41c82e` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRisk.tangent` | OpenTheory.TruncationRisk.tangent hE hF v_LinearMap r (r_… | `3fbfded4` | 6 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRisk.tangent` | OpenTheory.TruncationRisk.tangent hE hF v_LinearMap r (v_… | `3fbfded4` | 6 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.TruncationRisk.tangent` | OpenTheory.TruncationRisk.tangent hE hF v_LinearMap r (Op… | `3fbfded4` | 6 | — | 0 |
| `ctx_singular_slt` | `Orthonormal` | Orthonormal ℝ OpenTheory.Plateau.wvec | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Orthonormal` | Orthonormal ℝ (OpenTheory.Plateau.col v_Matrix) | `d2462f4c` | 0 | — | 0 |
| `ctx_singular_slt` | `ProbabilityTheory.stdGaussian` | ∃ bad, (∀ (n : ℕ), MeasurableSet (bad n)) ∧ Filter.Tendst… | `739ec026` | 30 | — | 0 |
| `ctx_singular_slt` | `ProbabilityTheory.stdGaussian` | ∃ bad, (∀ (n : ℕ), MeasurableSet (bad n)) ∧ Filter.Tendst… | `373555a2` | 0 | — | 0 |
| `ctx_singular_slt` | `ProbabilityTheory.stdGaussian` | (∃ bad, (∀ (n : ℕ), MeasurableSet (bad n)) ∧ Filter.Tends… | `8e3d64d0` | 0 | — | 0 |
| `ctx_singular_slt` | `Real.decidableLE` | (Matrix.of fun a b => if h : ↑a = ↑b ∧ ↑a < k_2 then if r… | `da1db9ac` | 1 | — | 0 |
| `ctx_singular_slt` | `Set.EqOn` | Set.EqOn g f_2 (Set.Icc r r_1) | `9f6ef9d6` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (f : ℝ → OpenTh… | `d3f15706` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (t : ℝ), r_1 * … | `63e6fda8` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ε ^ r < r_1 | `09b4facb` | 5 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < 1 | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (f_1 : ℝ → Open… | `3c796ff5` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (t : ℝ), r_1 * … | `63e6fda8` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (f_1 : ℝ → Open… | `e759ea9d` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (t : ℝ), 0 ≤ t … | `39a78fe9` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ t ≤ r_1 * Real.… | `f57c63fe` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (f_1 : ℝ → Open… | `07604230` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (T : ℝ) (f_1 : … | `31ad66a1` | 1 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ t ∈ Set.Icc (r … | `8fd60c77` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ t ∈ Set.Icc (r … | `9c3bb0b9` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (t : ℝ), 0 ≤ t … | `935d047b` | 2 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (f : ℝ → OpenTh… | `ec25c8ee` | 0 | — | 0 |
| `ctx_singular_slt` | `Set.Ioi` | ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (f : ℝ → OpenTh… | `92d448c1` | 0 | — | 0 |
| `ctx_singular_slt` | `WithLp.ofLp` | MeasureTheory.volume {y \| ∃ i, y.ofLp i = 0} = 0 | `980b4b63` | 103 | — | 0 |
| `ctx_singular_slt` | `WithLp.ofLp` | ∃ i, v_EuclideanSpace.ofLp i = 0 ∧ f i ≠ 0 | `63a0ea03` | 0 | — | 0 |
| `ctx_training_dynamics` | `Continuous` | Continuous f | `0d76bd3d` | 3 | `9516efc8` | 0 |
| `ctx_training_dynamics` | `ContinuousLinearMap.comp` | OpenTheory.KernelRidge.kernelHessian v_ContinuousLinearMa… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `ContinuousLinearMap.comp` | v_ContinuousLinearMap ∘SL OpenTheory.RidgeRisk.hessianInv… | `7f3bc9f7` | 7 | — | 0 |
| `ctx_training_dynamics` | `Function.Bijective` | Function.Bijective ⇑(OpenTheory.KernelRidge.kernelHessian… | `7f3bc9f7` | 7 | — | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | f (x - OpenTheory.LocalSharpnessDescent.adaptiveStep r_2 … | `78054081` | 0 | — | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | f (x - r • y) ≤ f x - OpenTheory.LocalSharpnessDescent.st… | `eacd5cb4` | 0 | — | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | f (x - OpenTheory.LocalSharpnessDescent.adaptiveStep r • … | `a6839366` | 0 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.FeatureStep.sampleLoss ((… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.FeatureStep.preactivation… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun s => OpenTheory.MultiStepSpectralBias.mod… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun s => Real.exp (r * s) * r_1) (r * (Real.e… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun t => (OpenTheory.FeatureStep.replaceEntry… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun z => OpenTheory.FeatureStep.sampleLoss z … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `Inner.inner` | inner ℝ (OpenTheory.MLPLocalSharpness.batchGrad v_TwoLaye… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `Inner.inner` | inner ℝ ((OpenTheory.KernelRidge.kernelHessian v_Continuo… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `Inner.inner` | inner ℝ ((OpenTheory.RidgeRisk.hessianInv v_ContinuousLin… | `7f3bc9f7` | 7 | — | 0 |
| `ctx_training_dynamics` | `LinearMap.IsSymmetric` | (↑(OpenTheory.RidgeRisk.hat v_ContinuousLinearMap r r_1 h… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `Matrix` | ∑ j, (v_Matrix * v_Matrix_1) v_Fin j ^ 2 = ∑ j, (v_Matrix… | `46d87a42` | 6 | — | 0 |
| `ctx_training_dynamics` | `Measurable` | Measurable (OpenTheory.TrainedRidge.normalizedLoss r r_1 … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `Measurable` | Measurable f | `816cabc4` | 4 | — | 0 |
| `ctx_training_dynamics` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun z => ‖OpenTheory.MLPFixedDe… | `889ef663` | 0 | — | 0 |
| `ctx_training_dynamics` | `Module.finrank` | Module.finrank ℝ ↥(↑(OpenTheory.KernelRidge.kernelOp v_Co… | `02f5847d` | 2 | — | 0 |
| `ctx_training_dynamics` | `Nat.iterate` | \|g k - f^[k] (g 0)\| ≤ ↑k * r | `fe1c9f0c` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖g k_1 - f^[k_1] (g 0)‖ ≤ r_1 / (1 - r) | `c7722fe2` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖g k_1 - f^[k_1] (g 0)‖ ≤ ↑k_1 * r | `358b65fb` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖f k_3‖ ≤ r_1 / √(↑k_2 * r) | `032fdd81` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖v_Parameters_1‖ ≤ r_1 / √(↑k_2 * r) | `9df63ea3` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_1 f - f… | `4d243b7f` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `0e38c054` | 29 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.multiHeadOutput f f_2 f_3 f… | `a23bec47` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `ba55df90` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput (OpenTheory.InContextRetr… | `e2bd12e6` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.initialOutput v_TwoLayerNet ℓ … | `d20478ac` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.JointPLConvergence.unregGrad v_TwoLayerNet ℓ … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ∫ (z : OpenTheory.Parameters k_1), ‖(OpenTheory.RidgeRisk… | `f9aa2f0c` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.postAttentionBlock f x (Ope… | `00fac476` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPBatchTrajectory.batchShiftEnvelop… | `812105ed` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `08f7ada5` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖v_ContinuousLinearMa… | `3f9361ab` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.ablatedMultiHeadOutput (f x… | `96ee033c` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_2 f - O… | `0a807ee9`, `9249c8a8` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `6010174a` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `79d937c3` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchStep v_TwoLa… | `a43bb250` | 3 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_3… | `55bf399c` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.features (OpenTheory.MLPTrajec… | `33b508f4` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.RidgeRisk.ridgeSolution (OpenTheory.MLPFixedD… | `2f7d8283` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput (OpenTheory.InContextRetr… | `22ee8ad1` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `1f26d8b0` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_2 f - O… | `ba3a32af`, `1de709a3` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchBounds.output v_TwoLayerNet ℓ v_Matri… | `d17fff61` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.flatten v_Matrix‖ ^ 2 = ∑ i, ∑… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | 0 ≤ ∑ h ∈ v_Finsetᶜ, ‖f h‖ * g h | `e16f1151` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPContractive.uniformShiftEnvelope … | `267b2fdf` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPContractive.uniformShiftEnvelope … | `267b2fdf` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ∫ (z : OpenTheory.Parameters k_1), ‖v_ContinuousLinearMap… | `a0a088fd` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPBatchTrajectory.batchShiftEnvelop… | `812105ed` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖(OpenTheory.RidgeRisk.hat v_ContinuousLinearMap r r_1 hc… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖v_ContinuousLinearMa… | `3e524623` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.postAttentionBlock f x (Ope… | `e5cc8eec` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `ef6cfa4b` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.linearBatchStep v_TwoLayer… | `87089aa1` | 10 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖f z - v_ContinuousLi… | `6a72df5b` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.residualTrajectory k_1 (f v… | `c0fd870b` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPEndpoint.jacobian v_TwoLayerNet f‖ ^ 2 = O… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.residualTrajectory k f x - … | `acfcffcd` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `06510a18` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `150b703b` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `baf626dc` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `4b20c95a` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPLocalSharpness.stepRemainder v_TwoLayerNet… | `a1c720ae` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_1 f - f… | `dec7ee4e` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `f7134591` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖(OpenTheory.MLPBatchTrajectory.batchDesign v_TwoLayerNet… | `52b22909` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖r_1 • v_ContinuousLinearMap ((OpenTheory.RidgeRisk.hessi… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖(OpenTheory.KernelRi… | `3e524623` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `2fb94caa` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `7e34a905` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_1 f - f… | `1e3b435c` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `3c994ae5` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.design (OpenTheory.MLPTrajecto… | `6b7dd854` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_4… | `7bc9761f` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.features v_TwoLayerNet f‖ ≤ √↑… | `efbd5b8a` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.design v_TwoLayerNet ℓ‖ ≤ √↑k_… | `52b22909` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `69f780b0` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput (OpenTheory.InContextRetr… | `bc891724` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `ec2f1787` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `ffe532d2` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.headContribution f g f_2 f_… | `5c9fa50b` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_3… | `1618e887` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory v… | `a2d71ebf` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchStep v_TwoLa… | `4f80053f` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `52b22909` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory v… | `7e34a905` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_2), ‖OpenTheory.MLPFixedD… | `889ef663` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖(ContinuousLinearMap.adjoint (OpenTheory.MLPFixedDesign.… | `785a10dd` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ∫ (z : OpenTheory.Parameters k_1), ‖(OpenTheory.RidgeRisk… | `f9aa2f0c` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖f k_3‖ ≤ r_2 / √(↑k_2 * r) ∧ ‖OpenTheory.MLPBatchTraject… | `2fb94caa` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have q := Optim.GD.q r r_1 (OpenTheory.Ridge.smoothness (… | `87089aa1` | 10 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Attention.rowOutput` | OpenTheory.Attention.rowOutput v_Tensor v_Tensor_2 f - Op… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Attention.rowOutput` | OpenTheory.Attention.rowOutput v_Tensor v_Tensor_2 f - Op… | `fa9208d0` | 5 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.ablateSingleHead` | OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_3 … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | v_ContinuousLinearMap (OpenTheory.AttentionAblation.ablat… | `421db93d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | (∀ (z : γ), v_ContinuousLinearMap (OpenTheory.AttentionAb… | `c0cb02a9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_3 … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.headContribution` | OpenTheory.AttentionAblation.headContribution f g f_2 f_3… | `432924b5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | (OpenTheory.AttentionAblation.residualPerturbationEnvelop… | `7c83fd54` | 36 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | 0 ≤ OpenTheory.AttentionAblation.residualPerturbationEnve… | `3f9ea33f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | OpenTheory.AttentionAblation.residualPerturbationEnvelope… | `15d0836b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | (OpenTheory.AttentionAblation.residualPerturbationEnvelop… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | 0 ≤ OpenTheory.AttentionLogitStability.weightL1Diff v_Ten… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `f8459d0a` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `394ab362` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.archComplexity` | OpenTheory.ConvolutionalGeneralization.archComplexity (k … | `fa162e3c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.archComplexity` | OpenTheory.ConvolutionalGeneralization.archComplexity k ↑… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convAtDisplacement` | OpenTheory.ConvolutionalGeneralization.convAtDisplacement… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convAtDisplacement` | OpenTheory.ConvolutionalGeneralization.convAtDisplacement… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convAtDisplacement` | OpenTheory.ConvolutionalGeneralization.convAtDisplacement… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | \|∑ ch, v_ConvNet.α ch * OpenTheory.ConvolutionalGenerali… | `c77679d2` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | OpenTheory.ConvolutionalGeneralization.convFeatureMap v_C… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | OpenTheory.ConvolutionalGeneralization.convFeatureMap v_C… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | OpenTheory.ConvolutionalGeneralization.convFeatureMap v_C… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convForward` | \|OpenTheory.ConvolutionalGeneralization.convForward (Ope… | `c4d00589` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convForward` | OpenTheory.ConvolutionalGeneralization.convForward v_Conv… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | OpenTheory.ConvolutionalGeneralization.convLossLipConst k… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | 0 ≤ OpenTheory.ConvolutionalGeneralization.convLossLipCon… | `347d6fdd` | 25 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | OpenTheory.ConvolutionalGeneralization.convLossLipConst k… | `06b13661` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | OpenTheory.ConvolutionalGeneralization.convLossLipConst k… | `6a8573f8` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convParamLoss` | \|OpenTheory.ConvolutionalGeneralization.convParamLoss v_… | `421b44a3` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convPreShift` | \|OpenTheory.ConvolutionalGeneralization.convPreShift (Op… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convPreactivation` | OpenTheory.ConvolutionalGeneralization.convPreactivation … | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convPreactivation` | OpenTheory.ConvolutionalGeneralization.convPreactivation … | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.cyclicPatch` | OpenTheory.ConvolutionalGeneralization.cyclicPatch f g v_… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.cyclicPatch` | OpenTheory.ConvolutionalGeneralization.cyclicPatch f (Ope… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.flattenConv` | OpenTheory.ConvolutionalGeneralization.flattenConv (OpenT… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | OpenTheory.ConvolutionalGeneralization.patchEnergy f g v_… | `5a24c84f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | OpenTheory.ConvolutionalGeneralization.patchEnergy f g v_… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | 0 ≤ OpenTheory.ConvolutionalGeneralization.patchEnergy f … | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.spatialShift` | OpenTheory.ConvolutionalGeneralization.spatialShift v_Fin… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.spatialShift` | OpenTheory.ConvolutionalGeneralization.spatialShift v_Fin… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.spatialShift` | OpenTheory.ConvolutionalGeneralization.spatialShift 0 f =… | `56182927` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.unflattenConv` | OpenTheory.ConvolutionalGeneralization.unflattenConv (v_P… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.unflattenConv` | OpenTheory.ConvolutionalGeneralization.unflattenConv (Ope… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.DeepResidualScaling.deepResidual` | OpenTheory.DeepResidualScaling.deepResidual 0 f r g = g | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.DeepResidualScaling.deepResidual` | (OpenTheory.DeepResidualScaling.deepResidual k_1 f r fun … | `6d25b81b` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.DeepResidualScaling.deepResidual` | OpenTheory.DeepResidualScaling.deepResidual (k_1 + 1) f r… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.DeepResidualScaling.one_add_div_pow_le_exp` | (1 + r / ↑k) ^ k ≤ Real.exp r | `a203ee25` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.EmpiricalRisk` | OpenTheory.EmpiricalRisk v_Sample (f r_2) ≤ r + Real.exp … | `5352cfb8` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.inputEnergy` | 0 ≤ OpenTheory.FeatureStep.inputEnergy f | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.outputResidual` | \|OpenTheory.FeatureStep.outputResidual (OpenTheory.MLPTr… | `8a6ab544` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `895b242f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | ∑ i, v_TwoLayerNet.W₂ 0 i * deriv v_TwoLayerNet.act.σ (Op… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.MLPTraje… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `4f4b4012` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `c5611d64` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `c0fab6e3` | 6 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | r_1 ^ 3 ≤ \|OpenTheory.FeatureStep.preactivation (OpenThe… | `3761dbd7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.replaceEntry` | OpenTheory.FeatureStep.replaceEntry v_TwoLayerNet v_Fin v… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.bilinearScore` | OpenTheory.InContextRetrieval.bilinearScore r (ℓ v_Fin) ℓ… | `4fe043c5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.bilinearScore` | OpenTheory.InContextRetrieval.bilinearScore r (fun l => f… | `b47cb976` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.bilinearScore` | OpenTheory.InContextRetrieval.bilinearScore r (fun l => f… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.exp_neg_trajectory_margin_eq` | Real.exp (-(r + ↑k * r_1 * r_2)) = Real.exp (-r) * Real.e… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreStep` | OpenTheory.InContextRetrieval.scoreStep r f g v_Fin_1 ≤ O… | `aac28f01` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreTrajectory` | OpenTheory.InContextRetrieval.scoreTrajectory r f ℓ k_1 v… | `ad9d2a18` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreTrajectory` | OpenTheory.InContextRetrieval.scoreTrajectory r f ℓ 0 = f | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreTrajectory` | OpenTheory.InContextRetrieval.scoreTrajectory r f ℓ (k_1 … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.feature_learning_contraction_rate_strict_improvement` | 1 - r_1 ^ 2 / ↑k / r_2 < 1 - r ^ 2 / ↑k / r_2 ∧ (1 - r_1 … | `cb293630` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.joint_vs_single_layer_contraction_strict_improvement` | 1 - (r ^ 2 + r_1 ^ 2) / ↑k / r_2 < 1 - r ^ 2 / ↑k / r_2 ∧… | `8b86e39b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregGrad` | OpenTheory.JointPLConvergence.unregGrad v_TwoLayerNet ℓ v… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | 2 * ((r ^ 2 + r_1 ^ 2) / ↑k_2) * OpenTheory.JointPLConver… | `4720c5e9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | 0 ≤ OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `08f7ada5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet ℓ v_… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have r_u := OpenTheory.MLPBatchTrajectory.batchOutput v_T… | `8fcc95f3` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet ℓ v_… | `d528044c` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `914507e6` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet ℓ v_… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet ℓ v_… | `5009486d` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | 2 * (r ^ 2 / ↑k_2) * OpenTheory.JointPLConvergence.unregM… | `8a464cbe` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.KernelRidge.kernelHessian` | (OpenTheory.KernelRidge.kernelInv v_ContinuousLinearMap r… | `7f3bc9f7` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.KernelRidge.kernelInv` | (OpenTheory.KernelRidge.kernelHessian v_ContinuousLinearM… | `7f3bc9f7` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.KernelRidge.kernelInv` | (OpenTheory.KernelRidge.kernelInv v_ContinuousLinearMap r… | `7f3bc9f7` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.KernelRidge.kernelSmoother` | OpenTheory.KernelRidge.kernelSmoother v_ContinuousLinearM… | `4e7e4518` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have g := OpenTheory.MLPLocalSharpness.batchGrad v_TwoLay… | `b5d7df54` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have u := OpenTheory.MLPBatchTrajectory.nonlinearBatchTra… | `6a8d6a99` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | 0 ≤ OpenTheory.LocalSharpnessDescent.batchRegularizedObje… | `5a59d444` | 72 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `b5d7df54` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `ef6cfa4b` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `5009486d` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have u := OpenTheory.MLPBatchTrajectory.nonlinearBatchTra… | `f441e60f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `be3d7490` | 4 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have S_loc := OpenTheory.MLPLocalSharpness.mlpLocalSharpn… | `8c8fcc10` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.pl_trajectory_geometric_convergence` | f (g k) - r ≤ (1 - r_1 / r_2) ^ k * (f (g 0) - r) | `dd7f6125` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `02f5847d` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | 0 ≤ OpenTheory.LocalSharpnessDescent.stepProgress r r_1 r… | `519560e7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `e150c27c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `c22029ae` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `ea80d2ce` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress r r_1 r_2 ≤… | `4e841464` | 21 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchDesign` | OpenTheory.MLPBatchTrajectory.batchDesign v_TwoLayerNet ℓ… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchGrowth` | 1 ≤ OpenTheory.MLPBatchTrajectory.batchGrowth k k_1 r r_1… | `c6b6d8cb` | 15 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchOutput` | OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet ℓ… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchOutput` | OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet ℓ… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchOutput` | OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet ℓ… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchOutput` | OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet ℓ… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.linearBatchStep` | OpenTheory.MLPBatchTrajectory.linearBatchStep v_TwoLayerN… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.linearBatchStep` | OpenTheory.MLPBatchTrajectory.nonlinearBatchStep v_TwoLay… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.nonlinearBatchStep` | OpenTheory.MLPBatchTrajectory.nonlinearBatchStep v_TwoLay… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory` | OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory v_… | `7e34a905` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.unflatten` | OpenTheory.MLPBatchTrajectory.unflatten 0 = 0 | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.unflatten` | OpenTheory.MLPBatchTrajectory.unflatten (v_Parameters + v… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.unflatten` | ∑ i, ∑ j, OpenTheory.MLPBatchTrajectory.unflatten v_Param… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.unflatten` | OpenTheory.MLPBatchTrajectory.unflatten (OpenTheory.MLPFi… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.kernel` | 0 ≤ OpenTheory.MLPComparison.kernel v_TwoLayerNet f | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.kernel` | \|OpenTheory.MLPComparison.crossKernel v_TwoLayerNet f v_… | `e1bb1522` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.linearPrediction` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `ac4a8fd8` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.linearPrediction` | have D := ↑k_2 * (r_1 * r_5 * r_3 * r_4 * OpenTheory.Feat… | `20723bd2` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.predictionStep` | \|OpenTheory.MLPComparison.predictionStep v_TwoLayerNet f… | `360431cc` | 5 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.predictionStep` | OpenTheory.MLPTrajectory.linearizedForward v_TwoLayerNet … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearRate` | OpenTheory.MLPContractive.nonlinearRate k k_1 r r_1 r_2 r… | `80cd1630` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearRate` | OpenTheory.MLPContractive.nonlinearRate k k_1 r r_1 r_2 r… | `baf070f1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearRate` | 0 ≤ OpenTheory.MLPContractive.nonlinearRate k k_1 r_1 r r… | `5bc4574a` | 11 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearStepConst` | 0 ≤ OpenTheory.MLPContractive.nonlinearStepConst k k_1 r … | `c6b6d8cb` | 15 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.uniformNormEnvelope` | 0 ≤ OpenTheory.MLPContractive.uniformNormEnvelope k k_1 r… | `a9da0fb3` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.uniformResidualEnvelope` | 0 ≤ OpenTheory.MLPContractive.uniformResidualEnvelope k k… | `a9da0fb3` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.uniformShiftEnvelope` | 0 ≤ OpenTheory.MLPContractive.uniformShiftEnvelope k k_1 … | `a9da0fb3` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | Filter.Tendsto (OpenTheory.MLPComparison.linearPrediction… | `eabfb4bd` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | OpenTheory.MLPComparison.predictionStep v_TwoLayerNet f r… | `cda5fa6b` | 14 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | \|OpenTheory.MLPComparison.linearPrediction v_TwoLayerNet… | `cda5fa6b` | 14 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | have D := ↑k_2 * (r_1 * r_5 * r_3 * r_4 * OpenTheory.Feat… | `0acd547d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | \|v_TwoLayerNet.forward f - OpenTheory.MLPEndpoint.endpoi… | `d2e2fcc7` | 38 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `08249e7d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.ridgeWeights` | (OpenTheory.MLPEndpoint.design v_TwoLayerNet f) (OpenTheo… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPFixedDesign.design` | OpenTheory.MLPFixedDesign.design (OpenTheory.MLPTrajector… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPFixedDesign.flatten` | OpenTheory.MLPFixedDesign.flatten 0 = 0 | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPFixedDesign.flatten` | OpenTheory.MLPFixedDesign.flatten (OpenTheory.MLPBatchTra… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPFixedDesign.initialOutput` | OpenTheory.MLPFixedDesign.initialOutput (OpenTheory.MLPTr… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | 0 < OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 … | `474f9245` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | 0 < OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 … | `b69e3bbe` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | r ≤ OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 … | `44d5ddca` | 13 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 r r_… | `28ce3227` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 r r_… | `80cd1630` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpOutputCurv` | 0 ≤ OpenTheory.MLPLocalSharpness.mlpOutputCurv k k_1 r r_… | `347d6fdd` | 25 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpOutputLip` | 0 ≤ OpenTheory.MLPLocalSharpness.mlpOutputLip k k_1 r r_1… | `347d6fdd` | 25 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPResidual.growth` | 1 ≤ OpenTheory.MLPResidual.growth k r r_1 r_2 r_3 | `c6b6d8cb` | 15 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.atDisplacement` | OpenTheory.MLPTrajectory.atDisplacement (OpenTheory.MLPTr… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.atDisplacement` | OpenTheory.MLPTrajectory.atDisplacement (OpenTheory.MLPTr… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.atDisplacement` | OpenTheory.MLPTrajectory.atDisplacement (OpenTheory.MLPTr… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `9b294f9c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | OpenTheory.MLPTrajectory.linearizedForward v_TwoLayerNet … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | OpenTheory.MLPTrajectory.linearizedForward v_TwoLayerNet … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `c4cb6951` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPBatchT… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPTrajec… | `d610914a` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPTrajecto… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPBatchT… | `7e34a905` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPBatchT… | `baf626dc` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPTrajec… | `f9cae64f` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPBatchT… | `241ef3bf` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.regularizedStep` | v_TwoLayerNet.W₁ v_Fin v_Fin_1 + OpenTheory.MLPTrajectory… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MuPScaling.input_dim_pos` | 0 < ↑k | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | OpenTheory.MultiStepSpectralBias.modeAmpCont r r_2 r_3 ≤ … | `8e268a48` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | 0 < OpenTheory.MultiStepSpectralBias.modeAmpCont r r_1 r_2 | `cda5fa6b` | 14 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | OpenTheory.MultiStepSpectralBias.modeAmpCont r r_1 r_3 ≤ … | `2bdb4fe6` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | 0 ≤ OpenTheory.MultiStepSpectralBias.modeAmpCont r r_1 r_2 | `c04bea11` | 71 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | OpenTheory.MultiStepSpectralBias.modeAmpCont r 0 r_1 = r_1 | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | OpenTheory.MultiStepSpectralBias.modeAmpDisc r r_1 k r_3 … | `99917c5e` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | r_2 < OpenTheory.MultiStepSpectralBias.modeAmpDisc r r_1 … | `95e98922` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | OpenTheory.MultiStepSpectralBias.modeAmpDisc r r_1 0 r_2 … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | OpenTheory.MultiStepSpectralBias.modeAmpDisc r r_1 (k + 1… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | r_2 < r_3 ∧ 1 - r_3 ^ 2 / ↑k_1 / r_4 < 1 - r_2 ^ 2 / ↑k_1… | `6f68114a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.multistep_kernel_strict_growth` | r_2 < r_3 | `f0400b1d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `516437aa` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `5e4d23e1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `e0136dfd` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `754eac02` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `a930c58c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `d0231b32` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | have rad := OpenTheory.MLPContractive.uniformNormEnvelope… | `0e537652` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress (fun x => … | `6a1f477e` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress (OpenTheor… | `6a1f477e` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress (fun x => … | `02f5847d` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress f g v_Para… | `accc9922` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress (OpenTheor… | `accc9922` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.l1Norm` | 0 ≤ OpenTheory.PreconditionedDescent.l1Norm v_Parameters | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.optimalDiagStep` | OpenTheory.PreconditionedDescent.optimalDiagStep f v_Fin … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (g k_1) - r ≤ (1 - r_1) ^ k_1 * (f (g 0) - r) | `f4f0985d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (OpenTheory.PreconditionedDescent.preconditionedStep (O… | `4614a6dc` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (OpenTheory.PreconditionedDescent.preconditionedStep (O… | `aab4b87a` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (OpenTheory.PreconditionedDescent.preconditionedStep g … | `d3f09884` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.realSign` | r * OpenTheory.PreconditionedDescent.realSign r = \|r\| | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.realSign` | OpenTheory.PreconditionedDescent.realSign r * r = \|r\| | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.realSign` | 0 ≤ OpenTheory.PreconditionedDescent.realSign r ^ 2 | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.realSign` | OpenTheory.PreconditionedDescent.realSign r ^ 2 ≤ 1 | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress r v_Pa… | `e11920d4` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress r v_Pa… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.coordProgress (OpenTheor… | `3c393fd6` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress r v_Pa… | `1983abeb` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress r v_Pa… | `cd79d623` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.signStep` | OpenTheory.PreconditionedDescent.signStep r v_Parameters … | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.signStep` | f (OpenTheory.PreconditionedDescent.signStep r v_Paramete… | `e7cd0d98`, `df2b9499` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.signStep` | f (OpenTheory.PreconditionedDescent.signStep (OpenTheory.… | `5d965d92` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.grad` | OpenTheory.Ridge.grad v_ContinuousLinearMap v_Parameters … | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.hessian` | (OpenTheory.RidgeRisk.hessianInv v_ContinuousLinearMap r … | `7f3bc9f7` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.objective` | ∃ w, (∀ (v : OpenTheory.MLPEndpoint.TangentParameters k k… | `d2e2fcc7` | 38 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.objective` | OpenTheory.Ridge.objective v_ContinuousLinearMap v_Parame… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.degreesOfFreedom` | OpenTheory.RidgeRisk.degreesOfFreedom v_ContinuousLinearM… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.degreesOfFreedom` | 0 ≤ OpenTheory.RidgeRisk.degreesOfFreedom v_ContinuousLin… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.hat` | OpenTheory.RidgeRisk.hat v_ContinuousLinearMap r r_1 hc h… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.hessianInv` | (OpenTheory.Ridge.hessian v_ContinuousLinearMap r r_1) ((… | `7f3bc9f7` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.hessianInv` | (OpenTheory.RidgeRisk.hessianInv v_ContinuousLinearMap r … | `7f3bc9f7` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | v_ContinuousLinearMap (OpenTheory.RidgeRisk.ridgeSolution… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | (OpenTheory.Ridge.hessian v_ContinuousLinearMap r r_1) (O… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | ∃ uStar, uStar = OpenTheory.RidgeRisk.ridgeSolution (Open… | `69d9b46b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | v_ContinuousLinearMap (OpenTheory.RidgeRisk.ridgeSolution… | `bc8c57be` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | v_ContinuousLinearMap (OpenTheory.RidgeRisk.ridgeSolution… | `9f32ffae` | 24 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | ∃ xStar, xStar = OpenTheory.RidgeRisk.ridgeSolution v_Con… | `b7efff06` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.bulk` | 0 < ↑k ∧ 1 < (1 + r * v_SpectralGap.leading) / (1 + r * v… | `7895cbb7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.bulk` | ((1 + r * v_SpectralGap.leading) / (1 + r * v_SpectralGap… | `3459f0f2` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.bulk` | 1 + r * v_SpectralGap.gap / (1 + r * v_SpectralGap.bulk) … | `99340c2f` | 45 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 1 - r_2 / r_1 * Real.exp (-2 * v_SpectralGap.gap * r) ≤ O… | `8dc843c9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 1 - r_2 / r_1 * Real.exp (-2 * v_SpikedModel.gap.gap * r)… | `df296356` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 0 < 2 * v_MuPScaling.lr_W1 * v_SpectralGap.gap ∧ 1 - r_2 … | `dcd8b5d7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | r_4 * r_1 ≤ Real.exp (-2 * v_SpectralGap.gap * r) * (r_3 … | `01da4392` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | r_4 / r_3 ≤ r_2 / r_1 * Real.exp (-2 * v_SpectralGap.gap … | `01da4392` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.leading` | 0 < v_SpectralGap.leading | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.leading` | 1 - r_2 / r_1 * ((1 + r * v_SpectralGap.bulk) / (1 + r * … | `7895cbb7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.leading` | r_4 / r_3 ≤ r_2 / r_1 * ((1 + r * v_SpectralGap.bulk) / (… | `3459f0f2` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | (OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerNet… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `5e822861` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `2d844254` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `98e1d6f1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `e42d2774` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.boundedSet` | MeasurableSet (OpenTheory.TrainedRidge.boundedSet k r r_1) | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.normalizedLoss` | OpenTheory.TrainedRidge.normalizedLoss r r_1 r_2 v_Parame… | `6a2f2448` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.normalizedLoss` | \|OpenTheory.TrainedRidge.normalizedLoss r r_1 r_2 v_Para… | `859fb973` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.normalizedLoss` | 0 ≤ OpenTheory.TrainedRidge.normalizedLoss r r_1 r_2 v_Pa… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.normalizedLoss` | OpenTheory.TrainedRidge.normalizedLoss r r_1 r_2 v_Parame… | `6a2f2448` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.paramLoss` | \|OpenTheory.TrajectoryGeneralization.paramLoss v_TwoLaye… | `406d483f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.paramLoss` | \|OpenTheory.TrajectoryGeneralization.paramLoss v_TwoLaye… | `1a19d002` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | ∃ models, (∀ g ∈ models, g ∈ OpenTheory.TrajectoryGeneral… | `3ef3c418` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.ConvolutionalGeneralization.convLoss… | `c9501a9a` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.TrajectoryGeneralization.paramLossLi… | `47ec6998` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.ConvolutionalGeneralization.convLoss… | `ef6afdb7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.TrajectoryGeneralization.paramLossLi… | `f1833746` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | ∃ models, (∀ g ∈ models, g ∈ OpenTheory.TrajectoryGeneral… | `93acc4cc` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TransformerGeneralization.transformerParamLoss` | \|OpenTheory.TransformerGeneralization.transformerParamLo… | `cfb5e761` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.act` | ∃ m net, net.act = v_ActivationFunction ∧ OpenTheory.empi… | `07b58f95` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.act` | ∃ net, net.act = v_ActivationFunction ∧ (∀ (j : Fin k_1),… | `61a54dba` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.act` | (OpenTheory.subspaceLiftNet v_SpikedModel v_TwoLayerNet).… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.act` | ∃ m net, net.act = v_ActivationFunction ∧ OpenTheory.empi… | `8144582d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | v_TwoLayerNet.forward f = ∑ i, v_TwoLayerNet.W₂ 0 i * v_T… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | v_TwoLayerNet.forward f = ∑ k_2, v_TwoLayerNet.W₂ 0 k_2 *… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | ∃ C, \|v_TwoLayerNet.forward f - v_TwoLayerNet.forward g\… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | (v_TwoLayerNet.forward fun x => 0) = (∑ k_2, v_TwoLayerNe… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `efbd5b8a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | (OpenTheory.subspaceLiftNet v_SpikedModel v_TwoLayerNet).… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | \|v_TwoLayerNet.forward f - v_TwoLayerNet.forward g\| ≤ (… | `937cf31e` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `65bfee1a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | have S := \|v_TwoLayerNet.forward f - r\| + r_6; have R :… | `2f27c8b0` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.alignment` | 0 ≤ OpenTheory.alignment v_Matrix v_Matrix_1 | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.alignment` | OpenTheory.alignment v_Matrix v_Matrix_1 ≤ 1 | `46d87a42` | 6 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.dotProduct` | OpenTheory.dotProduct f g ≤ OpenTheory.l2Norm f * OpenThe… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.empiricalApproxError` | OpenTheory.empiricalApproxError (OpenTheory.subspaceLiftN… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.empiricalApproxError` | OpenTheory.empiricalApproxError v_TwoLayerNet (fun x => f… | `b53b7392` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.empiricalApproxError` | OpenTheory.empiricalApproxError v_TwoLayerNet f v_Sample … | `73440269` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix - v_Matrix * v_Matrix_1)… | `46d87a42` | 6 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix - v_Matrix * v_Matrix_1)… | `2cdc459e` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix * v_Matrix_1) ≤ OpenTheo… | `46d87a42` | 6 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧ r / (r + r_1) ≤ Ope… | `6086b387` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | 0 ≤ OpenTheory.frobeniusSq v_Matrix | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun x => 0) = 0 | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.residualStep f v_R… | `9bfee774` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm f - OpenTheory.l2Norm g ≤ OpenTheory.l2… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => f i - g i) = OpenTheory.l2Nor… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.residualStep f v_R… | `524afd2c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.DeepResidualScalin… | `2a4312a9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.DeepResidualScalin… | `35cd1c3f` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm (OpenTheory.DeepResidualScaling.deepRes… | `552efc8f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => r * f i) = \|r\| * OpenTheory… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (1 - \|r\| * r_2) * OpenTheory.l2Norm f ≤ OpenTheory.l2No… | `cfd18ebb` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => f i - f_2 i) ≤ (OpenTheory.l2… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm f ^ 2 = ∑ i, f i ^ 2 | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => f i + g i) ≤ OpenTheory.l2Nor… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | ∃ lip, 0 ≤ lip ∧ lip ≤ 1 + r_1 / √↑k_1 ∧ ∀ (x y : Fin k →… | `524afd2c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => -f i) = OpenTheory.l2Norm f | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.residualStep f v_R… | `70a4c8bd` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.DeepResidualScalin… | `cafeb796` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | 0 ≤ OpenTheory.l2Norm f | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg ℓ f v_TwoLayerNet.forward\| ≤ … | `5ae5c95b` | 12 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.residualStep` | OpenTheory.residualStep f v_ResidualBranch r = fun i => f… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.subspaceLiftWeights` | ∑ j, OpenTheory.subspaceLiftWeights hk v_Matrix v_Fin j *… | `6cb31bc2` | 0 | — | 0 |
| `ctx_training_dynamics` | `StatLean.StatisticalLearning.empRisk` | StatLean.StatisticalLearning.empRisk (OpenTheory.TrainedR… | `6df1bfa0` | 0 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.Attention.rowWeights v_Tensor v_Tensor_1).get… | `a78cb224` | 0 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.Attention.rowWeights v_Tensor v_Tensor_1).get… | `7b51f835` | 3 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.InContextRetrieval.maskTensor f).getScalar v_… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | ∑ j ∈ Finset.univ.erase v_Fin, (OpenTheory.Attention.rowW… | `0e6604cf` | 3 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | 1 - (OpenTheory.Attention.rowWeights (OpenTheory.InContex… | `3d5161ff` | 2 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.InContextRetrieval.scoreTensor f).getScalar v… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.InContextRetrieval.scoreTensor (OpenTheory.In… | `f95ab37c` | 0 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | 1 - (OpenTheory.Attention.rowWeights (OpenTheory.InContex… | `3d5161ff` | 2 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (∀ (j : Fin k), j ≠ v_Fin → (OpenTheory.Attention.rowWeig… | `b2e59d86` | 2 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | ∑ j ∈ Finset.univ.erase v_Fin, (OpenTheory.Attention.rowW… | `cd3621e7` | 2 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.Torch.legacyForward v_TwoLayerNet (OpenTheory… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | ∑ i, v_Parameters.ofLp i ^ 2 / (2 * r) ≤ OpenTheory.Preco… | `e11920d4` | 0 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | ∑ i, r * OpenTheory.PreconditionedDescent.realSign (v_Par… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | OpenTheory.PreconditionedDescent.signStepVec r v_Paramete… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | (OpenTheory.PreconditionedDescent.signStep r v_Parameters… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | (OpenTheory.PreconditionedDescent.preconditionedStep f v_… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | ∑ i, v_Parameters.ofLp i ^ 2 / (2 * r) < OpenTheory.Preco… | `cd79d623` | 0 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | OpenTheory.PreconditionedDescent.coordProgress (OpenTheor… | `3c393fd6` | 1 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | (OpenTheory.MLPFixedDesign.predict v_TwoLayerNet ℓ (OpenT… | `9516efc8` | 234 | — | 0 |
| `ctx_training_dynamics` | `deriv` | \|f r_1 - f r_2 - deriv f r_2 * (r_1 - r_2)\| ≤ r * \|r_1… | `73526d63` | 0 | — | 0 |

## Multi-Polarity `(Region × Claim Template)` Generative Frontier Grid

*Showing 849 boundary cells (1988 purely `inherited-proved` interior cells collapsed — see `frontier-brackets.json` for full cell index).*

| Context | Region | Claim Template | Cell Status | Proved / Inherited+ | Disproved / Inherited− | Open Conjectures |
|---|---|---|---|---:|---:|---:|
| `ctx_coupled_stability_robustness` | Continuous f ∧ OpensMeasurableSpace α… [5e066f] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | OpensMeasurableSpace α ∧ LipschitzWith… [72834a] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) [0bbbb4] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetric… [323905] | `identifiable` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ∀ (i : α), ProbabilityTheory.IsMarkovK… [9bf7e9] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | E ⊆ E_1 [5cf831] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) [0bbbb4] | `risk_upper` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ctx.adaptLaw = ctx.pretrainSetting.law [b159af] | `risk_upper` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_2 ∧ r + r_2 ≤ r_1 ∧ 0 ≤ r ∧ 0 <… [a18902] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [d487e0] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [9ad868] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [9856d3] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [6b49a3] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1… [cc289a] | `risk_upper` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | r + r_2 ≠ 0 ∧ r_1 + r_2 ≠ 0 [4604c7] | `risk_upper` | `covered-proved` | 3 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_2 ∧ r * r_4 ^ 2 < r_2 * r_3 ^ 2… [84fc67] | `risk_upper` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_2… [c84494] | `risk_upper` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [75d193] | `risk_upper` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_1 [278ad1] | `risk_upper` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∃ i₀, v_TwoLayerNet.W₂ 0 i₀ ≠ 0 ∧ deri… [eaeb6e] | `risk_upper` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | Continuous f ∧ OpensMeasurableSpace α… [51e7f5] | `risk_upper` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∑ w, g w = 1 ∧ ∑ w, g w * f_2 w ^ 2 =… [bb5ef7] | `risk_upper` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_2 ∧ 0 ≤ r ∧ r < r_1 ∧ r_3 ≠ 0 [56382f] | `risk_upper` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpensMeasurableSpace α ∧ LipschitzWith… [523427] | `risk_upper` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_1 [2b5616] | `risk_upper` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_2… [279a80] | `risk_upper` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | (1 + r * v_SpectralGap.leading) ^ (2 *… [f30b00] | `risk_upper` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_full` | ContinuousYZ(g) ∧ ContinuousXY(f) [7c8da0] | `stability_robustness` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_full` | ContinuousXY(f) [e1cf11] | `stability_robustness` | `covered-mixed` | 1 / 0 | 1 / 1 | 0 |
| `ctx_full` | LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) [79b2b5] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_full` | CostLeYZ(g, B₂) [0f4b18] | `stability_robustness` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
| `ctx_full` | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ… [d70fa3] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_full` | ProbLeX(E₂, δ₂) [9d36dc] | `stability_robustness` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
| `ctx_full` | ContinuousXZ(compXYZ(g, f)) [0078b9] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_full` | ProbLeX(E₁, δ₁) ∧ ProbLeX(E₂, δ₂) [5c5315] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_full` | MeasurableXY(f) [f89963] | `stability_robustness` | `inherited-disproved` | 0 / 0 | 0 / 2 | 1 |
| `ctx_full` | CostLeXY(f, B₁) [47e638] | `stability_robustness` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
| `ctx_full` | CostLeYZ(g, B₂) ∧ CostLeXY(f, B₁) [f21506] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_full` | LipschitzYZ(L₂, g) [6ac5ac] | `stability_robustness` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
| `ctx_full` | LipschitzXY(L₁, f) [8fbda5] | `stability_robustness` | `covered-mixed` | 1 / 1 | 1 / 0 | 1 |
| `ctx_full` | ⊤ (empty assumptions) [1657e8] | `stability_robustness` | `inherited-disproved` | 0 / 0 | 0 / 4 | 0 |
| `ctx_full` | ProbLeX(E₁, δ₁) [7fd217] | `stability_robustness` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.… [7b6d3f] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | Nonempty α ∧ MeasureTheory.IsProbabili… [3d5d66] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | Nonempty β [9032d8] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | Nonempty γ ∧ Nonempty β [d6bd7e] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_generative_dro` | k ≤ Fintype.card Bool [1fe889] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | OpenTheory.Generative.WellPosedSetting… [461192] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | Nonempty α ∧ Nonempty β ∧ MeasureTheor… [84b8a1] | `risk_upper` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_generative_dro` | OpenTheory.Generative.WellPosedSetting… [b18524] | `risk_upper` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_generative_dro` | ⊤ (empty assumptions) [b6120b] | `risk_upper` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 [926132] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Ope… [c53ef2] | `gen_gap` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.Probability.IsCoupling μ μ_… [67492f] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀… [94b262] | `minimax_lower` | `covered-proved` | 1 / 13 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ ∧… [4b8c6e] | `minimax_lower` | `covered-proved` | 4 / 7 | 0 / 0 | 0 |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ Me… [b54b2e] | `minimax_lower` | `covered-proved` | 3 / 9 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1… [92d055] | `minimax_lower` | `covered-proved` | 2 / 10 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.popu… [fa88ad] | `minimax_lower` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.popu… [88211a] | `minimax_lower` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (x_2 y : α), edist x_2 y ≤ e ∧ Measu… [4f4099] | `minimax_lower` | `covered-proved` | 2 / 9 | 0 / 0 | 0 |
| `ctx_info_theory` | ⊤ (empty assumptions) [f1aff1] | `minimax_lower` | `covered-proved` | 6 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.popu… [99d87b] | `minimax_lower` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.popu… [c28bf0] | `minimax_lower` | `covered-proved` | 1 / 8 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (x : α), f x ≤ 1 ∧ ∀ (x : α), 0 ≤ f… [b2d62c] | `minimax_lower` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀… [73544d] | `minimax_lower` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ Prob… [89253e] | `minimax_lower` | `covered-proved` | 1 / 11 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable… [beba07] | `minimax_lower` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ Meas… [b4c81b] | `minimax_lower` | `covered-proved` | 4 / 7 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ Meas… [4919b7] | `minimax_lower` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1… [a1a500] | `minimax_lower` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasurableSet E [d6bdda] | `minimax_lower` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ_1 [961cd0] | `minimax_lower` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (ω : α), e ≤ f ω + g ω ∧ MeasureTheo… [81427d] | `minimax_lower` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_info_theory` | μ Set.univ = μ_1 Set.univ ∧ MeasureThe… [38d6cf] | `minimax_lower` | `covered-proved` | 1 / 11 | 0 / 0 | 0 |
| `ctx_info_theory` | μ Set.univ = μ_1 Set.univ ∧ MeasureThe… [6c3c00] | `minimax_lower` | `covered-proved` | 1 / 11 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheo… [23b55a] | `minimax_lower` | `covered-proved` | 1 / 11 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1… [31730a] | `minimax_lower` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1… [9118b2] | `minimax_lower` | `covered-proved` | 3 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ Me… [44f396] | `minimax_lower` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_info_theory` | Measurable f [c42928] | `minimax_lower` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasurableSet E ∧ MeasureTheory.IsFini… [663d56] | `minimax_lower` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_info_theory` | NeZero k ∧ ∀ (j : Fin k_3), 0 ≤ g j [a05080] | `risk_upper` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_info_theory` | Function.Injective f [e1af8b] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | k ≤ k_1 [0d8399] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 [926132] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Mea… [2b3189] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_info_theory` | ⊤ (empty assumptions) [f1aff1] | `risk_upper` | `covered-proved` | 19 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | 0 < k_3 ∧ k_2 ≤ k_3 [9ccf61] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | Measurable (ℓ x) [b0e261] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasurableSet E ∧ MeasureTheory.IsProb… [d70c19] | `risk_upper` | `covered-proved` | 3 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | r ∈ Set.Icc 0 1 [b5a88f] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | r ∈ Set.Icc 0 1 ∧ k_1 ≤ k_2 [97b941] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.BinomialTail.binomCdf n k r… [ed0982] | `risk_upper` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ [ef2045] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.Probability.IsCoupling μ μ_… [5978de] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | NeZero k ∧ 0 ≤ r [0897b1] | `risk_upper` | `covered-proved` | 2 / 25 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.BinomialTail.count E v_Samp… [cb43c7] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1… [9118b2] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | NeZero k [c7ea66] | `risk_upper` | `covered-proved` | 6 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ r <… [d73887] | `risk_upper` | `covered-proved` | 1 / 24 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Mea… [c72fd9] | `risk_upper` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_info_theory` | LipschitzWith c f ∧ ∀ (x : α), \|f x\|… [0f28fc] | `stability_robustness` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | Measurable fun p => edist p.1 p.2 ∧ Me… [0d6709] | `stability_robustness` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | ⊤ (empty assumptions) [f1aff1] | `stability_robustness` | `covered-proved` | 6 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | LipschitzWith c f ∧ OpenTheory.Probabi… [5f089e] | `stability_robustness` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_info_theory` | LipschitzWith c f ∧ MeasureTheory.IsPr… [df7143] | `stability_robustness` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.Probability.IsCoupling μ μ_… [5978de] | `stability_robustness` | `covered-proved` | 2 / 6 | 0 / 0 | 0 |
| `ctx_instance_modularaddition` | ⊤ (empty assumptions) [49df82] | `risk_upper` | `covered-proved` | 4 / 0 | 0 / 0 | 0 |
| `ctx_instance_modularaddition` | NeZero p ∧ OpenTheory.Assumptions.Popu… [a573a2] | `risk_upper` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_instance_modularaddition` | NeZero p [b04865] | `risk_upper` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_instance_parity` | ⊤ (empty assumptions) [e88a07] | `risk_upper` | `covered-proved` | 4 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_MLP.first.bias = 0 ∧ v_MLP.second.bi… [e2a7b1] | `approx_error` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k),… [38a956] | `approx_error` | `covered-proved` | 1 / 16 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Grammar.Properties.IsPiecew… [d78bbf] | `approx_error` | `covered-proved` | 2 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_LinearSpec.bias = 0 [4b9c60] | `approx_error` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_Tensor_1 = 0 ∧ v_Tensor_3 = 0 [be5c85] | `approx_error` | `covered-proved` | 2 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∀ (i : Fin k), (f i).bias = 0 [edef9c] | `approx_error` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ⊤ (empty assumptions) [8a6efd] | `approx_error` | `covered-proved` | 15 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 [fc1ea3] | `approx_error` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Grammar.Properties.IsPositi… [efc118] | `approx_error` | `covered-proved` | 2 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_MLP.first.bias = 0 ∧ v_MLP.second.bi… [07a478] | `approx_error` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ⊤ (empty assumptions) [8a6efd] | `bridge_whitebox` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.OnRegion.certify v_Net v_Ru… [63a507] | `bridge_whitebox` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_l3_contexts` | Nonempty α ∧ Nonempty β ∧ MeasureTheor… [dc4087] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Generative.GuardedContamina… [b2a198] | `identifiable` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Generative.GuardedSelection… [b98d5c] | `identifiable` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | MeasureTheory.IsProbabilityMeasure ctx… [87662a] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Generative.GuardedWithoutRe… [1147a8] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | MeasureTheory.IsProbabilityMeasure ctx… [c0c637] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ⊤ (empty assumptions) [8a6efd] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Ac… [0dc0ca] | `risk_upper` | `covered-proved` | 2 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Gr… [cbc8f0] | `risk_upper` | `covered-proved` | 3 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Ga… [1a164a] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Tr… [abf608] | `risk_upper` | `covered-proved` | 2 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.De… [9d7960] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | k_2 > 0 ∧ k > 0 ∧ OpenTheory.Assumptio… [64b17f] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Si… [b3b5bd] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∃ decode, ∀ (θ : α), f θ = (OpenTheory… [5af2a7] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_List.length = k [f3b694] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.LS… [fdb750] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Ar… [d73839] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_MLP.first.bias = 0 ∧ v_MLP.second.bi… [7248b1] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∃ decode, ∀ (θ : α), f θ = (OpenTheory… [f85a73] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∀ (t : ℕ) (h : Fin t → α × β), ctx.lea… [80a205] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | k_1 > 0 ∧ k_3 > 0 ∧ OpenTheory.Assumpt… [b58b9f] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.He… [caf15d] | `risk_upper` | `covered-proved` | 2 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Re… [460687] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∀ (i : Fin k), (f i).bias = 0 ∧ 0 < r [0a22a5] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ⊤ (empty assumptions) [8a6efd] | `risk_upper` | `covered-proved` | 20 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | k_1 > 0 ∧ OpenTheory.Assumptions.Archi… [bd8cf6] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Ca… [8819ed] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∀ (θ : α), (g θ).second.bias = 0 ∧ ∀ (… [002029] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∃ decode, ∀ (θ : α), f θ = (OpenTheory… [120546] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Ca… [1281ba] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k),… [4b2c4e] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Ac… [c8900e] | `risk_upper` | `covered-proved` | 2 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.RN… [9a58af] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Ar… [962d84] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Exact.InBox v_Box v_Tensor… [298b22] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∀ (θ : α), (g θ).first.bias = 0 ∧ ∀ (θ… [fd658c] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.He… [9fd40c] | `risk_upper` | `covered-proved` | 2 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.GR… [210b0f] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.RN… [c8630d] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∀ (θ : α), (f_2 θ).bias = 0 ∧ ∀ (θ : α… [79d9a3] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Si… [56aee4] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.OnRegion.certify v_Net v_Ru… [a6f8c4] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [64bac7] | `bridge_blackbox` | `covered-proved` | 23 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LocalToGlobal μ μ_1… [1375a2] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∃ y, ∀ (y' : α), f y' ≤ f y [1fd2dc] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (x_2 : α), x_2 + x_2 = 0 [40c74f] | `bridge_blackbox` | `covered-proved` | 2 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p ∧ OpenTheory.Bridge.Linearity… [764b76] | `bridge_blackbox` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | (OpenTheory.Bridge.rej μ f g).toReal ≤… [700517] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej μ f g < e_1 → Op… [5c574b] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (z : α × β), s.pointLoss x z = 0 ∨ s… [d5393d] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (g : β), MeasurableSet (f g) [dd3e76] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.distToSet μ_1 g… [a573b4] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej μ f g = 0 ∧ 0 ≤… [d75397] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LinearityZMod.voteRa… [59cfa4] | `bridge_blackbox` | `covered-proved` | 1 / 24 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (k : Fin k), ENNReal.ofReal (f_2 k +… [3f3f91] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Junta v_Fi… [51af9f] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (q : γ), f g q ∧ 0 ≤ r [614be5] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty α ∧ 0 ≤ r_1 [f9cfc8] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 ≤ r_1 ∧ MeasureTheory.IsProbabilityM… [21bc6e] | `bridge_blackbox` | `covered-proved` | 1 / 27 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_Finsetᶜ.Nonempty ∧ 0 ≤ r_1 [889c6a] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p ∧ 1 / 2 < OpenTheory.Bridge.L… [eb1055] | `bridge_blackbox` | `covered-proved` | 1 / 26 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.model = OpenTheory.Bridge.Demo.pairL… [efabac] | `bridge_blackbox` | `covered-proved` | 1 / 26 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | r + r_1 ≤ (OpenTheory.Bridge.rej μ f g… [298d24] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (f_1 : β → γ), ∃ g ∈ E, ↑{x \| f_1 x… [d01b39] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 [e07f7e] | `bridge_blackbox` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty β ∧ 0 ≤ r_1 [581d6a] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory… [1ce3a7] | `bridge_blackbox` | `covered-proved` | 2 / 27 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LocalToGlobal μ μ_1… [71804a] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.IsAddHom f [6dd026] | `bridge_blackbox` | `covered-proved` | 3 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LocalToGlobal μ_1 μ… [ace6a9] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p [30155e] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.IsAddHom f… [84659b] | `bridge_blackbox` | `covered-proved` | 1 / 27 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 [9ca606] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Measurable f [cde306] | `bridge_blackbox` | `covered-proved` | 4 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v… [dcd08c] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (x_2 : α), x_2 + x_2 = 0 ∧ 0 ≤ r_1 [3336d6] | `bridge_blackbox` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LinearityZMod.rej f… [bdc4f9] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej μ_1 f g < ENNRea… [ba5e40] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.BinomialTail.binomCdf n k r… [46e1b1] | `bridge_blackbox` | `covered-proved` | 1 / 24 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [64bac7] | `bridge_near_transfer` | `covered-proved` | 6 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [6690e7] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.model = OpenTheory.Bridge.Demo.parit… [30a03b] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | μ {ω₁ \| f ω₁ ∧ s ∉ OpenTheory.Assumpt… [9a594c] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.sampling E ≤ e ∧ ENNReal.ofReal \|(s… [aaa52b] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | e ≤ e_1 [d94fc4] | `bridge_near_transfer` | `covered-proved` | 2 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [5564f3] | `bridge_near_transfer` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Instances.P… [91021e] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | E.indicator 1 ∈ v_TestClass.tests ∧ Me… [646aae] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.model = OpenTheory.Bridge.Demo.pairL… [efabac] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 [24c0cc] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | μ E ≤ e ∧ MeasureTheory.IsFiniteMeasur… [f049a2] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | e ≤ e_1 ∧ OpenTheory.Assumptions.Holds… [80626d] | `bridge_near_transfer` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_TestClass.tests ⊆ v_TestClass_1.tests [25bc1a] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LocalToGlobal μ_1 μ… [ace6a9] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | E ⊆ E_1 [7029f6] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v… [dcd08c] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 [fd7056] | `bridge_near_transfer` | `covered-proved` | 2 / 7 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.model = OpenTheory.Bridge.Demo.parit… [fba9a2] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [64bac7] | `bridge_untestable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧… [4cafd0] | `bridge_untestable` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n),… [f61a97] | `bridge_untestable` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g [0b69d6] | `bridge_untestable` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (i : Fin n), (MeasureTheory.Measure.… [2e7f2b] | `bridge_untestable` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Measurable f [cde306] | `bridge_untestable` | `covered-proved` | 4 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈… [b0c98d] | `bridge_untestable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧… [a705b7] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Architecture.Ar… [23d15a] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Architecture.Ar… [b375fb] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | (decide (v_SubadditiveCost.costXY f ≤… [9b141a] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Determinis… [efffe4] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty β ∧ ProbabilityTheory.IsMarko… [532c22] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty α ∧ MeasureTheory.IsProbabili… [aa3ed4] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty α ∧ Nonempty β ∧ MeasureTheor… [b2518f] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty α ∧ MeasureTheory.IsProbabili… [4098ad] | `identifiable` | `covered-proved` | 5 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty γ ∧ Nonempty α ∧ Nonempty β ∧… [d33d78] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty β ∧ MeasureTheory.IsFiniteMea… [e8d7f5] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p [30155e] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Determinis… [987379] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ v_Region ∧ OpenTheory.Assumptions.… [eaaa87] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [64bac7] | `risk_upper` | `covered-proved` | 20 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1… [b8143e] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroO… [c80800] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | g ∈ E [5ac4fe] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Determinis… [43c4c7] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory… [5d558b] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | f ∈ E ∧ Measurable f [f610ae] | `risk_upper` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ [aa4778] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Junta v_Fi… [51af9f] | `risk_upper` | `covered-proved` | 2 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.distToSet μ f E… [6c74fa] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v… [6fffbf] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Invariant… [cad1fe] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | f ∈ v_TestClass.tests ∧ MeasureTheory.… [80d9dd] | `risk_upper` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, ∀ (hg : Measurable g), OpenTh… [d0812d] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ℓ x ∈ v_Finset ∧ ∀ t ∈ v_Finset, Measu… [cb09c7] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.SFinite s.population ∧ O… [7cee9e] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Bridge.RiskRegular r_1… [d7532f] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej (ProbabilityTheo… [7c8412] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ Meas… [3bca6a] | `risk_upper` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory… [481352] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroO… [482fea] | `risk_upper` | `covered-proved` | 1 / 22 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ [9839fb] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s_1.model = s.model ∧ ∀ (o : γ) (y : β… [4bb6cb] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Invariant… [6814db] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [5706b4] | `risk_upper` | `covered-proved` | 1 / 22 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasurableSet E ∧ 0 ≤ r ∧ MeasureTheor… [dd7b58] | `risk_upper` | `covered-proved` | 2 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ Meas… [fdb22b] | `risk_upper` | `covered-proved` | 4 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_TestClass.tests ⊆ v_TestClass_1.test… [c7cd84] | `risk_upper` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.IsAddHom f [6dd026] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ t ∈ v_TestClass.tests, ∀ (x : α), \|… [0db791] | `risk_upper` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [5b0ce1] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | (fun x => 1) ∈ v_TestClass.tests ∧ Mea… [05caf6] | `risk_upper` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (q : γ), f g q [51e12f] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Measurable f [cde306] | `risk_upper` | `covered-proved` | 3 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [6fb592] | `risk_upper` | `covered-proved` | 1 / 22 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Population.StdG… [3a17fd] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧… [9d319a] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej (ProbabilityTheo… [05abad] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧… [890dc0] | `risk_upper` | `covered-proved` | 1 / 21 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Lipschitz… [44adcb] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k)… [a1ff06] | `approx_error` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k)… [771416] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [5a09fc] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (s : StatLean.StatisticalLearning.Sa… [81f661] | `approx_error` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measu… [fcc01f] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [47087e] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [1fc23e] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set… [a254a1] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measu… [d1a027] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assu… [7ba512] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [a1c275] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (x : α), \|f_2 x\| ≤ 1 ∧ OpenTheory.… [0b09c4] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β… [8af05f] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.BinomialTail.binomCdf n k r… [b75afe] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [fd86c8] | `gen_gap` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [0e7dc0] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n [58ed6c] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [5a09fc] | `gen_gap` | `covered-proved` | 9 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β… [b3bca9] | `gen_gap` | `covered-proved` | 2 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [a81926] | `gen_gap` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r [5f5a8a] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Finset.Nonempty ∧ r_1 * r_2 + (↑v_Ar… [335dee] | `gen_gap` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_iid` | \|OpenTheory.rademacherAvg g (fun i =>… [a855b0] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : OpenTheory.QuantizedMLP.Code 11… [11c547] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β… [11ec3e] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : OpenTheory.QuantizedMLP.Code k… [bfeac4] | `gen_gap` | `covered-proved` | 2 / 10 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [d00fea] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : α), \|ℓ x z - ℓ y z\| ≤ r ∧ 1 ≤… [d0e50c] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [2a053c] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [0aabbf] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (θ : α), 0 ≤ f θ ∧ ∑ θ, f θ = 1 [210506] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < k [dc8589] | `identifiable` | `covered-proved` | 2 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [129ad9] | `identifiable` | `covered-mixed` | 0 / 2 | 0 / 1 | 0 |
| `ctx_setting_iid` | Nonempty α ∧ OpenTheory.Assumptions.Ta… [b64eed] | `identifiable` | `covered-mixed` | 0 / 3 | 1 / 0 | 0 |
| `ctx_setting_iid` | v_Chain.IgnoresPast ∧ v_Chain.Identica… [e4d40e] | `identifiable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_iid` | ProbabilityTheory.IsMarkovKernel (ctx.… [156f6c] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID P… [3bc804] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nonempty α ∧ 0 < k [aaf34a] | `identifiable` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [5a09fc] | `identifiable` | `covered-mixed` | 2 / 0 | 0 / 1 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [8a163d] | `identifiable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [9b157f] | `identifiable` | `covered-mixed` | 0 / 2 | 1 / 0 | 0 |
| `ctx_setting_iid` | k ≤ Fintype.card α ∧ ProbabilityTheory… [7a44b7] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [8c07ee] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | s ∈ {s \| OpenTheory.Assumptions.Sampl… [7f1112] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure ctx… [e5af89] | `identifiable` | `covered-proved` | 2 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure S [072b83] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nonempty α [2e4966] | `identifiable` | `covered-mixed` | 1 / 2 | 0 / 1 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [129ad9] | `risk_upper` | `covered-mixed` | 0 / 80 | 1 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Dira… [7816c2] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroO… [eb12b2] | `risk_upper` | `covered-proved` | 3 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Ope… [49d95d] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤… [cdcdf9] | `risk_upper` | `covered-proved` | 3 / 88 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Finset.Nonempty [97cffc] | `risk_upper` | `covered-proved` | 2 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k [f5e817] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | r_1 ∈ Set.Icc 0 1 ∧ 0 < r [e646af] | `risk_upper` | `covered-proved` | 1 / 84 | 0 / 0 | 0 |
| `ctx_setting_iid` | LipschitzWith c f [fc609e] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set… [d58a30] | `risk_upper` | `covered-proved` | 1 / 84 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [b6a464] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_4 * OpenTheory.BinomialTail.tailNume… [5b7e27] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.Fi… [dbce2d] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ ∀ (s : Fin (k_… [13a0d1] | `risk_upper` | `covered-proved` | 1 / 91 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2… [499001] | `risk_upper` | `covered-proved` | 1 / 85 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bound… [b48a43] | `risk_upper` | `covered-proved` | 2 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ h ∈ v_Finset, Measurable (supervised… [fe472c] | `risk_upper` | `covered-proved` | 1 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | r_2 ∈ Set.Icc 0 1 ∧ OpenTheory.PACBaye… [7c584a] | `risk_upper` | `covered-proved` | 1 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bound… [e76167] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ [dc762d] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.AEStronglyMeasurable (Op… [c8d58e] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | k ≤ k_1 ∧ 0 ≤ r ∧ 0 < r_1 [ad36b0] | `risk_upper` | `covered-proved` | 1 / 83 | 0 / 0 | 0 |
| `ctx_setting_iid` | k >>> k_1 = 0 [528a2e] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β… [43eb4d] | `risk_upper` | `covered-proved` | 5 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_1 ≤ k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ k… [0a3eec] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r [bdd93e] | `risk_upper` | `covered-proved` | 1 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | 5 ≤ k [15cf0a] | `risk_upper` | `covered-proved` | 1 / 86 | 0 / 0 | 0 |
| `ctx_setting_iid` | ↑k_1 * r_3 * r_4 ≥ Real.log ((↑k - 1)… [1b17d0] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [c892bf] | `risk_upper` | `covered-proved` | 1 / 83 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID P… [3bc804] | `risk_upper` | `covered-proved` | 3 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.Integrable f μ [bc8f5e] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [5a09fc] | `risk_upper` | `covered-mixed` | 80 / 0 | 2 / 1 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k) (j : Fin k_1), \|v_Matri… [ce5089] | `risk_upper` | `covered-proved` | 2 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Mea… [329980] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_1 ≤ k_2 ∧ k < 2 ^ k_1 [72e7fa] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : α), ∑' (x : f i), ℓ i x ≤ 1 ∧ ∑… [c8e8f2] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 [a346e9] | `risk_upper` | `covered-proved` | 4 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.PACBayes.uniformOn v_Finset… [86a74d] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (a b : ℝ), \|f a - f b\| ≤ r * \|a -… [db8342] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Algorithm.GradientDescent r f [555c0f] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | √(2 * Real.log 2) < r [802bc5] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Checks.poolCheck k k_1 k_2… [1ebfc3] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k), \|f i\| ≤ 1 ∧ 0 < k [63f689] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Nonne… [f6cbea] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [bf61ac] | `risk_upper` | `covered-proved` | 1 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | k ≤ Fintype.card α [d64cc8] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k) (j : Fin k_1), \|v_Matri… [62a12b] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i… [8d8ea1] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | r_1 ∈ Set.Icc 0 1 [9ab390] | `risk_upper` | `covered-proved` | 2 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroO… [658c85] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | 1 ≤ k [816290] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bound… [f46753] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [804eac] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nat.Prime k [8d5ee5] | `risk_upper` | `covered-proved` | 1 / 86 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure P [300bf7] | `risk_upper` | `covered-proved` | 2 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤… [897276] | `risk_upper` | `covered-proved` | 1 / 91 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < k ∧ 0 < k_1 ∧ 0 ≤ r [8d9d07] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.Te… [affa58] | `risk_upper` | `covered-proved` | 3 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k), ∑ v, ℓ i v = 1 [191b56] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ r ≤ r_1 [32ef2d] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r [bda10a] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ᵐ (z : α) ∂v_Population.law, 0 ≤ f z… [09c84a] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.PACBayes.IsDist f ∧ ∀ (h :… [8a5710] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ OpenTheory.Rat… [175adb] | `risk_upper` | `covered-proved` | 1 / 85 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ k_1 ≤ k_2 ∧ 0 ≤ r ∧ 0 ≤ r_2… [0e68e8] | `risk_upper` | `covered-proved` | 1 / 84 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ i v [ef2ac9] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [eaa764] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ \|r_1\| ≤ r ∧ 1 ≤ k [04f5d6] | `risk_upper` | `covered-proved` | 1 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.IsRademacherSignVec f [417163] | `risk_upper` | `covered-proved` | 3 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [b14bf2] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Squar… [23d31a] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : α), \|ℓ x z\| ≤ r ∧ Measurable… [517dfc] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k)… [3603e5] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | ‖v_Prod.1‖ ≤ r_1 ∧ 0 ≤ r ∧ ‖v_Paramete… [551b1d] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧… [08f410] | `risk_upper` | `covered-proved` | 1 / 85 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.IsRademacherVec f [bea34b] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.Fi… [bc825a] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | f ≠ g [5b3c8d] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 [8aac40] | `risk_upper` | `covered-proved` | 1 / 83 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_2 ≤ k_3 [175879] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | Measurable f [c9e255] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_3 * OpenTheory.BinomialTail.tailNume… [1dd947] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Prod ∈ OpenTheory.Specs.Generative.m… [f53679] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β) (z : α), ℓ h z ∈ Set.Icc 0 1 [86a706] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), \|v_Dataset.empiricalRisk (… [eddf55] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k), OpenTheory.PACBayes.IsD… [09c2fa] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 [014c4b] | `risk_upper` | `covered-proved` | 2 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroO… [ef615f] | `risk_upper` | `covered-proved` | 2 / 84 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ OpenTheory.JudgedRate.Claim… [87026c] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < r [26cdcd] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nontrivial α [cb3e24] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_4 * OpenTheory.BinomialTail.tailNume… [0fe06a] | `risk_upper` | `covered-proved` | 1 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [1bcd9c] | `risk_upper` | `covered-proved` | 1 / 84 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : α), \|f z - g z\| ≤ r ∧ Measure… [c5da7b] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | ‖x - y‖ ≤ r ∧ 0 ≤ r [a47738] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ ‖v_Parameters_1‖ ≤ r [f4d064] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ OpenTheory.PoolRate.Claim (… [8fa675] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.PACBayes.prodDist ℓ f ≠ 0 [79ee01] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | 2 ≤ k [c8f567] | `risk_upper` | `covered-proved` | 5 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (v : Fin k), 0 < f v ∧ v_Finset.None… [505403] | `risk_upper` | `covered-proved` | 1 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β), \|ℓ h z -… [f0c45d] | `risk_upper` | `covered-proved` | 1 / 83 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.Gr… [8fe712] | `risk_upper` | `covered-proved` | 1 / 82 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nonempty α [2e4966] | `risk_upper` | `covered-proved` | 2 / 80 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ OpenTheory.PoolRate.Claim (… [e136f7] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [5a09fc] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [58da37] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (a b : ℝ), \|v_ActivationFunction.σ… [30d3e1] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < r [26cdcd] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | s.empRisk f x ≤ s.empRisk f y + r_1 ∧… [89fb22] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) [a69828] | `gen_gap` | `covered-proved` | 4 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ProbabilityTheory.IsMarkovKernel (v_Ad… [7e3ce2] | `identifiable` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | v_Chain.IgnoresPast ∧ Nonempty α [8afad3] | `identifiable` | `covered-proved` | 1 / 11 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure v_A… [54c48f] | `identifiable` | `covered-proved` | 2 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) [a69828] | `identifiable` | `covered-proved` | 10 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | k ≤ Fintype.card Bool [5b3e31] | `identifiable` | `covered-proved` | 6 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | Nonempty α [5447f0] | `identifiable` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Prob… [fb5546] | `identifiable` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [64a66b] | `identifiable` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P [a48bb3] | `identifiable` | `covered-proved` | 2 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | NeZero p [7dc98e] | `identifiable` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [287e66] | `identifiable` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Pillars.Identifiable v_Regi… [fbfcd3] | `identifiable` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting… [b48543] | `identifiable` | `covered-proved` | 6 / 11 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | s ∈ v_Region ∧ ∀ A ∈ E, MeasureTheory.… [e2772e] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 [27d203] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | E ⊆ E_1 [48d3db] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | Nonempty β [b45b04] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Sampling.Bootst… [d345f9] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | f ∈ E [c4634d] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ t ∈ E, Measurable t ∧ ∀ t ∈ E, ∀ (x… [f9aaa7] | `risk_upper` | `covered-proved` | 2 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) [a69828] | `risk_upper` | `covered-proved` | 47 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | k ≤ Fintype.card Bool [5b3e31] | `risk_upper` | `covered-proved` | 4 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Junta v_Fi… [24752f] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Dira… [136e26] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [b3ed8d] | `risk_upper` | `covered-proved` | 1 / 48 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.Gr… [529161] | `risk_upper` | `covered-proved` | 3 / 48 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (u : γ), v_AdaptiveProtocol.initData… [7ff2d4] | `risk_upper` | `covered-proved` | 1 / 49 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Pillars.Universal v_Region_… [fe4618] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Sampling.Import… [153556] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure S [622431] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsFiniteMeasure P ∧ Open… [47fa39] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (s : OpenTheory.Assumptions.Setting… [edcdbe] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (g_1 : α → ↑unitInterval → β), f g_1… [1f3d2e] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | v_Chain.IgnoresPast [370048] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.FactorsThr… [44bfc2] | `risk_upper` | `covered-proved` | 1 / 49 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [64a66b] | `risk_upper` | `covered-proved` | 1 / 48 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Prob… [30209f] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.Re… [3f7d0a] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasurableSet E [cbf701] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Generative.NativeRegionInco… [757577] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.RandomSize.IsSt… [55823b] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region… [91fa2f] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P ∧… [247d36] | `risk_upper` | `covered-proved` | 1 / 49 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.To… [b54c3f] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P [a48bb3] | `risk_upper` | `covered-proved` | 2 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Sampling.Select… [2ca27e] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ M… [9d9430] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [1de7d5] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.GroupLaw f [bac714] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [e47eb8] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Junta v_Fi… [218a9d] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | NeZero p [7dc98e] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [287e66] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | Measurable f ∧ ∀ (x_2 : α), κ x_2 = Me… [6f8236] | `risk_upper` | `covered-proved` | 1 / 48 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsFiniteMeasure μ ∧ f ∈… [bc51a6] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | E ⊆ E_1 [48d3db] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (t : ℕ) (d : α), Measurable (v_Algor… [ccf83c] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.FourierSpa… [4e6b5c] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | Measurable f [7f7c5c] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure s.s… [ab1b9a] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.Mo… [46b65c] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Sampling.Covari… [0fd183] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting… [b48543] | `risk_upper` | `covered-proved` | 4 / 49 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | s.sampling = s_1.sampling [0a5438] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_singular_slt` | ∀ (i : Fin k), 0 < f i → r ≤ (↑(g i) +… [a6a4e4] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_singular_slt` | 1 ≤ k [232a3e] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ 0 < r_1 ∧ OpenTheory.Singular.… [89d54e] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_singular_slt` | tsupport g ⊆ ↑v_Opens ∧ Continuous g ∧… [ec84b7] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ r ^ 2 < r_1 [63983f] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r [9ec026] | `opt_error` | `covered-proved` | 1 / 37 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_1 ^ 2 < r ∧ 0 < r_1 [de9c53] | `opt_error` | `covered-proved` | 3 / 37 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ Finite α ∧ ∀ (i : α), g i →… [d60c77] | `opt_error` | `covered-proved` | 1 / 37 | 0 / 0 | 0 |
| `ctx_singular_slt` | ∀ (t : ℝ), HasDerivAt f (OpenTheory.Pl… [fcabe6] | `opt_error` | `covered-proved` | 2 / 37 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ v_Matrix_2 * v_Matrix_2.transp… [f15706] | `opt_error` | `covered-proved` | 1 / 39 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ v_Matrix_2 * v_Matrix_2.transp… [1db9ac] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ g 0 = Op… [a89653] | `opt_error` | `covered-proved` | 1 / 45 | 0 / 0 | 0 |
| `ctx_singular_slt` | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ ∀ (i : ℕ… [e2f782] | `opt_error` | `covered-proved` | 2 / 43 | 0 / 0 | 0 |
| `ctx_singular_slt` | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_3… [ad66a1] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ 0 < r ∧ 1 < r * r_1 [e6fda8] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_4 ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1… [25c8ee] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_Matrix_1 * v_Matrix_1.transpose = 1… [1513f4] | `opt_error` | `covered-proved` | 1 / 37 | 0 / 0 | 0 |
| `ctx_singular_slt` | ⊤ (empty assumptions) [0b4b63] | `opt_error` | `covered-proved` | 37 / 0 | 0 / 0 | 0 |
| `ctx_singular_slt` | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_1… [3555a2] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ ∀ (k : ℕ), 0 ≤ f k [8d3829] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i [66b544] | `opt_error` | `covered-proved` | 5 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1… [d448c1] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_Matrix_2 * v_Matrix_2.transpose = 1… [604230] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_Matrix_2 * v_Matrix_2.transpose = 1… [59ea9d] | `opt_error` | `covered-proved` | 1 / 39 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 ≤ r ∧ ∀ (i : Fin k_1) (j : Fin k), ↑… [a7879b] | `opt_error` | `covered-proved` | 1 / 37 | 0 / 0 | 0 |
| `ctx_singular_slt` | ∀ (t : ℝ), HasDerivAt f (OpenTheory.Pl… [83977d] | `opt_error` | `covered-proved` | 1 / 39 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_1 ≠ 0 ∧ r ≠ 0 [730d31] | `opt_error` | `covered-proved` | 1 / 37 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_Matrix * v_Matrix.transpose = 1 [462f4c] | `opt_error` | `covered-proved` | 1 / 37 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ 0 < r ∧ r * r_1 < 1 [7c63fe] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory… [796ff5] | `opt_error` | `covered-proved` | 1 / 39 | 0 / 0 | 0 |
| `ctx_singular_slt` | k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ OpenTheo… [3d64d0] | `opt_error` | `covered-proved` | 1 / 38 | 0 / 0 | 0 |
| `ctx_singular_slt` | OpenTheory.HilbertSchmidt.opn (OpenThe… [be147a] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | ∀ (i : Fin k), -1 < ↑(g i) + 2 * ↑(f i… [3ecff0] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ 0 < r_1 [b4facb] | `risk_upper` | `covered-proved` | 2 / 82 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_1 < \|r\| [8414b2] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ -1 < r_1 [5060b2] | `risk_upper` | `covered-proved` | 1 / 79 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ hA.eigenvalu… [2673a0] | `risk_upper` | `covered-proved` | 1 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_1 < r ∧ 0 < r_1 ∧ Module.finrank ℝ α… [5d4a7c] | `risk_upper` | `covered-proved` | 1 / 60 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r [9ec026] | `risk_upper` | `covered-proved` | 27 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ Module.finrank ℝ α = k ∧ Modul… [d14201] | `risk_upper` | `covered-proved` | 2 / 84 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ x ∈ hA.spect… [0dc8a1] | `risk_upper` | `covered-proved` | 1 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_1 ^ 2 < r ∧ 0 < r_1 [de9c53] | `risk_upper` | `covered-proved` | 2 / 55 | 0 / 0 | 0 |
| `ctx_singular_slt` | IsMonomialAt k f x [e81847] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | AnalyticOnNhd ℝ f ↑v_Opens ∧ ∀ x ∈ v_O… [2200c3] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | ∀ (i : Fin k), Measurable (ℓ i) [5cb1ca] | `risk_upper` | `covered-proved` | 2 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | IsProperMap f ∧ Set.BijOn f (f ⁻¹' {x… [935055] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (z : ℝ), \|g z\| ≤… [2e6597] | `risk_upper` | `covered-proved` | 1 / 58 | 0 / 0 | 0 |
| `ctx_singular_slt` | r < 1 ∧ 0 < r [bbd9a5] | `risk_upper` | `covered-proved` | 1 / 79 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 ≤ r_1 ∧ -1 < r [7d9d8c] | `risk_upper` | `covered-proved` | 1 / 54 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧… [db94ef] | `risk_upper` | `covered-proved` | 1 / 59 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ ∀ (y : α), v… [6175d5] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | IsUnit v_ContinuousLinearMap ∧ v_Conti… [9b8003] | `risk_upper` | `covered-proved` | 2 / 55 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ∀ a ∉ v_Fi… [3bb0b9] | `risk_upper` | `covered-proved` | 1 / 80 | 0 / 0 | 0 |
| `ctx_singular_slt` | k_3 < k ∧ 0 < r ∧ v_Matrix_2 * v_Matri… [e1c910] | `risk_upper` | `covered-proved` | 1 / 79 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_1 ∧ r = 0 [dd015c] | `risk_upper` | `covered-proved` | 1 / 55 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_2 < r - r_1 ∧ r_1 < r_2 ∧ OpenTheory… [326b80] | `risk_upper` | `covered-proved` | 1 / 53 | 0 / 0 | 0 |
| `ctx_singular_slt` | r ∉ E ∧ v_LinearMap.IsSymmetric ∧ Modu… [7dfd44] | `risk_upper` | `covered-proved` | 1 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_2 < r - r_1 ∧ r_1 < r_2 ∧ (OpenTheor… [27e162] | `risk_upper` | `covered-proved` | 1 / 54 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ 0 < r ∧ 1 < r * r_1 [e6fda8] | `risk_upper` | `covered-proved` | 1 / 79 | 0 / 0 | 0 |
| `ctx_singular_slt` | -1 < r [11a162] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 1 ≤ r ∧ 0 < r_6 ∧ 0 ≤ r_7 ∧ 0 < r_5 ∧… [41c82e] | `risk_upper` | `covered-proved` | 1 / 53 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ r < r_1 / (↑k + 1) [aff37a] | `risk_upper` | `covered-proved` | 1 / 79 | 0 / 0 | 0 |
| `ctx_singular_slt` | Module.finrank ℝ α = k ∧ x ∈ ⋯.spectra… [3b006d] | `risk_upper` | `covered-proved` | 1 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | IsUnit v_ContinuousLinearMap ∧ v_Conti… [b84e03] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_ContinuousLinearMap = ContinuousLine… [8f94b1] | `risk_upper` | `covered-proved` | 2 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_Matrix_1 * v_Matrix_1.transpose = 1… [c6238f] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | \|r\| ≤ r_2 [9ad012] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_1 [e81b54] | `risk_upper` | `covered-proved` | 3 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 1 ≤ r ∧ 0 < f v_Fin [43d86d] | `risk_upper` | `covered-proved` | 2 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < g x ∧ ∀ (c : β), 0 ≤ g c ∧ IsUnit… [a774e0] | `risk_upper` | `covered-proved` | 1 / 61 | 0 / 0 | 0 |
| `ctx_singular_slt` | g r = f_2 r ∧ ContDiff ℝ 1 f ∧ Continu… [6ef9d6] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | r * \|∏ i, v_EuclideanSpace.ofLp i ^ f… [a0ea03] | `risk_upper` | `covered-proved` | 1 / 79 | 0 / 0 | 0 |
| `ctx_singular_slt` | ∀ (i : Fin k), v_EuclideanSpace.ofLp i… [aafc40] | `risk_upper` | `covered-proved` | 2 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ r_2 ∈ Metric.ball r_1 1 ∧ ∀ (x… [9e100f] | `risk_upper` | `covered-proved` | 1 / 79 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ r * r_1 < 1 ∧ 0 ≤ r_1 [a78fe9] | `risk_upper` | `covered-proved` | 1 / 54 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ Measurable f ∧ ∀ (u : ℝ), \|f… [f8ecc4] | `risk_upper` | `covered-proved` | 1 / 79 | 0 / 0 | 0 |
| `ctx_singular_slt` | ⊤ (empty assumptions) [0b4b63] | `risk_upper` | `covered-proved` | 52 / 0 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 ≤ r_1 [c3a0f4] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | Module.finrank ℝ α = k [5a064e] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧… [6d8711] | `risk_upper` | `covered-proved` | 1 / 58 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finra… [ed5cd3] | `risk_upper` | `covered-proved` | 1 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finra… [725b0c] | `risk_upper` | `covered-proved` | 4 / 53 | 0 / 0 | 0 |
| `ctx_singular_slt` | f_2 ∈ OpenTheory.Singular.cube k [b2bdff] | `risk_upper` | `covered-proved` | 2 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | x ∈ hA.spectralSubspace hn E ∧ v_Linea… [780429] | `risk_upper` | `covered-proved` | 1 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 ≤ r [efd090] | `risk_upper` | `covered-proved` | 5 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ Module.finra… [665012] | `risk_upper` | `covered-proved` | 1 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ \|r_1\| ≤ r_2 [549f2a] | `risk_upper` | `covered-proved` | 1 / 81 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_2 ≠ 0 [138e4f] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_1 ≠ 0 [7bd95a] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | x ∈ hA.spectralSubspace hn E ∧ v_Linea… [a6a8bf] | `risk_upper` | `covered-proved` | 1 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | Module.finrank ℝ α = k ∧ Module.finran… [bfded4] | `risk_upper` | `covered-proved` | 4 / 53 | 0 / 0 | 0 |
| `ctx_singular_slt` | y ∈ (extChartAt (modelWithCornersSelf… [78e215] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r_2 ∧ r * r_1 < 1 [5d047b] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | \|r - r_1\| ≤ r_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 [3d2019] | `risk_upper` | `covered-proved` | 1 / 58 | 0 / 0 | 0 |
| `ctx_singular_slt` | \|r_1\| ≤ r_2 [633b7e] | `risk_upper` | `covered-proved` | 2 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_LinearMap.IsSymmetric ∧ hA.eigenvalu… [18ff04] | `risk_upper` | `covered-proved` | 1 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | IsMonomialAt k (fun q => (fderiv ℝ (Su… [cfff14] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_EuclideanSpace ∈ (extChartAt (modelW… [f729c0] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_1 < r ∧ 0 < r_1 ∧ ∀ (i : Fin k_1), ⋯… [215b61] | `risk_upper` | `covered-proved` | 1 / 60 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_Matrix * v_Matrix.transpose = 1 [462f4c] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | v_Int_3 < v_Int ∧ v_Int_3 < v_Int_1 ∧… [ddfe39] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | ∀ (c : β), 0 ≤ g c ∧ IsUnit v_Continuo… [c4e8e7] | `risk_upper` | `covered-proved` | 4 / 57 | 0 / 0 | 0 |
| `ctx_singular_slt` | 0 < r ∧ ∀ (i : Fin k), v_EuclideanSpac… [9976f3] | `risk_upper` | `covered-proved` | 1 / 79 | 0 / 0 | 0 |
| `ctx_singular_slt` | ∀ (z : ℝ), \|f z\| ≤ r + r_1 * z ^ 2 ∧… [ed731d] | `risk_upper` | `covered-proved` | 1 / 52 | 0 / 0 | 0 |
| `ctx_singular_slt` | r_1 < r ∧ 1 ≤ r_2 ∧ 0 < r_1 ∧ Module.f… [92c96d] | `risk_upper` | `covered-proved` | 1 / 61 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [6afdb7] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_ActivationFunction.σ 0 ≠ 0 ∧ ∀ (i :… [44582d] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ m net_sig, net_sig.act = v_Activatio… [b58f95] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k_1) (y : α), ‖f v_Paramete… [fd870b] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true ∧ ∀… [3b435c] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [ec6998] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∃ i, v_Tensor_1.getScalar i… [c7ee4e] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [537652] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [833746] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k_1), v_Dataset i ∈ OpenThe… [f1bfa0] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧… [10174a] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖Op… [26d8b0] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [501a9a] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖Op… [134591] | `gen_gap` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧… [f780b0] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLaye… [e5c95b] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.IsOrthoPr… [86b387] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_Desce… [52cfb8] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ ∀ (i : Fin k), 0 < f i [393fd6] | `opt_error` | `covered-proved` | 2 / 3 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < f i [1f477e] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory… [cd0d98] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [34a905] | `opt_error` | `covered-proved` | 4 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ⊤ (empty assumptions) [16efc8] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (Open… [f0985d] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | f (OpenTheory.PreconditionedDescent.pr… [b4b87a] | `opt_error` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Parameters.ofLp v_Fin ≠ 0 ∧ f v_Fin… [79d623] | `opt_error` | `covered-proved` | 2 / 3 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g… [7f6125] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧… [f7ada5] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧… [7b2fdf] | `opt_error` | `covered-proved` | 2 / 2 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < g i [cc9922] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv… [611d64] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_… [cd5cb4] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ ∀ (i : Fin k), 0 < f i ∧ ∀ (i… [1920d4] | `opt_error` | `covered-proved` | 2 / 5 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPS… [d8b5d7] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [8d6a99] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r ≠ 0 [f5847d] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory… [2b9499] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Rid… [089aa1] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2… [d7df54] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [09486d] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheor… [2fdd81] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [e1d6f1] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory… [c843c9] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v… [95cbb7] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧… [b94caa] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | f (OpenTheory.PreconditionedDescent.pr… [f09884] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ v_Tensor.getScalar v_Fin = tru… [5161ff] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r_1 ≠ 0 [80d2ce] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (h : Fin k) (i : Fin k_1), ‖f_3 h i… [3bec47] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_Tw… [61dbd7] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_… [249e7d] | `risk_upper` | `covered-proved` | 1 / 119 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ t < k_1, ‖g (t + 1) - f (g t)‖ ≤ r ∧… [8b65fb] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTh… [136dfd] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 =… [9d2a18] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true [9208d0] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 [38c054] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 [c4574a] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheor… [f63ea3] | `risk_upper` | `covered-proved` | 1 / 118 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ v_Tensor_1.getScalar… [8cb224] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (j : Fin k), v_Ten… [ee8ad1] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀… [807ee9] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [5a10dd] | `risk_upper` | `covered-proved` | 1 / 125 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ \|1 - r_1 * (OpenTheory.MLPC… [bfb4bd] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | k_1 ≤ k [b31bc2] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2), \|… [7679d2] | `risk_upper` | `covered-proved` | 1 / 130 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k_1), (g v_Fin).getScalar i… [2924b5] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ‖v_Parameters_1‖ ≤ r [0478ac] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 [d87a42] | `risk_upper` | `covered-proved` | 4 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √… [f070f1] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ OpenTheory.KernelRid… [8c57be] | `risk_upper` | `covered-proved` | 1 / 128 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, (g v_Fin).getScalar i = true ∧ ∀… [9fa50b] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 [a5fa6b] | `risk_upper` | `covered-proved` | 3 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, 0 ≤ g h [6f1151] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i j : Fin k_1), ∑ l, ℓ i l * OpenTh… [a54dba] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 2 * r_1 * (f x - r) ≤ ‖y‖ ^… [054081] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin [fab6e3] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ⊤ (empty assumptions) [16efc8] | `risk_upper` | `covered-proved` | 114 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [c720ae] | `risk_upper` | `covered-proved` | 1 / 120 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r_1 ≠ 0 ∧ r ≠ 0 [50c27c] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 [83fd54] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_4 [cd1630] | `risk_upper` | `covered-proved` | 2 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2… [bf399c] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 +… [59f0f2] | `risk_upper` | `covered-proved` | 2 / 130 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k), ‖f i‖ ≤ r [3a32af] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 [d5ddca] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (a b : ℝ), \|f a - f b\| ≤ \|a - b\|… [1c9f0c] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (z : γ), ∀ h ∈ v_Finset, v_Continuou… [cb02a9] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧… [8fcc10] | `risk_upper` | `covered-proved` | 1 / 119 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finset, v_ContinuousLinearMap… [1db93d] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true ∧ ∀… [e59d86] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [28044c] | `risk_upper` | `covered-proved` | 1 / 125 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 ≤ r [03ee25] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheor… [7d8283] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProb… [9361ab] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r [59d444] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖Op… [20c95a] | `risk_upper` | `covered-proved` | 1 / 133 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLa… [844254] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ MeasureTheory.IsProb… [a088fd] | `risk_upper` | `covered-proved` | 1 / 130 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBra… [a4c8bd] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖Ope… [cc95f3] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [da0fb3] | `risk_upper` | `covered-proved` | 3 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [723bd2] | `risk_upper` | `covered-proved` | 1 / 118 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [510a18] | `risk_upper` | `covered-proved` | 1 / 123 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ f v_Fin_1 =… [e043c5] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧… [3bb250] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [cae64f] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 2 * r_1 * (f v_Parameters - r) ≤ ∑ i,… [14a6dc] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPB… [464cbe] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧… [9e3bbe] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true [6604cf] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (z : β) (t : Fin k), LipschitzWith (… [30c58c] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ r < r_1 [2029ae] | `risk_upper` | `covered-proved` | 1 / 118 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 [4bea11] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_3… [cc8eec] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < r_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0… [b13661] | `risk_upper` | `covered-proved` | 1 / 131 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧… [f7ada5] | `risk_upper` | `covered-proved` | 1 / 134 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 [841464] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_… [cd547d] | `risk_upper` | `covered-proved` | 1 / 122 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_4 ∧ 0 < ↑k - 1 ∧ 0 ≤ r ∧ 0 < r_3… [891724] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r < 1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ t < k_1, ‖… [722fe2] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk… [231b32] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin… [7fff61] | `risk_upper` | `covered-proved` | 1 / 120 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k [e98922] | `risk_upper` | `covered-proved` | 1 / 131 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r… [d937c3] | `risk_upper` | `covered-proved` | 1 / 132 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 ∧ OpenTheory.KernelRid… [7e4518] | `risk_upper` | `covered-proved` | 1 / 126 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3… [0b703b] | `risk_upper` | `covered-proved` | 1 / 119 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k), ‖f i‖ ≤ r ∧ ∃ i, v_Tens… [49c8a8] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.i… [3d7490] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [41e60f] | `risk_upper` | `covered-proved` | 1 / 129 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤… [2105ed] | `risk_upper` | `covered-proved` | 2 / 131 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true ∧ (… [3621e7] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r ≠ 0 ∧ f (x - OpenTheory.LocalSharpne… [839366] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [acc4cc] | `risk_upper` | `covered-proved` | 1 / 138 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [2d2774] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [cb6951] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Popula… [4eac02] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [7d6fdd] | `risk_upper` | `covered-proved` | 3 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ OpenTheory.RidgeRisk… [aa2f0c] | `risk_upper` | `covered-proved` | 2 / 128 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ r_5 ≤ r_6 ∧ 0 ≤ r_4 [ce3227] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r… [e532d2] | `risk_upper` | `covered-proved` | 1 / 134 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r ≠ 0 [f5847d] | `risk_upper` | `covered-proved` | 2 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧… [6cfa4b] | `risk_upper` | `covered-proved` | 2 / 120 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧… [55df90] | `risk_upper` | `covered-proved` | 1 / 122 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 ∧ 0 ≤ r_1 [917c5e] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4… [4a8fd8] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1), \… [bfee1a] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [b508f4] | `risk_upper` | `covered-proved` | 1 / 123 | 0 / 0 | 0 |
| `ctx_training_dynamics` | NeZero k [182927] | `risk_upper` | `covered-proved` | 14 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_… [27c8b0] | `risk_upper` | `covered-proved` | 1 / 119 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matri… [dc459e] | `risk_upper` | `covered-proved` | 1 / 119 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [80053f] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProb… [524623] | `risk_upper` | `covered-proved` | 2 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (ch : Fi… [d00589] | `risk_upper` | `covered-proved` | 1 / 134 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ (1 + r * r… [400b1d] | `risk_upper` | `covered-proved` | 1 / 132 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Rid… [089aa1] | `risk_upper` | `covered-proved` | 1 / 128 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖Op… [994ae5] | `risk_upper` | `covered-proved` | 1 / 132 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0… [4f9245] | `risk_upper` | `covered-proved` | 1 / 132 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ‖v_Parameters‖ ^ 2 / r < OpenTheory.Pr… [83abeb] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2… [d7df54] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | (OpenTheory.Attention.rowWeights v_Ten… [459d0a] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 [db4fe6] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k)… [9ea33f] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | NeZero k ∧ Function.Injective f [24c84f] | `risk_upper` | `covered-proved` | 1 / 128 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv f a - der… [526d63] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [b22909] | `risk_upper` | `covered-proved` | 3 / 120 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ r ≤ r_1 ∧ 0 ≤ r_2 [268a48] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 =… [7cb976] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | Continuous f [6cabc4] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [10914a] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_2 * ↑(Op… [efff06] | `risk_upper` | `covered-proved` | 1 / 131 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < k_1 ∧ 0 < r_4 ∧ 0 < r_5… [68114a] | `risk_upper` | `covered-proved` | 1 / 132 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [bd5b8a] | `risk_upper` | `covered-proved` | 2 / 120 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBra… [fee774] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [09486d] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 [3bc9f7] | `risk_upper` | `covered-proved` | 9 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.… [0431cc] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | LipschitzWith c f ∧ ∀ (i : Fin k_1), ‖… [fac476] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i : F… [822861] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLaye… [294f9c] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, (g v_Fin).getScalar i = true ∧ ∀… [18e887] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_1 [e2fcc7] | `risk_upper` | `covered-proved` | 2 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2 * r ∧ 0 ≤ r… [2f2448] | `risk_upper` | `covered-proved` | 2 / 120 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheor… [1ef3bf] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ g t ∧ 0 < OpenTheor… [965d92] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [7dd854] | `risk_upper` | `covered-proved` | 1 / 124 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2… [ee033c] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [b6d8cb] | `risk_upper` | `covered-proved` | 3 / 120 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < r_2 ∧ 0 < r_3 ∧ (r ^ 2 + r… [86e39b] | `risk_upper` | `covered-proved` | 1 / 119 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProb… [9ef663] | `risk_upper` | `covered-proved` | 2 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayer… [5b242f] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ r_3 ≤ r_4 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [8573f8] | `risk_upper` | `covered-proved` | 1 / 120 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [6ab544] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheor… [2f1787] | `risk_upper` | `covered-proved` | 1 / 118 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), LipschitzWith (f_2 t) (… [fcffcd] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBra… [d18ebb] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀… [e709a3] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (h : Fin k), ∃ i, (g h).getScalar i… [c9761f] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [f3c418] | `risk_upper` | `covered-proved` | 1 / 124 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (t : ℕ) (j : Fin k… [bd12e6] | `risk_upper` | `covered-proved` | 1 / 115 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [4507e6] | `risk_upper` | `covered-proved` | 1 / 126 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (… [da4392] | `risk_upper` | `covered-proved` | 2 / 128 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k_2), \|v_TwoLayerNet.forwa… [440269] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(Open… [4afd2c] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_TwoLayerNet.act = v_ActivationFuncti… [3b7392] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(Op… [d9b46b] | `risk_upper` | `covered-proved` | 1 / 129 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ f t ∧ ∀ (t : Fin k)… [d0836b] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.AEStronglyMeasurable (fu… [4d23e1] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ MeasureTheory.Integrable (fu… [72df5b] | `risk_upper` | `covered-proved` | 1 / 118 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoL… [4b4012] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * ‖OpenT… [20c5e9] | `risk_upper` | `covered-proved` | 1 / 118 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (… [296356] | `risk_upper` | `covered-proved` | 1 / 132 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧… [293630] | `risk_upper` | `covered-proved` | 1 / 119 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true [51f835] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤… [f626dc] | `risk_upper` | `covered-proved` | 2 / 118 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [bb1522] | `risk_upper` | `covered-proved` | 1 / 121 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r [340c2f] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ v_Tensor.get… [5ab37c] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ f_2 v_Fin_1 = true ∧… [c28f01] | `risk_upper` | `covered-proved` | 1 / 116 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 [32ffae] | `risk_upper` | `covered-proved` | 11 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Populati… [6437aa] | `risk_upper` | `covered-proved` | 1 / 114 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤… [d71ebf] | `risk_upper` | `covered-proved` | 1 / 117 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r ≤ 2 / r_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 [9560e7] | `risk_upper` | `covered-proved` | 1 / 128 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r [162e3c] | `sample_complexity` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [4312a9] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b :… [cd1c3f] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin =… [243b7f] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ t < k_1, (OpenTheory.DeepResidualSca… [25b81b] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ⊤ (empty assumptions) [16efc8] | `stability_robustness` | `covered-mixed` | 4 / 0 | 1 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ… [b5e761] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheo… [2efc8f] | `stability_robustness` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_training_dynamics` | LipschitzWith c f [76bd3d] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [1b44a3] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ (OpenTheory.Attention.rowWei… [4ab362] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (a b : ℝ), \|v_TwoLayerNet.act.σ a -… [7cf31e] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (a b : ℝ), \|v_ResidualBranc… [feb796] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [6d483f] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ ‖v_Parameters_1‖ ≤ 2 * r ∧ 0… [9fb973] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(Open… [4afd2c] | `stability_robustness` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [19d002] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
