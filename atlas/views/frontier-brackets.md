# OpenTheory Frontier Compression & `[L_R, U_R]` Sharp-Rate Brackets

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

## Substantive Frontier Summary (Audit Toggle: OFF)

- **Frontiers Source:** `lean-graph` · **Frontier Grid Source:** `lean-graph` · **Brackets Source:** `lean-graph`
- **Top-Down Per-Proposition Frontiers:** 2108 targets (`true_ceiling`=2136, collapsed `inherited_true`=114149, `false_floor`=53, `open_frontier`=6)
- **Multi-Polarity `(Region × Claim Template)` Grid:** 4322 cells (`covered-proved`=1126, `inherited-proved`=3132, `covered-disproved`=11, `inherited-disproved`=4, `covered-mixed`=46, `open-frontier`=3)
- **`[L_R, U_R]` Sharp Brackets:** 1278 cells (`sealed`=10, `open-gap`=23, `upper-only`=1180, `lower-only`=65, `open`=0)
- **Boundary Matrix Rows (Frontier-Compressed):** 1760 boundary/bracket rows (`58960` pure `inherited-ceiling` interior rows losslessly collapsed)
- **Collapsed Audit Items (`tier1-logical` & vacuity checks):** 49 *(see `audit-view.md` for full Audit Toggle view)*

## Nested Region × Mechanical Lean Target Observable Matrix

| Context | Nested Region | Mechanical Observable | Inherited Ceiling | `[L_R, U_R]` Sharp Bracket | Open Frontier | Bridge |
|---|---|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxCELoss` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.MeasureStabilityTransfer.PureDPKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.MeasureStabilityTransfer.swapCoordMeasEquiv` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower` | `open-frontier` | `open` | 1 open (∃ c, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (L_z : …) | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : α_5), Measurable fun p => ctx.setting.p… [0f0046] | `OpenTheory.Assumptions.Setting.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [9fcec8] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [732f74] | `OpenTheory.Generative.CoupledStabilityAndRobustness.datasetHammingCount` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ 0 ≤ r | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ 0 ≤ r | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ ∀ (… [03fda0] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsFiniteMeasure P | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ LipschitzWith 1 f | `LipschitzWith` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ LipschitzWith 1 f ∧ 0 < r ∧ 1 ≤ k | `OpenTheory.Generative.MeasureStabilityTransfer.MetricLipschitzStable` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [86b24a] | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsProbabilityMeasure μ | `MeasureTheory.MeasurePreserving` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [23d5d3] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | `none` | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [23d5d3] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [cc171c] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [f27a67] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [cd61e0] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [21be0f] | `StatLean.StatisticalLearning.risk` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [75d16f] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [5b8cae] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [75f7b8] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [9370a9] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Probability.IsCoupling μ μ_1 P ∧ Me… [4fb433] | `MeasureTheory.MeasurePreserving` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [8b440d] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [df5f88] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [5e0335] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | `none` | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [5e0335] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [bbef68] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [5cb727] | `StatLean.StatisticalLearning.empRisk` | `inherited-ceiling` | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [d450d3] | `OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_wasserstein1_n_independent_transfer` | `none` | `upper-only` (U=4) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [d450d3] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : α_5), OpenTheory.Generative.CoupledStab… [9f517e] | `OpenTheory.Assumptions.Setting.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ 0 < r ∧ 1 ≤ k | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.Integrable (fun xy => OpenTheory… [b8ed2b] | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `Continuous` | direct (6) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `Monotone` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | direct (5) | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.IsSignTree` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.eval` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.paramCount` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.bpBucket` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | direct (2) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.mirror` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.pm1` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.unifHypercube` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.walshChar` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Arch.apply` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Arch.numParams` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `StrictMono` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.IsDegreeLtFullPoly` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | `inherited-ceiling` | **sealed** `Exponential depth separation: O(D) para…` (L=4, U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `OpenTheory.Grammar.Arch.numParams` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `TorchLean.Tensor.getScalar` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (2) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [5e2633] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [d26fb6] | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | direct (1) | `open-gap` (L=1, U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ r_2 ∈ v_Finset ∧ OpenTheory.Generative.DepthSe… [dda5e3] | `OpenTheory.Generative.DepthSeparationAndHierarchy.bpBucket` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ k_1 < k | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ k_1 < k | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ k_1 < k | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ v_Fin_1 ≠ v_Fin_2 ∧ k_1 < k | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ r ∈ Set.Icc 0 1 | `OpenTheory.Generative.DepthSeparationAndHierarchy.mirror` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ r ∈ Set.Icc 0 1 | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ r ∈ Set.Icc 0 1 ∧ k_1 < 2 ^ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ k_1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ k_1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightBlock` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ k_1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [273774] | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [7910ae] | `OpenTheory.l2Norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [71009a] | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ∀ j < k, f_4 j ≤ 1 ∧ ∀ (ℓ : ℕ) (u v w : f ℓ),… [fc86f5] | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ r = 1 ∨ r = -1 ∧ r_1 = 1 ∨ r_1 = -1 | `OpenTheory.Generative.DepthSeparationAndHierarchy.reluXorGate` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassRate` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `OpenTheory.Grammar.Arch.numParams` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `OpenTheory.Generative.CostVector.params` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec` | `none` | **sealed** `Doubly-exponential parameter separation…` (L=3, U=4) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.weightProd` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `OpenTheory.Generative.DepthSeparationAndHierarchy.hierStaircaseTarget` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8b7342] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (i : Fin (2 ^ k)… [914d62] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.evalReLU` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [95def2] | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ v_Fin_1 ≠ v_Fin_2 | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f160af] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [96c5b2] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | direct (2) | `upper-only` (U=7) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [96c5b2] | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [816bde] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [6ebe87] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [11b0fc] | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ k_2 ≤ k | `Continuous` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ k_2 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ v_Finset ≠ v_Finset_1 | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (x : Fin k → Bool), 0 ≤ f x | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [3a6d32] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ r_1 ∈ E ∧ r_3 ∈ E ∧ r_2 ∈ E ∧ OpenTheory.Gener… [f7191f] | `OpenTheory.Generative.DepthSeparationAndHierarchy.IsAffineOn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_depth_hierarchy` | ↳ v_Finset.Nonempty | `OpenTheory.Generative.DepthSeparationAndHierarchy.walshChar` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.AdaptContext.adaptedModel` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.AdvOnlineContext.seqRegret` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.ennClassRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ E ⊆ E_1 | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [661ea7] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [661ea7] | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ∀ (b : Fin k → Bool), ∃ h ∈ v_Finset, ∀ (i : F… [591e95] | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [03724b] | `OpenTheory.Assumptions.Task.Deterministic` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [23bfaf] | `Measurable` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ctx.adaptLaw = ctx.pretrainSetting.law | `OpenTheory.Generative.AdaptContext.adaptEnnRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ v_Finset.Nonempty | `OpenTheory.Generative.AdvOnlineContext.worstCaseRegret` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ NeZero k | `OpenTheory.Generative.ScaleContext.limitFilter` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ MeasureTheory.IsProbabilityMeasure P ∧ 1 ≤ k_1 | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (j : Fin (n / k)), MeasureTheory.Measure.map… [686132] | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [0d623f] | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Finsupp.prod` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Function.Injective` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `HasDerivAt` | direct (5) | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Inner.inner` | direct (2) | `open-gap` (L=1, U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Measurable` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Nat.decLe` | direct (1) | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Nat.fact_prime_two` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Norm.norm` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.ActivationFunction.σ` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Population.Uniform` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Junta` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.FeatureStep.inputEnergy` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.FeatureStep.preactivation` | direct (2) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.IsIsotropicPop` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.symmIsotropicCube` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.symmUnitInterval` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (5) | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.vecNorm` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (4) | `open-gap` (L=1, U=4) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity` | `open-frontier` | `open` | 1 open (∃ C_w C_T C_n p_w, 0 < C_w ∧ 0 < C_T ∧ 0 …) | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.bitToSign` | direct (8) | `upper-only` (U=8) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.card_boolCube` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (8) | `open-gap` (L=1, U=8) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.embedBool` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.empGradStepCoord` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.learnedW2` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.learnedWeightsAfter` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.oddSupport` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | direct (1) | `open-gap` (L=6, U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.prefixFinset` | direct (5) | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.rawOneStepW1` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.replaceW2` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.toL2` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.unifCube` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | direct (8) | `upper-only` (U=8) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD` | `open-frontier` | `open` | 1 open (∃ C α_exp, 0 < C ∧ ∀ (P_X : MeasureTheory…) | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.TwoLayerNet.forward` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Real.cos` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Real.sin` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Singleton.singleton` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `deriv` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∫ (z : α), f z ∂μ = 0 ∧ v_Fin ≠ v_Fin_1 ∧ Meas… [60e26a] | `OpenTheory.Generative.ContinuousFeatureLearning.iid_cross_term_integral_zero` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ 0 ≤ r | `OpenTheory.Generative.SparseParityFeatureLearning.exp_neg_mul_le_inv_pow` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [d05380] | `Norm.norm` | direct (1) | `upper-only` (U=3) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a7bff4] | `OpenTheory.FeatureStep.preactivation` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ 0 < r_2 ∧ r + r_2 ≤ r_1 ∧ 0 ≤ r ∧ 0 < r_3 | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | `lower-only` (L=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ 0 < r_2 ∧ r * r_4 ^ 2 < r_2 * r_3 ^ 2 ∧ 0 ≤ r… [0b503b] | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [04430a] | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ r < r_1 ∧ r_3 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ r < r_1 ∧ r_3 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.minRidgeObj` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [f12644] | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [26bdff] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ (StatLean.StatisticalLearning.sampleLaw (OpenT… [2bcb31] | `OpenTheory.Generative.SparseParityFeatureLearning.unifCube` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ 0 < r | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ 0 < r | `OpenTheory.Generative.ContinuousFeatureLearning.vecNorm` | direct (1) | `upper-only` (U=3) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [dc419a] | `OpenTheory.HilbertSchmidt.hs` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [0e1945] | `OpenTheory.Generative.SparseParityFeatureLearning.rawOneStepW1` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ (1 + r * v_SpectralGap.leading) ^ (2 * k) * r_… [0d2cdc] | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [ca6878] | `OpenTheory.Generative.SparseParityFeatureLearning.learnedW1` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ↳ ∀ (x : Fin k → ZMod 2), r_4 ≤ \|OpenTheory.Gen… [2d43c8] | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ h ∈ v_Finset, Measurable (ℓ h) ∧ ∀ h ∈ v_Fin… [00e7ad] | `Measurable` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [7284d8] | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | `inherited-ceiling` | **sealed** `Exponential separation: poly(k, log d) …` (L=3, U=3) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [7284d8] | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [483494] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | direct (1) | `upper-only` (U=3) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [483494] | `OpenTheory.Generative.ContinuousFeatureLearning.mup_one_step_continuous_alignment_prob` | `none` | **sealed** `O(d / (n * eps)) continuous w*-blind mu…` (L=3, U=3) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [ccc4fd] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [6ce646] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1) | `open-gap` (L=1, U=8) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ k_2 ≤ k_1 | `OpenTheory.Generative.SparseParityFeatureLearning.prefixFinset` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | direct (1) | `open-gap` (L=1, U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [73c516] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1) | `upper-only` (U=5) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun z… [b8a638] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (r_1 : Fin k_1), OpenTheory.Generative.Spars… [8512f0] | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (r_1 : Fin k_1), OpenTheory.Generative.Spars… [8512f0] | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ v_EuclideanSpace ∈ v_Submodule | `Inner.inner` | direct (1) | `open-gap` (L=1, U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [48401e] | `OpenTheory.TwoLayerNet.W₁` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [9b2f0f] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ Odd k_1 | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (r : Fin k_1) (j : Fin k), \|(↑k_2)⁻¹ * ∑ i,… [5dc473] | `OpenTheory.Generative.SparseParityFeatureLearning.learnedWeightsAfter` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ v_Finset.card < k_1 | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1) | `upper-only` (U=9) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), 0 ≤ f x | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1) | `upper-only` (U=9) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [97c182] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|f x - g x\| < r ∧ ∀… [0b378c] | `OpenTheory.Generative.SparseParityFeatureLearning.popZeroOneRisk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ r + r_2 ≠ 0 ∧ r_1 + r_2 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ r + r_2 ≠ 0 ∧ r_1 + r_2 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.minRidgeObj` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ r + r_2 ≠ 0 ∧ r_1 + r_2 ≠ 0 | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ v_Fin ∈ v_Finset | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | direct (1) | `upper-only` (U=9) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ v_Fin_1 ∉ OpenTheory.Generative.SparseParityFe… [636c01] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1) | `upper-only` (U=9) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [740ebb] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ 0 < OpenTheory.Generative.ContinuousFeatureLea… [510e4c] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1) | `upper-only` (U=5) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), f x ≤ g x | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1) | `upper-only` (U=9) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∃ i₀, v_TwoLayerNet.W₂ 0 i₀ ≠ 0 ∧ deriv v_TwoL… [c3ac9c] | `OpenTheory.MLPComparison.kernel` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [bf729f] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [375557] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ↳ deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [2709fc] | `OpenTheory.FeatureStep.inputEnergy` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_TwoLayerNet.act.σ (OpenTheory.FeatureS… [eec51b] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ 0 < r_1 | `OpenTheory.Ridge.objective` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∑ w, g w = 1 ∧ ∑ w, g w * f_2 w ^ 2 = r_2 ^ 2… [fa8605] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `Nat.choose` | direct (2) | `lower-only` (L=3) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `Nat.choose` | direct (1) | `lower-only` (L=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1) | `upper-only` (U=9) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | direct (1) | `open-gap` (L=1, U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∫ (z : α), f z ∂μ = 0 ∧ MeasureTheory.Integrab… [09b047] | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ 2 ≤ v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (2) | `upper-only` (U=10) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ 2 ≤ v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | direct (1) | `open-gap` (L=1, U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [395fd5] | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [cd5fc0] | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [b5234d] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1) | `open-gap` (L=1, U=4) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [34cdac] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_1 | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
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
| `ctx_generative_dro` | ⊤ (empty assumptions) | `MeasureTheory.IsProbabilityMeasure` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `MeasureTheory.Measure.map` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Generative.MultiDistContext.groupEnnRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Generative.MultiDistContext.worstGroupEnnRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [52a53e] | `OpenTheory.Generative.GenerativeModelingTheory.discreteELBO` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [042c7f] | `OpenTheory.Generative.GenerativeModelingTheory.discreteExpectedLogLik` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [40914d] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [40914d] | `OpenTheory.Generative.GenerativeModelingTheory.marginalGenProb` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ InformationTheory.klDiv (OpenTheory.Generative… [d3d26f] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [d82318] | `Singleton.singleton` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [a3cbf5] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=3) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [8de569] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ Nonempty β ∧ ProbabilityTheory.IsMarkovKernel… [d781da] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure (ctx.toMeas… [925b45] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ Nonempty β | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ Nonempty γ ∧ Nonempty β | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [3a62e9] | `Measurable` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx.toMeas.… [19c830] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.encoder x) | `MeasureTheory.Measure.map` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.encoder x) | `OpenTheory.Generative.GenerativeModelingTheory.encoderProb` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ MeasureTheory.IsFiniteMeasure ctx.dataLaw ∧ Pr… [51f089] | `Singleton.singleton` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nonempty α | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nonempty α | `OpenTheory.Generative.GenerativeModelingTheory.mixtureEnnRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nonempty α | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [1a8515] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [1a8515] | `OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk` | `none` | **sealed** `Exact factor-K worst-vs-average ratio (…` (L=1, U=2) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [b1ae84] | `OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasur… [d426da] | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ NeZero k | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ NeZero k ∧ 2 ≤ k | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [b5c131] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [f36c7a] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [bb1ce9] | `OpenTheory.Generative.GenerativeModelingTheory.reverseChain_tvDist_le_sqrt_sum` | `none` | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [bb1ce9] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `AntitoneOn` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `Finset.filter` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=12) | — | `bridge-open` (samples) |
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
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.IsCoupling` | direct (1) | `open-gap` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.tvDist` | direct (3) | `lower-only` (L=28) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.wasserstein1` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.wasserstein2` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `OpenTheory.Probability.wasserstein2Sq` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ⊤ (empty assumptions) | `bernsteinPolynomial` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsProbabilityMeasure μ_1 | `OpenTheory.Probability.tvDist` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=6) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | `OpenTheory.Probability.IsCoupling` | direct (2) | `open-gap` (L=1, U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | `OpenTheory.Probability.tvDist` | direct (6) | `lower-only` (L=18) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [2f83b8] | `Singleton.singleton` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [3674d9] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (x_2 y : α), edist x_2 y ≤ e ∧ MeasureTheory… [b5d5e2] | `OpenTheory.Probability.wasserstein1` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (x_2 y : α), edist x_2 y ≤ e ∧ MeasureTheory… [b5d5e2] | `OpenTheory.Probability.wasserstein2Sq` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ t < k, InformationTheory.klDiv ((OpenTheory.… [793ebc] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [5ca786] | `OpenTheory.Probability.tvDist` | direct (3) | `lower-only` (L=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [462377] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ MeasureThe… [9fd876] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [07c32f] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (x : α), μ {x} ≠ 0 → μ_1 {x} ≠ 0 ∧ MeasureTh… [87301c] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ Measurable fun p => edist p.1 p.2 ∧ MeasureThe… [2975f1] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun ω =>… [e9ff43] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (x : α), f x ≤ 1 ∧ ∀ (x : α), 0 ≤ f x ∧ Meas… [2a9787] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (ω : α), e ≤ f ω + g ω ∧ MeasureTheory.IsPro… [f2514e] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ LipschitzWith c f ∧ ∀ (x : α), \|f x\| ≤ r ∧ M… [5f49b8] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [c1a14b] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [fd00f9] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ LipschitzWith c f ∧ OpenTheory.Probability.was… [5b7388] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Proba… [55b6cc] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (x : α), 0 ≤ f x ∧ f x ≤ r ∧ MeasureTheory.I… [15db36] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (x : α), f x ≤ r ∧ ∀ (x : α), 0 ≤ f x ∧ Meas… [4f4d5e] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ Function.Injective f | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [88211a] | `MeasureTheory.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [99d87b] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [c28bf0] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ k ≤ k_1 | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 | `OpenTheory.BinomialTail.numErrors` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 | `Set.indicator` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Measurable (ℓ x) | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [c72fd9] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ OpenTheory.… [c53ef2] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ r < StatLea… [d73887] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ 0 < k_3 ∧ k_2 ≤ k_3 | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ Measurable (ℓ x) | `Measurable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ r ∈ Set.Icc 0 1 | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ r ∈ Set.Icc 0 1 ∧ k_1 ≤ k_2 | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ MeasurableSet E | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.BinomialTail.count` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasurableSet E ∧ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.BinomialTail.cylinder` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [e1ba94] | `OpenTheory.Probability.tvDist` | direct (2) | `lower-only` (L=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 ∧… [ed0982] | `OpenTheory.BinomialTail.count` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure μ_1 | `MeasureTheory.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | `MeasureTheory.etvDist` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ ∧ Measure… [4b8c6e] | `OpenTheory.Probability.tvDist` | direct (3) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ μ Set.univ = μ_1 Set.univ ∧ MeasureTheory.IsPr… [6c3c00] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | `MeasureTheory.etvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [b4c81b] | `OpenTheory.Probability.tvDist` | direct (3) | `lower-only` (L=5) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ ProbabilityT… [89253e] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ Measure… [ffbbb0] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ Measurable f… [4919b7] | `InformationTheory.klDiv` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ μ Set.univ = μ_1 Set.univ ∧ MeasureTheory.IsFi… [38d6cf] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ MeasurableSet E ∧ MeasureTheory.IsFiniteMeasur… [663d56] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.BinomialTail.measureReal_mem_Icc` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Probability.tvDist` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ OpenTheory.Probability.IsCoupling μ μ_1 P ∧ Me… [67492f] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ OpenTheory.Probability.tvDist (MeasureTheory.M… [d85e0e] | `OpenTheory.Assumptions.Task.Deterministic` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ OpenTheory.BinomialTail.count E v_Sample ≤ k ∧… [cb43c7] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ OpenTheory.Probability.IsCoupling μ μ_1 P | `OpenTheory.Probability.IsCoupling` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ OpenTheory.Probability.IsCoupling μ μ_1 P | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ OpenTheory.Probability.IsCoupling μ μ_1 P | `OpenTheory.Probability.wasserstein2Sq` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ NeZero k | `Finset.filter` | direct (2) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ NeZero k | `OpenTheory.DesignSampling.bad` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ NeZero k | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ NeZero k | `OpenTheory.DesignSampling.uniformPool` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ NeZero k ∧ ∀ (j : Fin k_3), 0 ≤ g j | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ NeZero k ∧ 0 ≤ r | `Finset.filter` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ NeZero k ∧ 0 ≤ r | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ Measurable f | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=5) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ Measurable f ∧ Measurable g | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ Measurable… [5a148a] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [2d1527] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheory.IsPro… [624bb4] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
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
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `bridge-open` (samples) |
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
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.HeadsEq k v_Arch f | `OpenTheory.Assumptions.Architecture.HeadsLE` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.HeadsEq k v_Arch f | `OpenTheory.Assumptions.Architecture.UsesAttention` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k), (f i).bias = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k), (f i).bias = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ ↳ v_LinearSpec.bias = 0 ∧ ∀ (i : Fin k), (f i).b… [4b2c4e] | `OpenTheory.Grammar.Arch.apply` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ ∀ (i : Fin k), (f i).bias = 0 ∧ 0 < r | `OpenTheory.Grammar.Arch.apply` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.ResidualMLP k k_1 f | `OpenTheory.Assumptions.Architecture.HasResidual` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ k_1 > 0 ∧ OpenTheory.Assumptions.Architecture.… [bd8cf6] | `OpenTheory.Assumptions.Architecture.HeadsEqPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.CausalAtte… [8819ed] | `OpenTheory.Assumptions.Architecture.UsesAttentionPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∀ (θ : α), (g θ).second.bias = 0 ∧ ∀ (θ : α),… [002029] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Generative.GuardedSelectionBiased P f S | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∃ decode, ∀ (θ : α), f θ = (OpenTheory.Grammar… [120546] | `Continuous` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.CausalAtte… [1281ba] | `OpenTheory.Assumptions.Architecture.UsesAttention` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | `false-floor` | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.coupledDatasets | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [efc118] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (2) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Activation… [c8900e] | `OpenTheory.Assumptions.Architecture.ActivationsInPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Activation… [c8900e] | `OpenTheory.Assumptions.Architecture.UsesActivationPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [962d84] | `OpenTheory.Assumptions.Architecture.ArchitectureIsPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Exact.InBox v_Box v_Tensor ∧ OpenTh… [298b22] | `OpenTheory.Predicts` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [1147a8] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_l3_contexts` | ↳ ∃ hstar ∈ v_Finset, ∀ (t : Fin k), hstar (f ↑t… [48aae3] | `OpenTheory.Generative.StreamContext.cumLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∀ (θ : α), (g θ).first.bias = 0 ∧ ∀ (θ : α), f… [fd658c] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [63a507] | `OpenTheory.Exact.InBox` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.HeadsEqPac… [9fd40c] | `OpenTheory.Assumptions.Architecture.HeadsLEPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.HeadsEqPac… [9fd40c] | `OpenTheory.Assumptions.Architecture.UsesAttentionPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.GRU k k_1 k_2 f | `OpenTheory.Assumptions.Architecture.ActivationsInPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_MLP.first.bias = 0 ∧ v_MLP.second.bias = 0 [07a478] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | `false-floor` | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_1 = 0 ∧ v_Tensor_3 = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (2) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.stream | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.RNN k k_1… [c8630d] | `OpenTheory.Assumptions.Architecture.ActivationsArePack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Assumptions.Architecture.RNN k k_1… [9a58af] | `OpenTheory.Assumptions.Architecture.Recurrent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ ∀ (θ : α), (f_2 θ).bias = 0 ∧ ∀ (θ : α), f θ =… [79d9a3] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.Assumptions.Architecture.SingleHead… [56aee4] | `OpenTheory.Assumptions.Architecture.HeadsEqPack` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `AnalyticOnNhd` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `Continuous` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `Finite` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `List.map` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `Measurable` | direct (2) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `MeasureTheory.SMulInvariantMeasure` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Near` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.Bounded01` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.population` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Junta` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.TaskIn` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.taskDist` | direct (6) | `open-gap` (L=1, U=6) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.count` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.tailNumerator` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Demo.card_params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Demo.pairLinear` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Demo.parity` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Generative.BridgePropagation.NatCostBudget.toCostVector` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Generative.BridgePropagation.heavyTailReal` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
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
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `Rat.cast` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `Singleton.singleton` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `ZMod.commRing` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero p | `OpenTheory.Bridge.LinearityZMod.rej` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ NeZero p | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LinearityZMod.voteRate f v_P… [936670] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [e1eb08] | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ NeZero p ∧ OpenTheory.Bridge.LinearityZMod.rej… [b9c7d0] | `OpenTheory.Assumptions.Task.GroupLaw` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Assumptions.Task.IsAddHom f ∧ NeZero p | `OpenTheory.Assumptions.Architecture.Realizes` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ NeZero p ∧ 1 / 2 < OpenTheory.Bridge.Linearity… [90351b] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [10eacc] | `OpenTheory.Generative.SequenceArchSeparation.causalRecurrentPred` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (2) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∃ y, ∀ (y' : α), f y' ≤ f y | `OpenTheory.Bridge.Invariance.pick` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 0 < r_2 ∧ (r_3 - r) / (r_1 * r_2) - 1 ≤ ↑k ∧ 0 < r_1 | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.naive_tv_vacuous_of_sample_size` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ v_CostVector_1 ≤ v_CostVector_3 ∧ v_CostVector… [03dc7e] | `OpenTheory.Generative.CostVector` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∃ f_1 g_1, Measurable f_1 ∧ Measurable g_1 ∧ (… [162693] | `OpenTheory.Assumptions.Sampling.labelled` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ g ∈ E | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `Continuous` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `HSMul.hSMul` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `LipschitzWith` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `Measurable` | direct (3) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `OpenTheory.Assumptions.Setting.pointLoss` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `OpenTheory.Assumptions.Setting.population` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `OpenTheory.Assumptions.distToSet` | direct (2) | `upper-only` (U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `OpenTheory.Bridge.rej` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Measurable f | `Singleton.singleton` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ Measura… [b95ab3] | `OpenTheory.Assumptions.Sampling.labelled` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [568544] | `OpenTheory.Bridge.Accepts` | direct (3) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Assumptions.taskDist μ f g ≤ ENNRea… [83727e] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ r_1 ∧ MeasureTheory.IsProbabilityMeasure S… [c3c122] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ Measurable f ∧ MeasureTheory.IsProbabilityMeas… [032042] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [b80020] | `MeasureTheory.Measure.bind` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ f ∈ E ∧ Measurable f | `OpenTheory.Bridge.retask` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∫⁻ (p : StatLean.StatisticalLearning.Sample α… [d80f8f] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (d : (Fin n → Bool) × (Fin n → Bool)), f d ≤… [f8bb06] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (d : (Fin n → ℝ) × (Fin n → ℝ)), f d ≤ 1 ∧ ∀… [0e2b26] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | `OpenTheory.Assumptions.dataLaw` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (i : Fin n), (MeasureTheory.Measure.map (fun… [dce883] | `MeasureTheory.Measure.bind` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ u = true → v_Prop ∧ u_1 = true → v_Prop_1 ∧ (u… [38c5ef] | `Bool.and` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (f_1 : β → γ), ∃ g ∈ E, ↑{x \| f_1 x ≠ g x}.… [715dde] | `OpenTheory.Bridge.LocalToGlobal` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [690447] | `OpenTheory.Assumptions.TaskIn` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (d : Fin n → ℝ), A d ≤ 1 ∧ ∀ (μ : MeasureThe… [765e26] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Setting.pointLoss` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [9a7bcf] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [7890fb] | `OpenTheory.Assumptions.taskDist` | direct (1) | `open-gap` (L=1, U=7) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [edcc9d] | `OpenTheory.Bridge.Demo.FirstAccepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [6cec38] | `OpenTheory.Assumptions.Setting.risk` | direct (2) | `upper-only` (U=3) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [f43619] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [20ae7a] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [6e4bdd] | `OpenTheory.Bridge.Accepts` | direct (2) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [efc7ab] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [af87db] | `OpenTheory.Bridge.Demo.FirstAccepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsFiniteMeasure μ | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [45554e] | `OpenTheory.Assumptions.ipmDist` | direct (4) | `upper-only` (U=5) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ v_TestClass.tests ⊆ v_TestClass_1.tests ∧ Meas… [0c462b] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ (fun x => 1) ∈ v_TestClass.tests ∧ MeasureTheo… [a7fd0a] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ t ∈ v_TestClass.tests, ∀ (x : α), \|t x\| ≤… [77b091] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ E.indicator 1 ∈ v_TestClass.tests ∧ Measurable… [0b7367] | `OpenTheory.Assumptions.ipmDist` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheor… [60c86c] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ f ∈ v_TestClass.tests ∧ MeasureTheory.IsFinite… [7fbe63] | `OpenTheory.Assumptions.ipmDist` | direct (1) | `upper-only` (U=6) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ μ E ≤ e ∧ MeasureTheory.IsFiniteMeasure μ ∧ EN… [104598] | `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ s ∈ OpenTheory.Assumptions.Near e E ∧ e ≠ ⊤ | `Set.Nonempty` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory.Assumpt… [892d3c] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, ∫ (S : StatLean.StatisticalLearning.S… [d71eba] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s ∈ OpenTheory.Assumptions.Near e E ∧ E.Finite ∧ e ≠ ⊤ | `OpenTheory.Assumptions.Task.Deterministic` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [46737c] | `Nonempty` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s ∈ OpenTheory.Bridge.RiskRegular r_1 y ∧ ∀ g… [36a889] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ℓ x ∈ v_Finset ∧ ∀ (z : α × β), ℓ x z = 0 ∨ ℓ… [0fa493] | `StatLean.StatisticalLearning.empRisk` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsFiniteMeasure P | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ Nonempty β ∧ MeasureTheory.IsFiniteMeasure P | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.distToSet μ f E < e | `OpenTheory.Assumptions.taskDist` | direct (1) | `upper-only` (U=7) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [b1bb68] | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (s : Fin n → OpenTheory.Parameters k × ℝ), A… [ce80dc] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasure S | `Measurable` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasure S | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasure S | `ProbabilityTheory.IsMarkovKernel` | direct (2) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Deterministic s.ta… [70224c] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LinearityZMod.rej f < 1 / 6 | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Population.StdGaussian μ | `OpenTheory.Assumptions.Population.Gaussian` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [b13070] | `Rat.cast` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ e ≤ e_1 | `OpenTheory.Assumptions.Near` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ e ≤ e_1 | `OpenTheory.Assumptions.NearPopulation` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [16371e] | `OpenTheory.Assumptions.Holds` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ e ≤ e_1 | `OpenTheory.Bridge.LocalToGlobal` | direct (2) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ v_Finsetᶜ.Nonempty ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (q : γ), f g q | `OpenTheory.Bridge.rej` | direct (1) | `upper-only` (U=4) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (q : γ), f g q ∧ 0 ≤ r | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [7bae0a] | `OpenTheory.Assumptions.Architecture.DepthLE` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Lipschitz c f | `OpenTheory.Bridge.lipschitzCheck` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty γ ∧ Nonempty α ∧ Nonempty β ∧ Measure… [b32593] | `Measurable` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ r_4 < (r_5 - r) / (r_1 + r_2 / r_3) ∧ 0 < r_4… [66e69c] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (x_2 : α), x_2 + x_2 = 0 | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (x_2 : α), x_2 + x_2 = 0 | `OpenTheory.Bridge.LocalToGlobal` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (x_2 : α), x_2 + x_2 = 0 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (f : ℝ → ℝ) (hf : Measurable f), LipschitzWi… [72ae0d] | `LipschitzWith` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [470649] | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (f_1 : α → β) (hf : Measurable f_1), f f_1 →… [4f8c53] | `OpenTheory.Assumptions.dataLaw` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.IsAddHom f | `OpenTheory.Assumptions.Architecture.Realizes` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.IsAddHom f | `OpenTheory.Bridge.Linearity.rej` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.IsAddHom f | `OpenTheory.Bridge.LinearityZMod.rej` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.IsAddHom f | `OpenTheory.Bridge.linearityCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 0 < k | `OpenTheory.Bridge.Sampling.Accepts` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ v_EmpiricalDatasetLocalizationCert.loss x ∈ v_… [d51a77] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (s : Fin n → OpenTheory.Parameters k), A s ≤… [cfd586] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [78c934] | `OpenTheory.Bridge.Sampling.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [78c934] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [3a59d3] | `OpenTheory.Bridge.Sampling.Accepts` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 1 ≤ n | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLoss θ z ∧… [9fdcc5] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLoss θ z ∧… [5591af] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (S : Fin n → α) (i : Fin n) (z' : α), \|A S… [495dea] | `Function.update` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [75651d] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLoss θ z ∧… [3ce0ad] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLoss θ z ∧… [3ce0ad] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee` | `none` | **sealed** `O(1) n-independent stability ceiling b …` (L=2, U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [7efff8] | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ r ∧ 1 ≤ n | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ MeasureTheor… [39a4c5] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [eb6cc7] | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (W W' : β → γ → ℝ) (z : α × β), \|ℓ_2 W z -… [6a75b7] | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ s ∈ OpenTheory.Assumptions.Instances.Parity.re… [8fa2be] | `OpenTheory.Assumptions.Near` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Assumptions.taskDist` | direct (1) | `open-gap` (L=1, U=7) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=4) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.rej μ f g < e_1 → OpenTheory… [378157] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal μ_1 μ f E e ∧… [d10571] | `OpenTheory.Bridge.Accepts` | direct (2) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ MeasurableSet E ∧ 0 ≤ r ∧ MeasureTheory.IsProb… [439b41] | `OpenTheory.BinomialTail.count` | direct (2) | `upper-only` (U=4) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ℓ x ∈ v_Finset ∧ ∀ t ∈ v_Finset, Measurable t… [d8c9be] | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (S : Fin n → α) (i : Fin n) (z' : α), \|A S… [0f135b] | `ProbabilityTheory.HasSubgaussianMGF` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ v_Prop → E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1… [cf5c13] | `MeasureTheory.Measure.prod` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ r + r_1 ≤ (OpenTheory.Bridge.rej μ f g).toReal… [b19906] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1 ∧ Measur… [ee3673] | `MeasureTheory.Measure.prod` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ μ {ω₁ \| f ω₁ ∧ s ∉ OpenTheory.Assumptions.Nea… [8e902f] | `Inter.inter` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ Nonempty α ∧ MeasureTheory.IsProbabilityMeasure μ | `Measurable` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Assumptions.distToSet μ_1 g E ≤ e *… [90a928] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [cdd5da] | `StatLean.StatisticalLearning.risk` | direct (1) | `lower-only` (L=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [19287e] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Assumptions.taskDist μ f g ≤ ENNRea… [814f5a] | `StatLean.StatisticalLearning.risk` | direct (2) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ (OpenTheory.Bridge.rej μ f g).toReal ≤ r - r_1… [741371] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.rej μ f g = 0 ∧ 0 ≤ r ∧ Meas… [9d9b6f] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 < (μ {x}).toReal ∧ MeasureTheory.IsProbabili… [d3de86] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ 0 ≤ r… [17eb68] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ 0 ≤ r… [17eb68] | `OpenTheory.Probability.tvDist` | direct (1) | `lower-only` (L=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [be23c3] | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (d : Fin n → α), A d ≤ 1 ∧ ∫⁻ (d : StatLean.… [d03562] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ v_Prop → v_Prop_1 ∧ u = true → v_Prop ∧ u = true | `Bool.true` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Invariant (fun σ x… [dc10e1] | `OpenTheory.Bridge.symmetryCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ n | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Invariant f g | `OpenTheory.Bridge.invarianceCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty β ∧ ProbabilityTheory.IsMarkovKernel κ | `Measurable` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Deterministic s.ta… [a12365] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s_1.model = s.model ∧ ∀ (o : γ) (y : β), 0 ≤ s… [4207a3] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ g ∈ E, ∀ (hg : Measurable g), OpenTheory.Bri… [79ca76] | `OpenTheory.Bridge.RetaskBound` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (s : Fin n_1 → Fin n → ℝ), A s ≤ 1 ∧ ∫⁻ (s :… [5e5df0] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej μ_1 f g < ENNReal.ofReal… [d780ba] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f | `OpenTheory.Bridge.Junta.flipRej` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f | `OpenTheory.Bridge.flipCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f | `OpenTheory.Bridge.juntaCheck` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ v_String ∈ OpenTheory.Bridge.Generative.indexe… [0bf64c] | `HAppend.hAppend` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (k : ℕ), ∃ y, ¬g k y [719ad8] | `OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_query_atTop_prefix` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (z : α × β), s.pointLoss x z = 0 ∨ s.pointLo… [ae16a6] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.BinomialTail.binomCdf n k r ≤ r_2 ∧… [f75296] | `OpenTheory.Assumptions.Setting.empRisk` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ decide (Fintype.card α ≤ k) = true | `Finite` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ (decide (v_SubadditiveCost.costXY f ≤ k) && de… [59ed4c] | `OpenTheory.Generative.SubadditiveCost.costXZ` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [6bc6bf] | `OpenTheory.Bridge.Generative.BridgePropagation.NatCostBudget.toCostVector` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [975016] | `Rat.cast` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ E ⊆ E_1 | `OpenTheory.Assumptions.Near` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ E ⊆ E_1 | `OpenTheory.Bridge.LocalToGlobal` | direct (2) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ ρ ∈ E_1, MeasureTheory.IsProbabilityMeasure… [edfa5d] | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [5d063b] | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | direct (3) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (i : Fin k_1), v_TwoLayerNet.W₂ 0 i = ↑(f i)… [1112e3] | `Rat.cast` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (k : ℕ), ∃ y, ¬g k y [be15bf] | `OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_query_all_nat_traj` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty α ∧ Nonempty β ∧ MeasureTheory.IsProb… [7cc6d4] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [c99c34] | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Nonempty β ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ v_TestClass.tests ⊆ v_TestClass_1.tests | `OpenTheory.Assumptions.NearPopulation` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p… [ef1661] | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ n / k ∧ 1 ≤ k | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (g : β), MeasurableSet (f g) | `Measurable` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 0 < r ∧ 1 ≤ k | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.empRidgeGrad` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (y : β), ∑ c, ℓ_1 y c ^ 2 ≤ r_1 ^ 2 ∧ 0 < r… [16b137] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (y : β), ∑ c, ℓ_1 y c ^ 2 ≤ r_2 ^ 2 ∧ ∀ (x :… [868d57] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Assumptions.Holds` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Assumptions.Holds` | direct (3) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ s.sampling E ≤ e ∧ ENNReal.ofReal \|(s.samplin… [a12dd2] | `OpenTheory.Assumptions.Setting.sampling` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [6ff1ec] | `NeZero` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (k : Fin k), ENNReal.ofReal (f_2 k + r) ≤ e_… [9e0e80] | `OpenTheory.Bridge.Accepts` | direct (1) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `AddAut` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `ConvexOn` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Finset.filter` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Function.Injective` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `HasDerivAt` | direct (6) | `upper-only` (U=6) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `LinearMap.IsSymmetric` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Measurable` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `MeasurableSingletonClass` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `MeasureTheory.IsProbabilityMeasure` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `MeasureTheory.Measure.AbsolutelyContinuous` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `MeasureTheory.Measure.map` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Module.finrank` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Nat.factorial` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OfScientific.ofScientific` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.ActivationFunction.σ` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Architecture.FiniteClass` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.Bounded01` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.Nonneg` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.ZeroOne` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Population.Probability` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Sampling.Contaminated` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Sampling.IID` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Setting.bayesRisk` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Deterministic` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.BinomialTail.numErrors` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Checks.hornerState` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Checks.popTree` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Checks.popWord` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Dataset.empiricalRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.CostVector.params` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | direct (10) | `upper-only` (U=10) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | direct (10) | `upper-only` (U=10) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.matFrobNormSq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.oneHot_indicator_normSq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisFinset` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTarget` | direct (6) | `upper-only` (U=6) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTask` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.xorHypercube_card` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeCount` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.FiniteWithoutReplacement.measurableSet_zero_empRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.RepMixin.intervene` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.SequenceArchSeparation.arSeqOf` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.SequenceArchSeparation.causalMaskRow` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.SequenceArchSeparation.kvPrefix` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.SequenceArchSeparation.layer1RawScore` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.SequenceArchSeparation.layer2RawScore` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | direct (1) | `open-gap` (L=2, U=1) | — | `bridge-open` (samples) |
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
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLCert` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.TrajectoryGeneralization.abs_min_one_sq_sub_le` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.TrajectoryGeneralization.clippedSqLoss` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.TransformerGeneralization.layerParameterPerturbationEnvelope` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.dotProduct` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.l2Norm` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.matVec` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.rademacherAvg` | direct (6) | `upper-only` (U=6) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.seedLaw` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.subGaussianOpTail` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Optim.Adam.State.stepCount` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Optim.AdamW.State.stepCount` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Optim.Step.parameters` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `ProbabilityTheory.uniformOn` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `Singleton.singleton` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `StatLean.StatisticalLearning.empRisk` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `WithLp.ofLp` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `ZMod.commRing` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `tsum` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ v_Finset.Nonempty | `OpenTheory.PACBayes.IsDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_Finset.Nonempty | `StatLean.StatisticalLearning.IsERM` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | `Set.iUnion` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ v_Finset.Nonempty ∧ r_1 * r_2 + (↑v_Arch.param… [23f923] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_Finset.Nonempty ∧ OpenTheory.Generative.Expa… [997997] | `Finset.filter` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [c006da] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_Finset.Nonempty ∧ ∃ hstar ∈ v_Finset, ∀ (t :… [85d33e] | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (v : Fin k), 0 < f v ∧ v_Finset.Nonempty | `OpenTheory.PACBayes.kl` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 s.loss | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [12b12e] | `entropyIntegralTrunc` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [e42a8a] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7008b6] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [8dbeba] | `OpenTheory.PACBayes.badEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Objective.Nonneg` | `inherited-ceiling` | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Setting.pointLoss` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [cb43db] | `OpenTheory.BinomialTail.numErrors` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.Bounded01 s.l… [123910] | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.Bounded01 s.l… [123910] | `OpenTheory.Generative.ennClassRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.Bounded01 s.l… [123910] | `OpenTheory.Generative.ennRisk` | `inherited-ceiling` | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [e150c8] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Assumptions.Sampling.IID` | direct (2) | `upper-only` (U=5) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [094e84] | `OpenTheory.Assumptions.Sampling.Exchangeable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [094e84] | `OpenTheory.Assumptions.Sampling.MDependent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [094e84] | `OpenTheory.Assumptions.Sampling.Stationary` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID P S ∧ Meas… [094e84] | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 2 ≤ k ∧ 0 < P E ∧ MeasurableSet E ∧ P E < 1 ∧… [6899fd] | `OpenTheory.Assumptions.Sampling.IID` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.Integrable f μ | `MeasureTheory.AEStronglyMeasurable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_TwoLayerFactorState.a x = v_TwoLayerFactorState.b x | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.TwoLayerFactorState.a` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_TwoLayerFactorState.a x ^ 2 < f x / 2 ∧ 0 <… [8fa27e] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.TwoLayerFactorState.a` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_TwoLayerFactorState.a x ≤ √(f x) ∧ 0 < v_Two… [c3ac56] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.TwoLayerFactorState.a` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `MeasureTheory.IsProbabilityMeasure` | `inherited-false` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `OpenTheory.Assumptions.Setting.bayesRisk` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [ff1e73] | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ Nonempty α ∧ OpenTheory.Assumptions.Task.Deter… [0816de] | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [908344] | `OpenTheory.Assumptions.Setting.bayesRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [908344] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k_2 ≤ k_3 | `OpenTheory.Checks.tailFast` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ k_4 * OpenTheory.BinomialTail.tailNumerator k… [585287] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k_4 * OpenTheory.BinomialTail.tailNumerator k… [33e9be] | `OpenTheory.PoolRate.Claim` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 ℓ | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne ℓ | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : OpenTheory.QuantizedMLP.Code 118 4) (z… [131ab8] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass s.model | `OpenTheory.Assumptions.Architecture.CountableClass` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [dfd629] | `OpenTheory.BinomialTail.occamEvent` | `inherited-ceiling` | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : α), ∑' (x : f i), ℓ i x ≤ 1 ∧ ∑' (i : α), g i ≤ 1 | `tsum` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k), OpenTheory.PACBayes.IsDist (ℓ i) | `OpenTheory.PACBayes.IsDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i v ∧ ∀ (… [14f85f] | `OpenTheory.PACBayes.kl` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.IsProbabilityMeasure S | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [7850da] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [2cdd2a] | `OpenTheory.Population.risk` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [9ef765] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β) (z : α), ℓ h z ∈ Set.Icc 0 1 | `OpenTheory.PACBayes.sum_loss_mem` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9f37d8] | `MeasureTheory.Integrable` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9f37d8] | `OpenTheory.PACBayes.catoni` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9f37d8] | `StatLean.StatisticalLearning.risk` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [a5cee9] | `Set.iUnion` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [316198] | `OpenTheory.PACBayes.badEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [316198] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), v_Dataset.empiricalRisk (ℓ x) ℓ_1 ≤… [55c327] | `OpenTheory.Population.risk` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ r ≤ r_1 | `OpenTheory.subGaussianOpTail` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.subGaussianOpTail` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ √(2 * Real.log 2) < r | `OpenTheory.subGaussianOpTail` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [b38583] | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_VecAdamState.m1 x = 0 ∧ v_VecAdamState.v2 x… [b8c497] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.VecAdamState.params` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_VecAdamState.m1 x = 0 ∧ v_VecAdamState.v2 x… [bf72bd] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.VecAdamState.params` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.IsDist f ∧ ∀ (h : α), 0 < g h | `OpenTheory.PACBayes.expect` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k_1 ≤ k_2 ∧ k < 2 ^ k_1 | `Finset.filter` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_Prod ∈ OpenTheory.Specs.Generative.m1CorePropositions | `OpenTheory.Generative.FormWF` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Measurable f | `AEMeasurable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [57d2b7] | `Measurable` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k >>> k_1 = 0 | `HShiftRight.hShiftRight` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [635636] | `MeasureTheory.Measure.map` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [c003ad] | `Nat.descFactorial` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ 1 ≤ k_1 | `Measurable` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ 0 ≤ r ∧ 1 ≤ k_1 | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 *… [f9f0eb] | `OpenTheory.Generative.SequenceArchSeparation.attnLogits` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [683132] | `Matrix.transpose` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [6795cd] | `deriv` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∑ j, ℓ x j ^ 2 ≤ r | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralPred` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∑ j, ℓ x j ^ 2 ≤ r ∧ 0 ≤ r | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralPred` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (b : Fin k → Bool), ∃ h ∈ E, ∀ (i : Fin k),… [b149d7] | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_Algorithm.GradientDescent r f | `OpenTheory.Assumptions.Algorithm.Deterministic` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (t : ℝ) (j : Fin k_1) (k_3 : Fin k_2), HasDe… [a42ecf] | `Matrix.transpose` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (θ : α), 0 ≤ f θ ∧ ∑ θ, f θ = 1 | `OpenTheory.PACBayes.IsDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nontrivial α | `OpenTheory.Generative.NativeRegionInconsistent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Population.Uniform μ | `OpenTheory.Assumptions.Population.FiniteSupport` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform μ ∧ Nonempty α | `OpenTheory.Assumptions.Population.Probability` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.prodDist ℓ f ≠ 0 | `OpenTheory.PACBayes.prodDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : α), \|f z - g z\| ≤ r ∧ MeasureTheory.I… [8b4f71] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ᵐ (z : α) ∂v_Population.law, 0 ≤ f z ∧ f z ≤… [d010cf] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.IsRademacherVec f | `OpenTheory.IsRademacherVec` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.IsRademacherSignVec f | `OpenTheory.IsRademacherSignVec` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.IsRademacherSignVec f | `OpenTheory.IsRademacherVec` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ \|OpenTheory.rademacherAvg g (fun i => -f_2 i)… [9258de] | `OpenTheory.rademacherAvg` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Population.Dirac x μ | `OpenTheory.Assumptions.Population.FiniteSupport` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ s ∈ {s \| OpenTheory.Assumptions.Sampling.IID… [0a09d1] | `OpenTheory.Assumptions.Setting.task` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [aad61a] | `OpenTheory.Population.risk` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [2c0e74] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measurable (ℓ… [d76ff0] | `OpenTheory.Population.risk` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nonempty α | `Finset.sup'` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nonempty α | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nonempty α | `OpenTheory.Pillars.Identifiable` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nonempty α | `ProbabilityTheory.cond` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ Nonempty α | `Singleton.singleton` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ Nonempty α ∧ 0 < k | `OpenTheory.Pillars.Identifiable` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [e59476] | `OpenTheory.Assumptions.Population.Probability` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [e6c4e4] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Architecture.Temperatur… [9a7bf4] | `OpenTheory.Assumptions.Architecture.EpsilonSampling` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Architecture.Temperatur… [9a7bf4] | `OpenTheory.Assumptions.Architecture.MinP` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Architecture.Temperatur… [9a7bf4] | `OpenTheory.Assumptions.Architecture.TopK` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Architecture.Greedy f ∧… [3f2489] | `OpenTheory.Assumptions.Architecture.TopK` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_Chain.IgnoresPast ∧ v_Chain.IdenticalSteps ∧… [b79e4c] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ n ≤ Fintype.card α | `ProbabilityTheory.uniformOn` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 < Fintype.card α ∧ n ≤ Fintype.card α | `ProbabilityTheory.uniformOn` | direct (2) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ProbabilityTheory.IsFiniteKernel κ ∧ 0 < Finty… [151f75] | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ μ.AbsolutelyContinuous μ_1 ∧ MeasureTheory.IsF… [304bf9] | `MeasureTheory.Measure.rnDeriv` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↑k_1 * r_3 * r_4 ≥ Real.log ((↑k - 1) * r_1 /… [fb62c4] | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ r ≤ 1 | `OpenTheory.Generative.FiniteWithoutReplacement.pow_one_sub_le_exp` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ r ≤ 1 | `Singleton.singleton` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ r ≤ 1 | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 < r_2 ∧ Real.log (r_1 / r_2) / r ≤ ↑k ∧ 0 <… [bf18c5] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.one_sub_pow_mul_le_of_log` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 < r_2 ∧ Real.log (r_1 / r_2) / r ≤ ↑k ∧ 0 <… [bf18c5] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.one_sub_pow_mul_le_of_log_le` | `none` | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.TransformerGeneralization.transformerStackLip` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t ∧ 0 ≤ r | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f… [2f726c] | `OpenTheory.TransformerGeneralization.transformerStackLip` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ NeZero q ∧ NeZero p | `AddAut` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ NeZero q ∧ NeZero p | `Function.Injective` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ NeZero q ∧ NeZero p | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ NeZero q ∧ NeZero p | `OpenTheory.Generative.ExpandedAssumptionsTheory.prodZMod_card` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ 2 ≤ Fintype.card (AddAut α) | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTarget` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : α), \|ℓ x z\| ≤ r ∧ Measurable (ℓ x) | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Nonneg s.loss… [65a98a] | `OpenTheory.Generative.ennRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.memUpdat… [e1a35f] | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ NeZero k | `OpenTheory.Generative.SequenceArchSeparation.arNextToken` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ NeZero k | `OpenTheory.Spec.Target` | direct (1) | `upper-only` (U=19) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ OpenTheory.PoolRate.Claim (fun i =>… [ef3ddc] | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ OpenTheory.PoolRate.Claim (fun i =>… [77978b] | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ ∀ (c : Fin k), c ≠ v_Fin → f c < f v_Fin | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ OpenTheory.JudgedRate.Claim (fun i… [30ea76] | `OpenTheory.DesignSampling.poolRate` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ NeZero k_1 | `OpenTheory.Observable.mean` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ NeZero k_1 | `OpenTheory.Spec.Target` | direct (2) | `upper-only` (U=21) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [caa95d] | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [caa95d] | `OpenTheory.Sound` | direct (2) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ ∀ (s : Fin (k_2 + k_3)… [6b4116] | `OpenTheory.Sound` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤… [1f7675] | `OpenTheory.Sound` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ NeZero k_1 ∧ OpenTheory.RateGap.Cla… [d82fdc] | `OpenTheory.RateGap.Params.qA` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ NeZero k ∧ 0 ≤ r | `OpenTheory.Sound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Sound` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.Sound` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ f ≠ g | `OpenTheory.Generative.NativeRegionInconsistent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass f | `OpenTheory.Assumptions.Architecture.CountableClass` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Population.Uniform s.population | `MeasureTheory.IsProbabilityMeasure` | `inherited-false` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Population.Uniform s.population | `OpenTheory.Assumptions.Population.Probability` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ r | `OpenTheory.subGaussianOpTail` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ r | `Singleton.singleton` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ 0 ≤ r | `OpenTheory.gordonThreshold` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.BallCover.coverAxis` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (a b : ℝ), \|f a - f b\| ≤ r * \|a - b\| | `OpenTheory.Generative.pos_real_implies_nonneg` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ v_Fin ≠ ⟨2 * ↑v_UniqueQueryPrompt.queryIdx + 1… [4aabed] | `OpenTheory.Generative.SequenceArchSeparation.layer2RawScore` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ ‖v_Parameters_1‖ ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (i : Fin k) (j : Fin k_1), \|v_Matrix i j\|… [f6a314] | `OpenTheory.frobeniusSq` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `Function.Bijective` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k ≤ k_1 ∧ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.BallCover.coverAxis` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β), \|ℓ h z - ℓ g z\|… [84b2b0] | `IsCompact` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.BinomialTail.binomCdf n k r ≤ r_1 *… [54677a] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 1 ≤ ↑v_Fin ∧ 0 ≤ r | `OpenTheory.InContextRetrieval.iclRowWeights` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 1 ≤ ↑v_Fin ∧ 0 ≤ r | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 < r | `OpenTheory.Generative.pos_real_implies_nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 < r | `OpenTheory.TrajectoryGeneralization.clippedSqLoss` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ r_2 < 1 ∧ 0 < r ∧ 0 ≤ r_2 ∧ r * r_1 < 1 ∧ 0 ≤… [f8e504] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.adamWSignTrajectory` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 < r ∧ 1 ≤ n | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [3417fd] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [6e9a77] | `OpenTheory.Assumptions.Setting.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ h ∈ v_Finset, Measurable (supervisedLossClas… [9c4311] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [de5c30] | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [50798f] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (h : OpenTheory.QuantizedMLP.Code k k_1), Me… [d0bc91] | `StatLean.StatisticalLearning.empRisk` | direct (2) | `upper-only` (U=6) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ Real.log (r_1 / r_2) / r < ↑k ∧ 0 < r_2 ∧ r <… [ca0d58] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.one_sub_pow_mul_lt_of_log` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ r_2 ∈ Set.Icc 0 1 ∧ OpenTheory.PACBayes.catoni… [2ecc12] | `OpenTheory.PACBayes.catoni` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ r_1 ∈ Set.Icc 0 1 ∧ 0 < r | `OpenTheory.PACBayes.catoni` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (z : α), f z ∈ Set.Icc (-r) r ∧ 0 < r ∧ 0 ≤… [6dffc2] | `OpenTheory.Generative.DepthSeparationAndHierarchy.sampleMean_abs_sub_ge_le` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 < r_2 ∧ r < 1 ∧ Real.log (r_1 / r_2) / r ≤ ↑… [310d22] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.one_sub_pow_mul_le_of_log` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ‖v_Prod.1‖ ≤ r_1 ∧ 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2… [99cef0] | `OpenTheory.Parameters` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ‖x - y‖ ≤ r ∧ 0 ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [874c42] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [f66269] | `OpenTheory.TransformerGeneralization.transformerParamLoss` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [99f458] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤ r * ‖p₁… [f3236d] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (s : StatLean.StatisticalLearning.Sample β n… [a0b6d9] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ OpenTheory.… [80599f] | `OpenTheory.HeldOut.Claim` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [c81eb7] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.TrajectoryGeneralization.paramLossLipConst` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ NeZero k ∧ k_1 ≤ k_2 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.DesignSampling.seedFrac` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ r_1 ∈ Set.Icc 0 1 | `OpenTheory.PACBayes.catoni_base_pos` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ r_1 ∈ Set.Icc 0 1 | `OpenTheory.PACBayes.exp_neg_mul_le` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (a b : ℝ), \|v_ActivationFunction.σ a - v_Ac… [7d11c3] | `OpenTheory.ActivationFunction.σ` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Checks.poolCheck k k_1 k_2 k_3 k_4… [f26d6a] | `OpenTheory.PoolRate.Claim` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k) (j : Fin k_1), HasDerivAt (fun s… [9cf036] | `HasDerivAt` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (y : β), ℓ_1 (ℓ_2 y) = ℓ_2 y ∧ OpenTheory.Ge… [ca05df] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralPred` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k_1 ≤ k | `Function.Injective` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [846b6a] | `OpenTheory.Generative.SequenceArchSeparation.causalRecurrentPred` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 < k ∧ k_1 ≤ k ∧ k_2 ≤ k | `Nat.descFactorial` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7c453f] | `OpenTheory.Sound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∃ g, g + g ≠ 0 | `AddAut` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k) (j : Fin k_1), \|v_Matrix i j\|… [e83f0d] | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [3fd878] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [17643c] | `OpenTheory.Assumptions.Setting.law` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [275486] | `OpenTheory.BinomialTail.count` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k ≤ Fintype.card α | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k ≤ Fintype.card α | `Set.Nonempty` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ k ≤ Fintype.card α ∧ ProbabilityTheory.IsMarkovKernel κ | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (x : α) (y : β), ℓ_2 x y = OpenTheory.Genera… [119a39] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.popSqRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [321f46] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [321f46] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGrad` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [150943] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | direct (2) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [c8651b] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [1c9414] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [d55422] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [610dd1] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | direct (1) | `upper-only` (U=11) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [3f7058] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ Real.log ((∑ y, ∑ j, (ℓ_4 y j - r / (r + r_2)… [b0b03b] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (y : β), ℓ_… [45071a] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralMomentumTrajectory` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [c35da5] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (a : ZMod 2), 0 ≤ f a ∧ ∀ (a : ZMod 2), f a ≤ 1 | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.IsProbabilityMeasure μ | `MeasureTheory.IsFiniteMeasure` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [ead13c] | `OpenTheory.Sound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [24fcbc] | `OpenTheory.Assumptions.dataLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ 0 < k | `OpenTheory.Pillars.Identifiable` | direct (2) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (i : Fin k), \|f i\| ≤ 1 ∧ 0 < k | `OpenTheory.abs_mean_le_of_abs_le_one` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ 1 ≤ k | `OpenTheory.Generative.ge1_implies_pos` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (z : α), \|ℓ x z - ℓ y z\| ≤ r ∧ 1 ≤ k | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 ≤ r ∧ \|r_1\| ≤ r ∧ 1 ≤ k | `OpenTheory.BallCover.axisCoord` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `AddAut` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.Generative.ge2_implies_ge1` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.PACBayes.kl` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.QuantizedMLP.centre_mass_pos` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.QuantizedMLP.centredPrior` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 2 ≤ k | `OpenTheory.QuantizedMLP.centredWeight` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [c98313] | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | direct (1) | `open-gap` (L=1, U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [20d8d4] | `OpenTheory.Generative.SequenceArchSeparation.IndexedLinearSSM.b` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [20d8d4] | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | `inherited-ceiling` | `open-gap` (L=1, U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ Nat.Prime k | `Nat.Prime` | `none` | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.ge5_implies_ge2` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (vals : Fin k_1 → Fin k) (q : Fin k_1) (v :… [0d8a82] | `OpenTheory.Generative.SequenceArchSeparation.IndexedLinearSSM.b` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ NeZero k ∧ 2 ≤ k | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.ge5_implies_ge2` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_2 ∧ ∀ (y : β), ℓ… [0f69ac] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.popSqRisk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ Real.log (8 * ↑k) ≤ r ∧ 1 ≤ k | `OpenTheory.Generative.SequenceArchSeparation.inductionHead_margin_ge_half` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 < r ∧ 1 ≤ k | `ExistsUnique` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ 0 < r ∧ 0 ≤… [140136] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | direct (1) | `upper-only` (U=11) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (c : β) (j : γ), OpenTheory.Generative.Empir… [1d44b5] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.empRidgeLoss` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (i : Fin k), ∑ c, (f i).2 c ^ 2 ≤ r_2 ^ 2 ∧… [536cae] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ↳ ∀ (c : β) (j : γ), OpenTheory.Generative.Empir… [393bea] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | direct (1) | `upper-only` (U=11) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ ∀ (vals : Fin k_1 → Fin k) (q : Fin k_1), v_In… [6043b3] | `OpenTheory.Generative.SequenceArchSeparation.IndexedRecurrentModel.readout` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k_1 ≤ k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ k ∧ 0 ≤ r_4 | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (x : α), \|f_2 x\| ≤ 1 ∧ OpenTheory.IsRadema… [f7027e] | `OpenTheory.rademacherAvg` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ k_3 * OpenTheory.BinomialTail.tailNumerator v_… [b2c052] | `OpenTheory.HeldOut.Claim` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Squared ℓ | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set.Icc 0 1… [22e116] | `OpenTheory.Population.risk` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k), ∑ v, ℓ i v = 1 | `OpenTheory.PACBayes.prodDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ i v | `OpenTheory.PACBayes.prodDist` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ LipschitzWith c f | `OpenTheory.predictionError` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ MeasureTheory.AEStronglyMeasurable (OpenTheory… [c9aff7] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_Matrix.transpose * v_Matrix = 1 ∧ v_Matrix_1… [54e85e] | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.matrixFactorGDTrajectory` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.uniformOn v_Finset v_Fin ≠ 0 | `OpenTheory.PACBayes.uniformOn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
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
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Generative.WellPosedSetting` | direct (11) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Generative.ennClassRisk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Generative.ennRisk` | `inherited-false` | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `OpenTheory.Generative.seqRolloutLaw` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Holds v_Region f ∧ Open… [7a7703] | `OpenTheory.Generative.NativeSequentNonVacuous` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Dirac x μ | `OpenTheory.Assumptions.Population.Probability` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ Measurable f | `OpenTheory.Assumptions.RandomSize.sizeLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ Measurable f ∧ ∀ (x_2 : α), κ x_2 = MeasureThe… [8c9293] | `OpenTheory.Assumptions.Task.ViaNoise` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic κ f | `Measurable` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic κ f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Task.FactorsThrough f g… [087d88] | `OpenTheory.Assumptions.Task.KernelFactorsThrough` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ProbabilityTheory.IsFiniteKernel κ ∧ OpenTheor… [be7422] | `OpenTheory.Assumptions.Sampling.labelled` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Sampling.CovariateShift μ κ S | `OpenTheory.Assumptions.Sampling.Shifted` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ Nonempty α | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ v_Chain.IgnoresPast ∧ Nonempty α | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Probability… [0e3ada] | `MeasureTheory.IsFiniteMeasure` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Probability… [0e3ada] | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Probability… [b069e9] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Architecture.ResidualMLP k k_1 f | `OpenTheory.Assumptions.Architecture.PiecewiseAffine` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [5187e1] | `OpenTheory.Assumptions.Task.FactorsThrough` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ (t : ℕ) (d : α), Measurable (v_Algorithm.ste… [6aecad] | `OpenTheory.Assumptions.Algorithm.stateLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.Integrable (s.pointLoss x) s.law | `OpenTheory.Generative.ennRisk` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ MeasureTh… [3e960b] | `OpenTheory.Generative.ennRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsFiniteMeasure P ∧ OpenTheory.A… [1a73c4] | `OpenTheory.Assumptions.Sampling.Independent` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Architecture.ModelIsHom… [0fe81f] | `OpenTheory.Assumptions.Architecture.PositivelyHomogeneous` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ E ⊆ E_1 | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ E ⊆ E_1 | `OpenTheory.Pillars.minimaxExcess` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Architecture.TorchMLP f | `OpenTheory.Assumptions.Architecture.InputLipschitz` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [a0dff2] | `OpenTheory.Assumptions.Architecture.DeepMLP` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [a0dff2] | `OpenTheory.Assumptions.Architecture.InputLipschitz` | `inherited-ceiling` | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [a0dff2] | `OpenTheory.Assumptions.Architecture.PiecewiseAffine` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Architecture.GrammarMLP… [a0dff2] | `OpenTheory.Assumptions.Architecture.TorchMLP` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.FourierSparse k f | `OpenTheory.Assumptions.Task.Sparse` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `Measurable` | direct (3) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `MeasureTheory.IsFiniteMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `MeasureTheory.IsProbabilityMeasure` | direct (3) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `OpenTheory.Generative.WellPosedSetting` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ k ≤ Fintype.card Bool | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ProbabilityTheory.IsMarkovKernel s.task | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `OpenTheory.Assumptions.Setting.law` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Task.Deterministic s.ta… [e6da76] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ Nonempty β | `OpenTheory.Assumptions.Task.FactorsThrough` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ NeZero p | `Measurable` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ NeZero p | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ (s : OpenTheory.Assumptions.Setting α β γ α_… [41d438] | `OpenTheory.Generative.NativeSequentNonVacuous` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasurableSet E | `OpenTheory.Assumptions.RandomSize.IsStoppingTime` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ v_Chain.IgnoresPast | `OpenTheory.Assumptions.Canonical.Chain.Markov` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [b58d72] | `OpenTheory.Assumptions.Task.Junta` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ f ∈ E | `OpenTheory.Assumptions.distToSet` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Deterministic κ g… [06ac0c] | `OpenTheory.Assumptions.Task.KernelInvariant` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.GroupLaw f | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ (g_1 : α → ↑unitInterval → β), f g_1 → g g_1… [69dcaf] | `OpenTheory.Assumptions.Task.ViaNoise` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ t ∈ E, Measurable t ∧ ∀ t ∈ E, ∀ (x : α), t… [b613dc] | `OpenTheory.Assumptions.TestClass.bound` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ∀ t ∈ E, Measurable t ∧ ∀ t ∈ E, ∀ (x : α), t… [b613dc] | `OpenTheory.Assumptions.TestClass.tests` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ s.empRisk f x ≤ s.empRisk f y + r_1 ∧ s.risk x… [c36455] | `OpenTheory.Assumptions.Setting.excessRisk` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Sampling.Bootstrap f S | `OpenTheory.Assumptions.Sampling.Shifted` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ s.sampling = s_1.sampling | `OpenTheory.Assumptions.Setting.learningLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ s ∈ v_Region ∧ ∀ A ∈ E, MeasureTheory.IsProbab… [3f69ac] | `OpenTheory.Pillars.minimaxExcess` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Deterministic κ_1… [666365] | `OpenTheory.Assumptions.Task.ViaNoise` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.RandomSize.IsStoppingTime f | `OpenTheory.Assumptions.RandomSize.sizeLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Assumptions.RandomSize.sizeLaw` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure P | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Assumptions.Stream.firstK` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Assumptions.Stream.ofKernels` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ∀ (u : γ), v_AdaptiveProtocol.initData u = P ∧… [247fdc] | `OpenTheory.Assumptions.AdaptiveProtocol.exampleStream` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ MeasureTheory.IsProbabilityMeasure P ∧ Measure… [dc2fba] | `OpenTheory.Assumptions.AdaptiveProtocol.exampleStream` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ v_Region ⊆ v_Region_1 | `OpenTheory.Pillars.minimaxExcess` | direct (1) | `lower-only` (L=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.NativeRegionInconsistent… [ab921a] | `OpenTheory.Generative.NativeRegionInconsistent` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Pillars.Universal v_Region_1 f r ∧… [080c24] | `OpenTheory.Pillars.Universal` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Pillars.Identifiable v_Region_1 f ∧… [a87239] | `OpenTheory.Pillars.Identifiable` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure v_AdaptiveP… [f07856] | `MeasureTheory.IsProbabilityMeasure` | direct (2) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure s.sampling | `MeasureTheory.IsFiniteMeasure` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `Measurable` | direct (4) | `upper-only` (U=6) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `MeasureTheory.IsProbabilityMeasure` | direct (4) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ProbabilityTheory.IsMarkovKernel (v_AdaptivePr… [c39373] | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Sampling.SelectionBiased P f S | `OpenTheory.Assumptions.Sampling.Shifted` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ProbabilityTheory.IsMarkovKernel κ | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsFiniteMeasure μ ∧ f ∈ v_TestClass.tests | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Sampling.ImportanceWeighted P Q S | `OpenTheory.Assumptions.Sampling.Shifted` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (samples), `provably-untestable` (samples) |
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
| `ctx_singular_slt` | ↳ OpenTheory.HilbertSchmidt.opn (OpenTheory.Rank… [be147a] | `LinearMap.IsSymmetric.eigenvalues` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_2 < r - r_1 ∧ r_1 < r_2 ∧ OpenTheory.Hilbert… [326b80] | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ r_2 < r - r_1 ∧ r_1 < r_2 ∧ (OpenTheory.RankTr… [27e162] | `OpenTheory.HilbertSchmidt.opn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (i : Fin k), -1 < ↑(g i) + 2 * ↑(f i) * r | `OpenTheory.Singular.monomialPrior` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ r_1 < \|r\| | `MeasureTheory.Measure.restrict` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `ContinuousAt` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `HasDerivAt` | direct (3) | `upper-only` (U=11) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `MeasureTheory.Integrable` | direct (6) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.Fode'` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.L1` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.L2` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.abs_mul_rpow` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.gauss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.postMean` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.q` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.q1` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.sq_mul_rpow` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.BayesToy.w` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.Plateau.exp_mul_log_inv` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.Riccati.exp_mul_log_inv'` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `OpenTheory.Singular.box` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `ProbabilityTheory.stdGaussian` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.Riccati.phi` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ 0 < r_1 | `Set.Ioi` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r ∧ v_Matrix_2 * v_Matrix_2.transpose = 1… [f15706] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r_4 ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 ≤ r_… [25c8ee] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_1 ∧ r_1 ≤… [3555a2] | `ProbabilityTheory.stdGaussian` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r_2 ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ v_Matr… [d448c1] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ OpenTheory.Singular.IsRLCT f… [89d54e] | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ -1 < r_1 | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ r ^ 2 < r_1 | `OpenTheory.Plateau.mode` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ Module.finrank ℝ α = k ∧ Module.finran… [d14201] | `OpenTheory.HilbertSchmidt.hs` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ Module.finrank ℝ α = k ∧ Module.finran… [d14201] | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r < 1 ∧ 0 < r | `OpenTheory.Riccati.log_inv_nonneg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ∀ a ∉ v_Finset, f… [3bb0b9] | `Set.Ioi` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ v_Matrix_2 * v_Matrix_2.transpose = 1… [1db9ac] | `Real.decidableLE` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ k_3 < k ∧ 0 < r ∧ v_Matrix_2 * v_Matrix_2.tran… [e1c910] | `OpenTheory.HilbertSchmidt.opn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_3 ∧ ∀ (k :… [ad66a1] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 1 < r * r_1 | `Set.Ioi` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ r < r_1 / (↑k + 1) | `OpenTheory.Singular.box` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r * \|∏ i, v_EuclideanSpace.ofLp i ^ f i\| ≤ 0 ∧ 0 < r | `WithLp.ofLp` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ r_2 ∈ Metric.ball r_1 1 ∧ ∀ (x : ℝ), \… [9e100f] | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ Measurable f ∧ ∀ (u : ℝ), \|f u\| ≤ 1… [f8ecc4] | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (k : ℕ), 0 ≤ f k | `OpenTheory.Plateau.lamD` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | `OpenTheory.Plateau.amp` | direct (2) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | `OpenTheory.Plateau.diagSol` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : ℕ), r ^ 2 < f i | `OpenTheory.Plateau.prodBA` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ ∀ (i : ℕ), r ^ 2 < f i | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ ∀ (i : ℕ), r ^ 2 < f i | `OpenTheory.Plateau.initState` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ g 0 = OpenTheory… [a89653] | `OpenTheory.Plateau.prodBA` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ \|r_1\| ≤ r_2 | `OpenTheory.BayesToy.w` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ 0 < r_… [604230] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ r * r_1 < 1 | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r ∧ ∀ (i : Fin k), v_EuclideanSpace.ofLp i… [9976f3] | `Finset.prod` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ OpenTheory.Trunc… [3d64d0] | `ProbabilityTheory.stdGaussian` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ IsMonomialAt k f x | `OpenTheory.Singular.chartMonomial` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (i : Fin k), 0 < f i → r ≤ (↑(g i) + 1) / (2… [a6a4e4] | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r_2 ∧ Finite α ∧ ∀ (i : α), g i → 1 < f i… [d60c77] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ AnalyticOnNhd ℝ f ↑v_Opens ∧ ∀ x ∈ v_Opens, ∃ᶠ… [2200c3] | `IsManifold` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ tsupport g ⊆ ↑v_Opens ∧ Continuous g ∧ Analyti… [ec84b7] | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ tsupport g ⊆ ↑v_Opens ∧ Continuous g ∧ Analyti… [ec84b7] | `OpenTheory.Singular.exists_isRLCT` | `none` | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (i : Fin k), Measurable (ℓ i) | `Finset.prod` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ IsProperMap f ∧ Set.BijOn f (f ⁻¹' {x \| g ↑x… [935055] | `Function.Surjective` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_LinearMap.IsSymmetric ∧ ∀ (y : α), v_LinearM… [6175d5] | `Inner.inner` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (t : ℝ), HasDerivAt f (OpenTheory.Plateau.gr… [fcabe6] | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (t : ℝ), HasDerivAt f (OpenTheory.Plateau.gr… [fcabe6] | `OpenTheory.Plateau.gap` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ∀ (t : ℝ), HasDerivAt f (OpenTheory.Plateau.gr… [83977d] | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_Matrix_2 * v_Matrix_2.transpose = 1 ∧ k_2 ≤… [59ea9d] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ -1 < r | `MeasureTheory.Measure.restrict` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 ≤ r_1 ∧ -1 < r | `IntervalIntegrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ IsUnit v_ContinuousLinearMap ∧ v_ContinuousLin… [b84e03] | `IsUnit` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ IsUnit v_ContinuousLinearMap ∧ v_ContinuousLin… [9b8003] | `Inner.inner` | direct (2) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ ∀ (c : β), 0 ≤ g c ∧ IsUnit v_ContinuousLinear… [c4e8e7] | `Inner.inner` | direct (3) | `upper-only` (U=9) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ ∀ (c : β), 0 ≤ g c ∧ IsUnit v_ContinuousLinear… [c4e8e7] | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ ↳ 0 < g x ∧ ∀ (c : β), 0 ≤ g c ∧ IsUnit v_Contin… [a774e0] | `Inner.inner` | direct (1) | `upper-only` (U=10) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_ContinuousLinearMap = ContinuousLinearMap.id… [8f94b1] | `Inner.inner` | direct (2) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ \|r\| ≤ r_2 | `OpenTheory.BayesToy.exp_shift_le` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r_1 | `MeasureTheory.Measure.restrict` | direct (2) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r_1 | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 < r ∧ 0 < r_1 ∧ Module.finrank ℝ α = k ∧ ∀… [5d4a7c] | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ r_1 < r ∧ 1 ≤ r_2 ∧ 0 < r_1 ∧ Module.finrank ℝ… [92c96d] | `OpenTheory.HilbertSchmidt.hs` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ^ 2 < r ∧ 0 < r_1 | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ^ 2 < r ∧ 0 < r_1 | `OpenTheory.Plateau.coef_pos` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ^ 2 < r ∧ 0 < r_1 | `OpenTheory.Plateau.denom_ge_one` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ^ 2 < r ∧ 0 < r_1 | `OpenTheory.Plateau.mode` | direct (2) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_1 ∧ r = 0 | `MeasureTheory.Measure.restrict` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 < r ∧ 0 < r_1 ∧ ∀ (i : Fin k_1), ⋯.eigenva… [215b61] | `OpenTheory.HilbertSchmidt.hs` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 1 ≤ r ∧ 0 < f v_Fin | `Finset.prod` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 1 ≤ r ∧ 0 < f v_Fin | `OpenTheory.Singular.partition` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.Plateau… [796ff5] | `Set.Ioi` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ g r = f_2 r ∧ ContDiff ℝ 1 f ∧ ContinuousOn f_… [6ef9d6] | `Set.EqOn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (i : Fin k), v_EuclideanSpace.ofLp i ≠ 0 | `Finset.prod` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r_1 | `OpenTheory.Riccati.phi` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (z : ℝ), \|g z\| ≤ r_2 + r… [2e6597] | `OpenTheory.BayesToy.gauss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 1 ≤ r ∧ 0 < r_6 ∧ 0 ≤ r_7 ∧ 0 < r_5 ∧ 0 ≤ r_3… [41c82e] | `OpenTheory.TruncationRisk.kfun` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ r * r_1 < 1 ∧ 0 ≤ r_1 | `Set.Ioi` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.TruncationRisk.kfun` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ r_5 ∧ 0 ≤ r_4 | `OpenTheory.TruncationRisk.kfun` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ \|r - r_1\| ≤ r_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.TruncationRisk.abs_sq_sub_sq_le` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ Module.finrank ℝ α = k | `OpenTheory.Perturbation.Qbot` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | `Inner.inner` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | `Module.finrank` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α = k | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ hA.eigenvalues hn v_… [2673a0] | `LinearMap.IsSymmetric.eigenvectorBasis` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ x ∈ hA.spectralSubsp… [0dc8a1] | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ r ∉ E ∧ v_LinearMap.IsSymmetric ∧ Module.finra… [7dfd44] | `LinearMap.IsSymmetric.spectralProjection` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α =… [ed5cd3] | `OpenTheory.TruncationRank.countIn` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ x ∈ hA.spectralSubspace hn E ∧ v_LinearMap.IsS… [780429] | `Inner.inner` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ Module.finrank ℝ α =… [665012] | `LinearMap.IsSymmetric.spectralProjection` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ x ∈ hA.spectralSubspace hn E ∧ v_LinearMap.IsS… [a6a8bf] | `Norm.norm` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ v_LinearMap.IsSymmetric ∧ hA.eigenvalues hn v_… [18ff04] | `LinearMap.IsSymmetric.eigenvectorBasis` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | `OpenTheory.HilbertSchmidt.hs` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ Module.finrank ℝ α = k ∧ Module.finrank ℝ β = k_1 | `OpenTheory.TruncationRisk.tangent` | direct (3) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ ↳ Module.finrank ℝ α = k ∧ x ∈ ⋯.spectralSubspac… [3b006d] | `LinearMap.adjoint` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ f_2 ∈ OpenTheory.Singular.cube k | `OpenTheory.Singular.monomialPrior` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 1 ≤ k | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r | `HasDerivAt` | direct (2) | `upper-only` (U=10) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r | `IsUnit` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r | `MeasureTheory.Measure.restrict` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ 0 ≤ r ∧ ∀ (i : Fin k_1) (j : Fin k), ↑i ≠ ↑j →… [a7879b] | `OpenTheory.Plateau.trainLoss` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ r_2 ≠ 0 | `HasDerivAt` | direct (1) | `upper-only` (U=9) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ r_1 ≠ 0 | `HasDerivAt` | direct (1) | `upper-only` (U=9) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ r_1 ≠ 0 ∧ r ≠ 0 | `OpenTheory.Plateau.mode` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_Matrix_1 * v_Matrix_1.transpose = 1 ∧ v_Matr… [1513f4] | `HasDerivAt` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ↳ v_Matrix_1 * v_Matrix_1.transpose = 1 ∧ v_Matr… [c6238f] | `Matrix.transpose` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ y ∈ (extChartAt (modelWithCornersSelf ℝ (Eucli… [78e215] | `OpenTheory.Singular.chartMap` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ 0 < r_2 ∧ r * r_1 < 1 | `Set.Ioi` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ \|r_1\| ≤ r_2 | `OpenTheory.BayesToy.abs_sub_le_of_abs_le` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ \|r_1\| ≤ r_2 | `OpenTheory.BayesToy.w` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ IsMonomialAt k (fun q => (fderiv ℝ (Subtype.va… [cfff14] | `Nonempty` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_EuclideanSpace ∈ (extChartAt (modelWithCorne… [f729c0] | `DifferentiableAt` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_Matrix * v_Matrix.transpose = 1 | `Matrix.transpose` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_Matrix * v_Matrix.transpose = 1 | `Orthonormal` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ v_Int_3 < v_Int ∧ v_Int_3 < v_Int_1 ∧ v_Int_3 < v_Int_2 | `OpenTheory.RRR.rlct8` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_singular_slt` | ↳ ∀ (z : ℝ), \|f z\| ≤ r + r_1 * z ^ 2 ∧ Measure… [ed731d] | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `Continuous` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `ContinuousLinearMap.comp` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `HSMul.hSMul` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `HasDerivAt` | direct (9) | `upper-only` (U=9) | — | `bridge-open` (samples) |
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
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.cEff` | direct (3) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.quadLoss` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.σ₂` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.decodeLinAttn` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.empRidgeGrad` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.empRidgeLoss` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.frobInner` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | direct (5) | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.gaussHermite6` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.iclPromptLoss` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | direct (2) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.updateEntry` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.InContextRetrieval.bilinearScore` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.InContextRetrieval.exp_neg_trajectory_margin_eq` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.InContextRetrieval.iclRowWeights` | `false-floor` | — | — | `bridge-open` (samples) |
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
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.preconditionedStep` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.realSign` | direct (4) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization` | `open-frontier` | `open` | 1 open (∃ C, 0 < C ∧ ∀ (P : MeasureTheory.Measure…) | `bridge-open` (samples) |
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
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k_2), \|v_TwoLayerNet.forward (v_Sa… [7cb0b6] | `OpenTheory.empiricalApproxError` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ t < k_1, ‖g (t + 1) - f (g t)‖ ≤ r ∧ ∀ (a b… [731c57] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (a b : ℝ), \|f a - f b\| ≤ \|a - b\| ∧ ∀ t <… [2864bc] | `Nat.iterate` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ 0 < OpenTheory.Precon… [1b6974] | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k), ‖f i‖ ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ∀ (i : Fin k), ‖f i‖ ≤ r ∧ ∃ i, v_Tensor_2.get… [192059] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ v_Fin_1 ≠ v_Fin | `OpenTheory.FeatureStep.preactivation` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ f_2 v_Fin_1 = true ∧ 0 ≤ r ∧… [799d28] | `OpenTheory.InContextRetrieval.scoreStep` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [16120f] | `OpenTheory.InContextRetrieval.scoreTrajectory` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ v_Tensor_1.getScalar v_Fin =… [2370d4] | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ f v_Fin_1 = true ∧ ∀… [b305a8] | `OpenTheory.InContextRetrieval.bilinearScore` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [8747dc] | `OpenTheory.InContextRetrieval.bilinearScore` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ v_Tensor.getScalar v… [a475fe] | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ g h | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPContractive.nonlinearRate` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_2 ∧… [c3534f] | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [8442a7] | `OpenTheory.MLPContractive.nonlinearRate` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ t < k_1, (OpenTheory.DeepResidualScaling.bra… [72a8d9] | `OpenTheory.DeepResidualScaling.deepResidual` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ f t ∧ ∀ (t : Fin k), 0 ≤ f_… [0860b7] | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < r_2 | `OpenTheory.MLPEndpoint.endpoint` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < r_2 | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [4020f9] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 2 * r_1 * (f x - r) ≤ ‖y‖ ^ 2 ∧ f (x… [2b2fd6] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ \|1 - r_1 * (OpenTheory.MLPCompariso… [7a7630] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [e608af] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < r_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 < r_1 ∧ r_3 < r_4 | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_2 * ↑(OpenTheory… [b8fac1] | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [bd93f3] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ (1 + r * r_1) ^ (2… [9740fd] | `OpenTheory.MultiStepSpectralBias.multistep_kernel_strict_growth` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < r_2 ∧ 0 < r_3 ∧ (r ^ 2 + r_1 ^ 2)… [ded471] | `OpenTheory.JointPLConvergence.joint_vs_single_layer_contraction_strict_improvement` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [da1058] | `OpenTheory.TwoLayerNet.forward` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [fe3742] | `OpenTheory.JointPLConvergence.feature_learning_contraction_rate_strict_improvement` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k), 0 < f i | `OpenTheory.PreconditionedDescent.coordProgress` | direct (2) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ ∀ (i : Fin k), 0 < f i | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ ∀ (i : Fin k), 0 < f i | `WithLp.ofLp` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ ∀ (i : Fin k), 0 < f i ∧ ∀ (i : Fin k), f i ≤ r | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ ∀ (i : Fin k), 0 < f i ∧ ∀ (i : Fin k), f i ≤ r | `WithLp.ofLp` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Parameters.ofLp v_Fin ≠ 0 ∧ f v_Fin < r ∧ ∀… [d087ff] | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Parameters.ofLp v_Fin ≠ 0 ∧ f v_Fin < r ∧ ∀… [d087ff] | `WithLp.ofLp` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ v_TwoLayerNet.act = v_ActivationFunction ∧ ∀ (… [1b6130] | `OpenTheory.empiricalApproxError` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ k_1 ≤ k | `OpenTheory.subspaceLiftWeights` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun z => ‖… [1010b3] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_2 | `Norm.norm` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_2 | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_2 | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPContractive.nonlinearRate` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [23e469] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [23e469] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [4901a4] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [41fc41] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `false-floor` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [92e2bc] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [dda243] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_… [dda243] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [0299a0] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [fc4f00] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [730528] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [33abf7] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [65518a] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [7ffb7f] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [be6dde] | `OpenTheory.TrajectoryGeneralization.paramLoss` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.a… [280e69] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [597137] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [acf621] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [40edb9] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [a3d7de] | `Norm.norm` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [a3d7de] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [161304] | `OpenTheory.MLPComparison.kernel` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i : Fin k_1),… [77803f] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [6b02db] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [c4d53c] | `OpenTheory.MLPContractive.uniformNormEnvelope` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [c4d53c] | `OpenTheory.MLPContractive.uniformResidualEnvelope` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [c4d53c] | `OpenTheory.MLPContractive.uniformShiftEnvelope` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧ ‖OpenThe… [9ca785] | `Norm.norm` | direct (2) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun z => ‖… [94d9cb] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧ ‖OpenThe… [f1b4ef] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [8c1d8e] | `Norm.norm` | `false-floor` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [f2210b] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [0436fb] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [0436fb] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [ab8490] | `Norm.norm` | direct (2) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [ab8490] | `OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [ab8490] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheory.MLPFix… [173e38] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [45def5] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [cdae5b] | `OpenTheory.Population.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPLocalSharpness.mlpOutputCurv` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPLocalSharpness.mlpOutputLip` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPBatchTrajectory.batchGrowth` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPContractive.nonlinearStepConst` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MLPResidual.growth` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ ‖v_Parameters_1‖ ≤ 2 * r ∧ 0 ≤ r ∧ ‖… [fd5102] | `OpenTheory.TrainedRidge.normalizedLoss` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ NeZero k… [612dec] | `OpenTheory.ConvolutionalGeneralization.convParamLoss` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [5b46c4] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [e2e99d] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 :… [48b187] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (z : α… [7305ef] | `OpenTheory.TrajectoryGeneralization.paramLoss` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2),… [9a870f] | `OpenTheory.ConvolutionalGeneralization.convForward` | direct (1) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [b647c4] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [b647c4] | `OpenTheory.TwoLayerNet.forward` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ r_3 ≤ r_4 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [dfc129] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [0e1972] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [f7b69f] | `Norm.norm` | direct (3) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1),… [9deaac] | `Norm.norm` | direct (1) | `upper-only` (U=7) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2 * r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.TrainedRidge.normalizedLoss` | direct (2) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ (OpenTheory.Attention.rowWeights v_T… [a41842] | `OpenTheory.AttentionLogitStability.weightL1Diff` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [2f12db] | `OpenTheory.EmpiricalRisk` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [6f3ba7] | `Norm.norm` | direct (2) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [612670] | `Norm.norm` | direct (1) | `upper-only` (U=10) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [9b56f2] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [d42b52] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [1c5796] | `OpenTheory.SpectralGap.bulk` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [1c5796] | `OpenTheory.SpectralGap.leading` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun z => ‖OpenTheory… [c134cb] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun z => ‖OpenTheory… [02618a] | `Norm.norm` | direct (1) | `upper-only` (U=9) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun z => ‖OpenTheory… [d62dac] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun z => ‖OpenTheory… [48ac2a] | `Norm.norm` | direct (1) | `upper-only` (U=9) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 + r * v_S… [6b1295] | `OpenTheory.SpectralGap.bulk` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 + r * v_S… [6b1295] | `OpenTheory.SpectralGap.leading` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1… [4a3d4c] | `Norm.norm` | direct (2) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ r ≤ r_1 ∧ 0 ≤ r_2 | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [b90c57] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ v_ICLRegime.κ₄ = 3 | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2 h i‖ ≤… [b42fc3] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < r | `Function.Bijective` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < r | `OpenTheory.Generative.ICLLinearAttentionGD.empRidgeGrad` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < r | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | direct (2) | `upper-only` (U=7) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < r | `OpenTheory.SpectralGap.bulk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [a6d8d1] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [32e630] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [19115e] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 2 * r * v_ICLRegime.cEff ≤ 1 | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 < k_1 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 < r… [47847a] | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.IsOrthoProjector… [816fad] | `OpenTheory.frobeniusSq` | direct (1) | `open-gap` (L=1, U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [a0d949] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `LinearMap.IsSymmetric` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `Norm.norm` | direct (2) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.Ridge.grad` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.Ridge.objective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.degreesOfFreedom` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.hat` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.ridgeSolution` | direct (3) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ MeasureTheory.IsProbabilityM… [f8c08f] | `StatLean.StatisticalLearning.risk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ OpenTheory.KernelRidge.kerne… [757645] | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [3f5df3] | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ r_1 * OpenTheory.Generative.… [2583b5] | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ OpenTheory.RidgeRisk.LabelNoise μ r_2 | `Norm.norm` | direct (2) | `upper-only` (U=7) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ MeasureTheory.IsProbabilityM… [6c1508] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Ridge.smoot… [9ca173] | `Norm.norm` | direct (2) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [7d4bfb] | `MeasureTheory.Integrable` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [7d4bfb] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [a718e2] | `Norm.norm` | direct (2) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [6ae417] | `Norm.norm` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k), 0 < g i | `OpenTheory.PreconditionedDescent.coordProgress` | direct (2) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ f (OpenTheory.PreconditionedDescent.preconditi… [fe32de] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 2 * r_1 * (f v_Parameters - r) ≤ ∑ i, v_Parame… [da83b1] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.initialOu… [78c809] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheory.MLPFix… [5af7ae] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [9b8ca2] | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [851cb6] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `Norm.norm` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [fb28aa] | `OpenTheory.l2Norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [debd98] | `OpenTheory.l2Norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [d8006e] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [312eef] | `OpenTheory.MLPTrajectory.linearizedForward` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [a384bf] | `OpenTheory.frobeniusSq` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (t : ℕ) (j : Fin k), (g x)… [ce06d2] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPBatchTraj… [d7da8f] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * ‖OpenTheory.ML… [1c9983] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `ContinuousLinearMap.comp` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `Function.Bijective` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `Inner.inner` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.KernelRidge.kernelHessian` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.KernelRidge.kernelInv` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.Ridge.hessian` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.hessianInv` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [548f1c] | `OpenTheory.SpectralGap.gap` | direct (2) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [8372fb] | `OpenTheory.SpectralGap.gap` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [bc332d] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ OpenTheory.KernelRidge.kerne… [10f5d5] | `OpenTheory.KernelRidge.kernelSmoother` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r ≤ 2 / r_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [f8bb97] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [1b8f90] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.σ… [b2a108] | `OpenTheory.l2Norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [61a215] | `OpenTheory.l2Norm` | direct (3) | `upper-only` (U=11) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv f a - deriv f b\|… [31770a] | `deriv` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ v_Tensor.getScalar v_Fin = true ∧ ∀ (j… [3f620e] | `TorchLean.Tensor.getScalar` | direct (2) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (j : Fin k), v_Tensor.getS… [abc42f] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_4 ∧ 0 < ↑k - 1 ∧ 0 ≤ r ∧ 0 < r_3 ∧ ∀ (j… [7bd088] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 ≤ r | `OpenTheory.DeepResidualScaling.one_add_div_pow_le_exp` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂… [510b1e] | `OpenTheory.rademacherAvg` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1), \|v_TwoLa… [d860b5] | `OpenTheory.TwoLayerNet.forward` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r < 1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ t < k_1, ‖g (t + 1… [1eab9d] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [587e52] | `OpenTheory.TransformerGeneralization.transformerParamLoss` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∃ i, (g v_Fin).getScalar i = true ∧ ∀ (i : Fin… [ee1878] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [bffaa4] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLScaleBase.σ₂` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters_1‖ ≤ r | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [e2a270] | `HSMul.hSMul` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k_1), (g v_Fin).getScalar i = false | `OpenTheory.AttentionAblation.headContribution` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (a b : ℝ), \|v_TwoLayerNet.act.σ a - v_TwoLa… [91d838] | `OpenTheory.TwoLayerNet.forward` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [95465f] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ∀ (z : γ), ∀ h ∈ v_Finset, v_ContinuousLinearM… [90f634] | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [1908a1] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ r_5 ≤ r_6 ∧ 0 ≤ r_4 | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [5b0e09] | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [b688fe] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | direct (3) | `upper-only` (U=3) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.convForward` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.convPreShift` | direct (1) | `upper-only` (U=1) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.convPreactivation` | direct (2) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.cyclicPatch` | direct (2) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | direct (2) | `upper-only` (U=2) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ NeZero k | `OpenTheory.ConvolutionalGeneralization.spatialShift` | direct (3) | `upper-only` (U=3) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2), \|v_ConvNe… [a5f756] | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | direct (1) | `upper-only` (U=4) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ NeZero k ∧ Function.Injective f | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | direct (1) | `upper-only` (U=3) | — | `black-box-testable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∃ i, v_Tensor_2.getScalar i = true | `OpenTheory.Attention.rowOutput` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ (OpenTheory.Attention.rowWeights v_Tensor_1 v_… [4f0b05] | `OpenTheory.AttentionLogitStability.weightL1Diff` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [382c11] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ∃ i, v_Tensor_2.getScalar i = true ∧ ∀ (i : Fi… [9407df] | `Norm.norm` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [60a15b] | `OpenTheory.l2Norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [d3f837] | `OpenTheory.FeatureStep.preactivation` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (i j : Fin k_1), ∑ l, ℓ i l * OpenTheory.coo… [2fd94d] | `OpenTheory.TwoLayerNet.act` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∃ i, (g v_Fin).getScalar i = true ∧ ∀ (i : Fin… [5b13cf] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | `OpenTheory.ConvolutionalGeneralization.archComplexity` | `false-floor` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.archComplexity` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ v_ActivationFunction.σ 0 ≠ 0 ∧ ∀ (i : Fin k_1)… [537d48] | `OpenTheory.TwoLayerNet.act` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (h : Fin k), ∃ i, (g h).getScalar i = true ∧… [c0146c] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k_2 | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k_2 | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [951c55] | `Norm.norm` | direct (1) | `upper-only` (U=8) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [951c55] | `OpenTheory.MLPContractive.uniformBatchGap` | `none` | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [f9254b] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), LipschitzWith (f_2 t) (f t) ∧ ∀… [3f8755] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ r ≠ 0 | `Module.finrank` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ r ≠ 0 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ r ≠ 0 | `OpenTheory.PreconditionedDescent.coordProgress` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [cd0026] | `HSMul.hSMul` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≠ 0 ∧ r ≠ 0 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [76869a] | `OpenTheory.l2Norm` | direct (1) | `upper-only` (U=10) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [3ab8e3] | `OpenTheory.l2Norm` | direct (1) | `upper-only` (U=11) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBranch.act.… [90d074] | `OpenTheory.l2Norm` | direct (1) | `upper-only` (U=12) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ r_1 ≠ 0 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [1efd5f] | `OpenTheory.FeatureStep.preactivation` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ OpenTheory.Generative.ICLLinearAttentionGD.fro… [952fa0] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPromptLoss` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2 x h i‖… [e19406] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_1 | `Matrix` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_1 | `OpenTheory.alignment` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_1 | `OpenTheory.frobeniusSq` | direct (2) | `open-gap` (L=1, U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.PreconditionedDescent.preconditionedStep` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.Ridge.objective` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [352791] | `OpenTheory.LocalSharpnessDescent.pl_trajectory_geometric_convergence` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [8b174e] | `OpenTheory.PreconditionedDescent.preconditionedStep` | `false-floor` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [a69100] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [27eaa2] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [397bed] | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [397bed] | `OpenTheory.PreconditionedDescent.signGD_strictly_beats_scalar_sgd` | `none` | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∃ m net_sig, net_sig.act = v_ActivationFunctio… [480a55] | `OpenTheory.TwoLayerNet.act` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finset, v_ContinuousLinearMap (OpenThe… [139e6a] | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [b00108] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k_1) (y : α), ‖f v_Parameters t y -… [b916fe] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (i : Fin k_1), v_Dataset i ∈ OpenTheory.Trai… [4be25c] | `StatLean.StatisticalLearning.empRisk` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↑v_Fin < ↑v_Fin_1 | `OpenTheory.InContextRetrieval.iclRowWeights` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [233c4c] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.archComplexity` | `false-floor` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ Continuous f | `Measurable` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ LipschitzWith c f | `Continuous` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ LipschitzWith c f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [a47bd5] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_3 h i‖ ≤… [92d8e5] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [86fef9] | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.archComplexity` | `false-floor` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ \|1 - r_1 * (OpenTheory.MLPComparison.kernel v… [de021b] | `OpenTheory.MLPComparison.predictionStep` | direct (1) | `upper-only` (U=2) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [20ffd1] | `OpenTheory.MLPComparison.linearPrediction` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∃ i, v_Tensor_1.getScalar i = true | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ∃ i, v_Tensor_1.getScalar i = true ∧ (OpenTheo… [290694] | `TorchLean.Tensor.getScalar` | direct (1) | `upper-only` (U=5) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_1 ∧ ∃ i, v_Tensor_1.getScalar i = true ∧… [341922] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ∃ i, v_Tensor_1.getScalar i = true ∧ ∀ (j : Fi… [b182d3] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ∀ (h : Fin k) (i : Fin k_1), ‖f_3 h i - f_4 h… [16b6fb] | `Norm.norm` | direct (1) | `upper-only` (U=4) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `inherited-false` | — | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [c7f662] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [657466] | `OpenTheory.FeatureStep.outputResidual` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [54102b] | `OpenTheory.MLPTrajectory.preShift` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [97b42e] | `OpenTheory.MLPTrajectory.linearizedForward` | direct (1) | `upper-only` (U=3) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [b8af2e] | `OpenTheory.MLPComparison.linearPrediction` | direct (1) | `upper-only` (U=1) | — | `provably-untestable` (queries), `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [4ad0dc] | `OpenTheory.FeatureStep.preactivation` | direct (1) | `upper-only` (U=6) | — | `provably-untestable` (queries), `provably-untestable` (queries) |

## Top-Down Frontier Compression Summary

| Context | Mechanical Observable | Target Claim | True Ceiling | Inherited (Collapsed) | False Floor | Open Frontier |
|---|---|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | `LipschitzWith` | LipschitzWith 2 (OpenTheory.Generative.MeasureStabilityTr… | `da12b04f` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `a00e7b2c` | 33 | — | 0 |
| `ctx_coupled_stability_robustness` | `MeasureTheory.MeasurePreserving` | MeasureTheory.MeasurePreserving (⇑(OpenTheory.Generative.… | `4cc8c431` | 19 | — | 0 |
| `ctx_coupled_stability_robustness` | `MeasureTheory.MeasurePreserving` | MeasureTheory.MeasurePreserving OpenTheory.Generative.Mea… | `8a4fb433` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Assumptions.Setting.empRisk` | \|∫ (ω : α_5), ∫ (S : Fin n → α × β), ctx.setting.risk (c… | `9f9f517e` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Assumptions.Setting.empRisk` | \|∫ (ω : α_5), ∫ (S : Fin n → α × β), ctx.setting.risk (c… | `1a0f0046` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `15301d73` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `3603fda0` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `ad9fcec8` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `626b4f3e` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.datasetHammingCount` | \|ℓ (f f_2) x - ℓ (f g) x\| ≤ ↑(OpenTheory.Generative.Cou… | `31732f74` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxCELoss` | OpenTheory.Generative.CoupledStabilityAndRobustness.softm… | `a00e7b2c` | 33 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxCELoss` | 0 ≤ OpenTheory.Generative.CoupledStabilityAndRobustness.s… | `a00e7b2c` | 33 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | 1 / 2 < OpenTheory.Generative.CoupledStabilityAndRobustne… | `1e86b24a` | 0 | `a00e7b2c` | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | OpenTheory.Generative.CoupledStabilityAndRobustness.stric… | `a00e7b2c` | 33 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | OpenTheory.Generative.CoupledStabilityAndRobustness.stric… | `a00e7b2c` | 33 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.MetricLipschitzStable` | OpenTheory.Generative.MeasureStabilityTransfer.MetricLips… | `98bcf8dc` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.PureDPKernel` | OpenTheory.Generative.MeasureStabilityTransfer.PureDPKern… | `a00e7b2c` | 33 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn` | 0 ≤ OpenTheory.Generative.MeasureStabilityTransfer.clampe… | `a00e7b2c` | 33 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.MeasureStabilityTransfer.swapCoordMeasEquiv` | (OpenTheory.Generative.MeasureStabilityTransfer.swapCoord… | `a00e7b2c` | 33 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (OpenTheory.Generative.Meas… | `e07963ff` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (OpenTheory.Generativ… | `e07963ff` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower` | ∃ c, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (L_z : NNReal) (C wd : … | — | 0 | — | 1 |
| `ctx_coupled_stability_robustness` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Generative.M… | `a00e7b2c` | 33 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample α n), ∫ (θ :… | `18cd61e0` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample α n), ∫ (θ :… | `4375f7b8` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample α n), StatLe… | `27bbef68` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample α n), StatLe… | `395b8cae` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample α n), ∫ (θ :… | `7ef27a67` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample α n), ∫ (θ :… | `ab9370a9` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `b523d5d3`, `878b440d` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), ∫ (θ … | `7475d16f` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk P (fun g xy => (OpenThe… | `5df5fd46` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `805e0335` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk P (fun g xy => OpenTheo… | `49b8ed2b` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), ∫ (θ … | `d4cc171c` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `0f21be0f` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `bfd450d3` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `07df5f88` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `Continuous` | Continuous OpenTheory.Generative.DepthSeparationAndHierar… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `Continuous` | Continuous v_DeepReLUNet1D.eval | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `Continuous` | Continuous OpenTheory.Generative.DepthSeparationAndHierar… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `Continuous` | Continuous ((OpenTheory.Generative.DepthSeparationAndHier… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `Continuous` | Continuous fun x => v_DeepReLUNet1D.evalHidden k_2 hk x v… | `eba34f17` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `Continuous` | Continuous v_ShallowReLUNet.eval | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `Continuous` | Continuous (OpenTheory.Generative.DepthSeparationAndHiera… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `Monotone` | Monotone (OpenTheory.Generative.DepthSeparationAndHierarc… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hierTr… | `31fa8899` | 10 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoo… | `0d761a98` | 3 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `bbf160af` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | Fintype.card (OpenTheory.Generative.DepthSeparationAndHie… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | ∃ S', S'.card ≤ v_Finset.card + 1 ∧ OpenTheory.Generative… | `7496c5b2` | 4 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | OpenTheory.Generative.DepthSeparationAndHierarchy.HasBrea… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | ∃ S, S.card ≤ k ∧ OpenTheory.Generative.DepthSeparationAn… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | ∃ S, S.card + 1 ≤ (k_1 + 1) ^ (k + 1) ∧ OpenTheory.Genera… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | OpenTheory.Generative.DepthSeparationAndHierarchy.HasBrea… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | ∃ S, S.card + 1 ≤ (k_1 + 1) ^ (k_2 + 1) ∧ ∀ (r : Fin k_1)… | `eba34f17` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | OpenTheory.Generative.DepthSeparationAndHierarchy.HasBrea… | `7496c5b2` | 4 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | OpenTheory.Generative.DepthSeparationAndHierarchy.HasBrea… | `a53a6d32` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | OpenTheory.Generative.DepthSeparationAndHierarchy.HasBrea… | `96816bde` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | ∃ S, S.card ≤ 1 ∧ OpenTheory.Generative.DepthSeparationAn… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | OpenTheory.Generative.DepthSeparationAndHierarchy.HasBrea… | `fd6ebe87` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.IsSignTree` | OpenTheory.Generative.DepthSeparationAndHierarchy.witness… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.eval` | v_HierTreeSpec.eval f = v_HierTreeSpec.weightProd * ∏ i, … | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.evalReLU` | v_HierTreeSpec.evalReLU f = v_HierTreeSpec.eval f | `d4914d62` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightBlock` | (∀ (j : Fin (2 ^ k_1)), (v_HierTreeSpec.heightBlock k_1 h… | `fb12d338` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `488b7342` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | (∀ (j : Fin (2 ^ k_1)), (v_HierTreeSpec.heightNodePair k_… | `b208a647` | 2 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `bb5e2633` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | (v_HierTreeSpec.heightNodePair k_1 hh v_Fin).2.2 = 1 ∨ (v… | `b372a13e` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState` | v_HierTreeSpec.heightState k ⋯ f = f | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState` | v_HierTreeSpec.heightState k_1 hh (OpenTheory.Generative.… | `fb12d338` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState` | v_HierTreeSpec.heightState k_1 ⋯ f v_Fin = (v_HierTreeSpe… | `b208a647` | 2 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightState` | (OpenTheory.Generative.DepthSeparationAndHierarchy.HierTr… | `261a3da4` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.paramCount` | v_HierTreeSpec.paramCount = 2 ^ k | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.weightProd` | v_HierTreeSpec.weightProd = 1 ∨ v_HierTreeSpec.weightProd… | `31fa8899` | 10 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.IsAffineOn` | ¬(f r_1 < r ∧ r ≤ f r_2 ∧ f r_3 < r ∨ r ≤ f r_1 ∧ f r_2 <… | `aaf7191f` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.IsDegreeLtFullPoly` | OpenTheory.Generative.DepthSeparationAndHierarchy.IsDegre… | `0d761a98` | 3 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.IsDegreeLtFullPoly` | OpenTheory.Generative.DepthSeparationAndHierarchy.IsDegre… | `0d761a98` | 3 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.bpBucket` | OpenTheory.Generative.DepthSeparationAndHierarchy.bpBucke… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.bpBucket` | ¬(r ≤ r_2 ∧ r_2 < r_1) | `8cdda5e3` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | g k (OpenTheory.Generative.DepthSeparationAndHierarchy.co… | `8d71009a` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | (∑ x, g k (OpenTheory.Generative.DepthSeparationAndHierar… | `82273774` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | g k (OpenTheory.Generative.DepthSeparationAndHierarchy.co… | `1bfc86f5` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | 2 ^ (k - 1) - (v_Finset.card + 1) ≤ OpenTheory.Generative… | `1411b0fc` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | 2 ^ k ≤ 2 * OpenTheory.Generative.DepthSeparationAndHiera… | `7496c5b2` | 4 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | 2 ^ (k - 1) - (k_2 + 1) ^ (k_1 + 1) ≤ OpenTheory.Generati… | `84e75921` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassRate` | 1 / 4 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy… | `627d6857` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | OpenTheory.Generative.DepthSeparationAndHierarchy.evalArc… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | OpenTheory.Generative.DepthSeparationAndHierarchy.evalArc… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hierStaircaseTarget` | OpenTheory.Generative.DepthSeparationAndHierarchy.hierSta… | `31fa8899` | 10 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `edc2ef16` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `6695def2` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | 1 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy.hyp… | `8432d76e` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `4bc5ab6d` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | 0 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy.hyp… | `793f5815` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `47a61807` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | 1 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy.hyp… | `8432d76e` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.mirror` | OpenTheory.Generative.DepthSeparationAndHierarchy.mirror … | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.mirror` | OpenTheory.Generative.DepthSeparationAndHierarchy.mirror … | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.mirror` | OpenTheory.Generative.DepthSeparationAndHierarchy.mirror … | `979a2160` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.pm1` | OpenTheory.Generative.DepthSeparationAndHierarchy.pm1 u *… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.pm1` | (OpenTheory.Generative.DepthSeparationAndHierarchy.pm1 !u… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.pm1` | OpenTheory.Generative.DepthSeparationAndHierarchy.pm1 u =… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.reluXorGate` | OpenTheory.Generative.DepthSeparationAndHierarchy.reluXor… | `796bb37b` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoot… | `194794bf` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | 1 / 4 - ↑v_Finset.card / 2 ^ (k + 1) ≤ ∫ (x : ℝ) in Set.I… | `20d26fb6` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoot… | `979a2160` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoot… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoot… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoot… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.unifHypercube` | ∫ (x : OpenTheory.Generative.DepthSeparationAndHierarchy.… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.walshChar` | ∑ x, OpenTheory.Generative.DepthSeparationAndHierarchy.wa… | `1bc30d2e` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.walshChar` | OpenTheory.Generative.DepthSeparationAndHierarchy.walshCh… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.walshChar` | OpenTheory.Generative.DepthSeparationAndHierarchy.walshCh… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.walshChar` | OpenTheory.Generative.DepthSeparationAndHierarchy.walshCh… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Grammar.Arch.apply` | (OpenTheory.Grammar.Zoo.mlp 1 3 1).apply OpenTheory.Gener… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (OpenTheory.Generative.… | `627d6857` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (OpenTheory.Generative.… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (OpenTheory.Generative.… | `0d761a98` | 3 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.DeepResidualScalin… | `547910ae` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `StrictMono` | StrictMono (OpenTheory.Generative.DepthSeparationAndHiera… | `20e6db60` | 35 | — | 0 |
| `ctx_depth_hierarchy` | `TorchLean.Tensor.getScalar` | ((OpenTheory.Generative.DepthSeparationAndHierarchy.sawto… | `0d761a98` | 3 | — | 0 |
| `ctx_expanded_assumptions` | `Measurable` | ∃ f_pop g_task κ, (∀ (i : α), Measurable (f_pop i) ∧ Meas… | `6c23bfaf` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (κ x) | `ab661ea7` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Task.Deterministic` | S {d \| ∃ h ∈ v_Finset, (∀ (i : Fin n), h (d i).1 = (d i)… | `3103724b` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdaptContext.adaptEnnRisk` | ctx.adaptEnnRisk ctx.zeroDelta = OpenTheory.Generative.en… | `1fad750f` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdaptContext.adaptedModel` | ctx.adaptedModel ctx.zeroDelta = ctx.pretrainSetting.mode… | `56b7fa9a` | 12 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | ENNReal.ofReal ↑k ≤ (OpenTheory.Generative.ExpandedAssump… | `47591e95` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | ctx.minimaxRegret E_1 k ≤ ctx.minimaxRegret E k | `12572acf` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdvOnlineContext.seqRegret` | (OpenTheory.Generative.ExpandedAssumptionsTheory.realizab… | `56b7fa9a` | 12 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdvOnlineContext.worstCaseRegret` | (OpenTheory.Generative.ExpandedAssumptionsTheory.realizab… | `5a00cdbf` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubs… | `aa686132`, `e80d623f` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubs… | `737558b1` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubs… | `e5c82689` | 3 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ScaleContext.limitFilter` | Filter.Tendsto (OpenTheory.Generative.SequenceArchSeparat… | `e7034fff` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ennClassRisk` | Filter.Tendsto (OpenTheory.Generative.ScaleContext.const … | `56b7fa9a` | 12 | — | 0 |
| `ctx_expanded_assumptions` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel κ | `ab661ea7` | 0 | — | 0 |
| `ctx_feature_learning` | `Finsupp.prod` | (v_Finsupp.prod fun j e => OpenTheory.Generative.SparsePa… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Function.Injective` | Function.Injective fun r => OpenTheory.Generative.SparseP… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `HSMul.hSMul` | r • OpenTheory.Generative.SparseParityFeatureLearning.toL… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.Generative.ContinuousFeat… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.Generative.SparseParityFe… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.Generative.SparseParityFe… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun t => (OpenTheory.Generative.SparseParityF… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt OpenTheory.Generative.SparseParityFeatureLearn… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Inner.inner` | ∑ S ∈ v_Finset, inner ℝ v_EuclideanSpace (OpenTheory.Gene… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Inner.inner` | inner ℝ (OpenTheory.Generative.SparseParityFeatureLearnin… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Inner.inner` | ‖v_EuclideanSpace_1‖ ^ 2 - ∑ r, inner ℝ (↑(v_OrthonormalB… | `c0990859` | 0 | — | 0 |
| `ctx_feature_learning` | `Measurable` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| ∃ h ∈ … | `bd00e7ad` | 0 | — | 0 |
| `ctx_feature_learning` | `Measurable` | Measurable (OpenTheory.Generative.ContinuousFeatureLearni… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `MeasureTheory.Integrable` | ∫ (S : StatLean.StatisticalLearning.Sample α n), (1 / ↑n … | `c609b047` | 0 | — | 0 |
| `ctx_feature_learning` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun x => x ^ k) OpenTheory.Gene… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure OpenTheory.Generative.… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Nat.choose` | ∃ S, S.card = k_2 ∧ 1 - ↑k_1 / ↑(k.choose k_2) ≤ OpenTheo… | `2c4b9911` | 2 | — | 0 |
| `ctx_feature_learning` | `Nat.choose` | ∃ s, f ⟨k_2 - 1, ⋯⟩ ^ 2 * (1 - ↑k_1 / ↑(k.choose k_2)) ≤ … | `242ac7b7` | 0 | — | 0 |
| `ctx_feature_learning` | `Nat.choose` | 1 - ↑k_1 / ↑(k.choose k_2) ≤ (↑(k.choose k_2))⁻¹ * ∑ S ∈ … | `2c4b9911` | 2 | — | 0 |
| `ctx_feature_learning` | `Nat.decLe` | (∑ r, if 1 ≤ ↑r then f r ^ 2 else 0) ≤ OpenTheory.Generat… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Nat.fact_prime_two` | z = 0 ∨ z = 1 | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Norm.norm` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `f0d05380` | 0 | — | 0 |
| `ctx_feature_learning` | `Norm.norm` | ‖OpenTheory.Generative.SparseParityFeatureLearning.toL2 f… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Norm.norm` | ‖OpenTheory.Generative.SparseParityFeatureLearning.toL2 f… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.ActivationFunction.σ` | OpenTheory.Generative.ContinuousFeatureLearning.arctanAct… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.ActivationFunction.σ` | OpenTheory.Generative.SparseParityFeatureLearning.stairca… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Assumptions.Population.Uniform` | OpenTheory.Assumptions.Population.Uniform (OpenTheory.Gen… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta (OpenTheory.Generative.… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq` | r_1 < r_2 ∧ OpenTheory.FeatureLearningAdvantage.biasSq r_… | `2a0d2cdc` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq` | r_3 ^ 2 * r_4 ^ 2 * r_2 * (2 * r + r_2 + 2 * r_3) / ((r +… | `e6aac4bd` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq` | OpenTheory.FeatureLearningAdvantage.biasSq r_1 r_2 r_3 < … | `0bd3d9d3` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.biasSq` | OpenTheory.FeatureLearningAdvantage.biasSq r r_2 r_3 - Op… | `26a9125b` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.minRidgeObj` | OpenTheory.FeatureLearningAdvantage.minRidgeObj r_1 r_2 r… | `0bd3d9d3` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.minRidgeObj` | OpenTheory.FeatureLearningAdvantage.minRidgeObj r r_2 r_3… | `26a9125b` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE r_1 … | `b30b503b`, `39f12644` | 1 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE r_1 … | `1404430a` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE r r_… | `26a9125b` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.inputEnergy` | OpenTheory.FeatureStep.inputEnergy (OpenTheory.Generative… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.inputEnergy` | OpenTheory.FeatureStep.preactivation v_TwoLayerNet f v_Fi… | `032709fc` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `bf740ebb` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `17bf729f` | 3 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `4beec51b` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Genera… | `f7a7bff4` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.Generati… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.Generati… | `3b9b2f0f` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | g v_Fin * (OpenTheory.FeatureStep.preactivation (OpenTheo… | `fa375557` | 1 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.IsIsotropicPop` | OpenTheory.Generative.ContinuousFeatureLearning.IsIsotrop… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | Filter.Tendsto (fun m => r / √↑m) Filter.atTop (nhds 0) | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | OpenTheory.Generative.ContinuousFeatureLearning.cosSim (f… | `489a4379` | 10 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | OpenTheory.Generative.ContinuousFeatureLearning.cosSim f … | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | (StatLean.StatisticalLearning.sampleLaw P n) {S \| ¬(1 - … | `a8483494` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.iid_cross_term_integral_zero` | ∫ (S : StatLean.StatisticalLearning.Sample α n), f (S v_F… | `e860e26a` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.symmIsotropicCube` | ∫ (x : Fin k → ℝ), x v_Fin ∂OpenTheory.Generative.Continu… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.symmUnitInterval` | ∫ (x : ℝ), x ∂OpenTheory.Generative.ContinuousFeatureLear… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.symmUnitInterval` | ∫ (x : ℝ), x ^ k ∂OpenTheory.Generative.ContinuousFeature… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | \|OpenTheory.Generative.ContinuousFeatureLearning.vecDot … | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | ∫ (x : Fin n → ℝ), (f (OpenTheory.Generative.ContinuousFe… | `df97c182` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | OpenTheory.Generative.ContinuousFeatureLearning.vecDot f … | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | OpenTheory.Generative.ContinuousFeatureLearning.vecDot f … | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | OpenTheory.Generative.ContinuousFeatureLearning.vecDot (f… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | r / 2 ≤ OpenTheory.Generative.ContinuousFeatureLearning.v… | `78ccc4fd` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | OpenTheory.Generative.ContinuousFeatureLearning.vecDot f … | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | ∫ (x : Fin n → ℝ), (r_1 * OpenTheory.Generative.Continuou… | `8826bdff` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | ∫ (x : Fin n → ℝ), (r + OpenTheory.Generative.ContinuousF… | `4934cdac` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNorm` | 0 ≤ OpenTheory.Generative.ContinuousFeatureLearning.vecNo… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNorm` | OpenTheory.Generative.ContinuousFeatureLearning.vecNorm f… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNorm` | (OpenTheory.Generative.ContinuousFeatureLearning.vecNorm … | `489a4379` | 10 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | (OpenTheory.Generative.ContinuousFeatureLearning.vecNormS… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | 0 ≤ OpenTheory.Generative.ContinuousFeatureLearning.vecNo… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq… | `d0510e4c` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | (StatLean.StatisticalLearning.sampleLaw P n) {S \| r_2 ^ … | `0ab8a638` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | ∫ (S : StatLean.StatisticalLearning.Sample ((Fin k → ℝ) ×… | `3473c516` | 1 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | (1 - ↑k / ↑n ≤ 1 / ↑n * ∑ j, OpenTheory.Generative.Contin… | `adb5234d` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity` | ∃ C_w C_T C_n p_w, 0 < C_w ∧ 0 < C_T ∧ 0 < C_n ∧ ∀ (d k :… | — | 0 | — | 1 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.bitToSign` | OpenTheory.Generative.SparseParityFeatureLearning.bitToSi… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.bitToSign` | f z = (f 0 + f 1) / 2 + (f 0 - f 1) / 2 * OpenTheory.Gene… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.bitToSign` | OpenTheory.Generative.SparseParityFeatureLearning.bitToSi… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.bitToSign` | OpenTheory.Generative.SparseParityFeatureLearning.bitToSi… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.bitToSign` | OpenTheory.Generative.SparseParityFeatureLearning.bitToSi… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.bitToSign` | \|OpenTheory.Generative.SparseParityFeatureLearning.bitTo… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.bitToSign` | OpenTheory.Generative.SparseParityFeatureLearning.bitToSi… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.bitToSign` | OpenTheory.Generative.SparseParityFeatureLearning.bitToSi… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.card_boolCube` | Fintype.card (Fin k → ZMod 2) = 2 ^ k | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `7d6f4d6f` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `25d5de6b` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `ca636c01` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | OpenTheory.Generative.SparseParityFeatureLearning.cubeExp… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | ∃ S, S.card = k_2 ∧ ∀ (t : Fin k_1), \|OpenTheory.Generat… | `9f6ce646` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `0ec23f5a` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | OpenTheory.Generative.SparseParityFeatureLearning.cubeExp… | `6781b678` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | 0 ≤ OpenTheory.Generative.SparseParityFeatureLearning.cub… | `1113a39e` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `0ec23f5a` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.embedBool` | \|OpenTheory.Generative.SparseParityFeatureLearning.embed… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.embedBool` | OpenTheory.Generative.SparseParityFeatureLearning.embedBo… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.embedBool` | ∑ j, OpenTheory.Generative.SparseParityFeatureLearning.su… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.empGradStepCoord` | OpenTheory.Generative.SparseParityFeatureLearning.empGrad… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.empGradStepCoord` | OpenTheory.Generative.SparseParityFeatureLearning.empGrad… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.exp_neg_mul_le_inv_pow` | Real.exp (-(↑k * r)) ≤ ((1 + r) ^ k)⁻¹ | `1ec22664` | 9 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.learnedW1` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `62ca6878` | 1 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.learnedW2` | OpenTheory.Generative.SparseParityFeatureLearning.learned… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.learnedWeightsAfter` | OpenTheory.Generative.SparseParityFeatureLearning.learned… | `255dc473` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.learnedWeightsAfter` | OpenTheory.Generative.SparseParityFeatureLearning.learned… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.oddSupport` | (OpenTheory.Generative.SparseParityFeatureLearning.oddSup… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | 0 ≤ OpenTheory.Generative.SparseParityFeatureLearning.pop… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | OpenTheory.Generative.SparseParityFeatureLearning.popMSE … | `e08512f0` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | 1 ≤ OpenTheory.Generative.SparseParityFeatureLearning.pop… | `0ec23f5a` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | OpenTheory.Generative.SparseParityFeatureLearning.popMSE … | `7d6f4d6f` | 0 | `cd732a18` | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | 1 ≤ OpenTheory.Generative.SparseParityFeatureLearning.pop… | `ed9599fa` | 0 | `cd732a18` | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popZeroOneRisk` | OpenTheory.Generative.SparseParityFeatureLearning.popZero… | `d40b378c` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.prefixFinset` | v_Fin ∈ OpenTheory.Generative.SparseParityFeatureLearning… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.prefixFinset` | OpenTheory.Generative.SparseParityFeatureLearning.prefixF… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.prefixFinset` | (OpenTheory.Generative.SparseParityFeatureLearning.prefix… | `aece4ee4` | 1 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.prefixFinset` | v_Embedding v_Fin ∉ OpenTheory.Generative.SparseParityFea… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.prefixFinset` | OpenTheory.Generative.SparseParityFeatureLearning.prefixF… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.prefixFinset` | OpenTheory.Generative.SparseParityFeatureLearning.prefixF… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.rawOneStepW1` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `970e1945` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.rawOneStepW1` | OpenTheory.Generative.SparseParityFeatureLearning.rawOneS… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.replaceW2` | OpenTheory.Generative.SparseParityFeatureLearning.replace… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | (OpenTheory.Generative.SparseParityFeatureLearning.stairc… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | 1 - r_5 ≤ (StatLean.StatisticalLearning.sampleLaw (OpenTh… | `152d43c8` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | 1 - r_3 ≤ (StatLean.StatisticalLearning.sampleLaw (OpenTh… | `f57284d8` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget` | (OpenTheory.Generative.SparseParityFeatureLearning.traine… | `e08512f0` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget` | \|OpenTheory.Generative.SparseParityFeatureLearning.stair… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget` | 1 ≤ \|OpenTheory.Generative.SparseParityFeatureLearning.s… | `e04acec6` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.toL2` | ∑ i ∈ v_Finset, OpenTheory.Generative.SparseParityFeature… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.toL2` | OpenTheory.Generative.SparseParityFeatureLearning.toL2 f … | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.unifCube` | 1 - r ≤ (StatLean.StatisticalLearning.sampleLaw (OpenTheo… | `cc2bcb31` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.unifCube` | ∫ (x : Fin k → ZMod 2), f x ∂OpenTheory.Generative.Sparse… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | OpenTheory.Generative.SparseParityFeatureLearning.walshCh… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | ∑ x, OpenTheory.Generative.SparseParityFeatureLearning.wa… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | OpenTheory.Generative.SparseParityFeatureLearning.walshCh… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | OpenTheory.Generative.SparseParityFeatureLearning.walshCh… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | OpenTheory.Generative.SparseParityFeatureLearning.walshCh… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | \|OpenTheory.Generative.SparseParityFeatureLearning.walsh… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | OpenTheory.Generative.SparseParityFeatureLearning.walshCh… | `fbfbff6e` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | ∫ (x : Fin k → ZMod 2), OpenTheory.Generative.SparseParit… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | OpenTheory.Generative.SparseParityFeatureLearning.walshCh… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.HilbertSchmidt.hs` | Filter.Tendsto (fun n => ∫⁻ (x : EuclideanSpace ℝ (Fin k_… | `a6dc419a` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.MLPComparison.kernel` | OpenTheory.MLPComparison.kernel v_TwoLayerNet f < OpenThe… | `4cc3ac9c` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.MLPEndpoint.endpoint` | ∑ w, g w * (OpenTheory.MLPEndpoint.endpoint v_TwoLayerNet… | `34fa8605` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Ridge.objective` | OpenTheory.Ridge.objective (OpenTheory.MLPEndpoint.design… | `405013ac` | 7 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD` | ∃ C α_exp, 0 < C ∧ ∀ (P_X : MeasureTheory.Measure (Fin n … | — | 0 | — | 1 |
| `ctx_feature_learning` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2F… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.TwoLayerNet.W₁` | (OpenTheory.Generative.ContinuousFeatureLearning.afterBat… | `1f48401e` | 2 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.TwoLayerNet.forward` | (OpenTheory.Generative.SparseParityFeatureLearning.replac… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.TwoLayerNet.forward` | (OpenTheory.Generative.SparseParityFeatureLearning.learne… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.TwoLayerNet.forward` | (OpenTheory.Generative.SparseParityFeatureLearning.probeN… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.TwoLayerNet.forward` | (OpenTheory.Generative.SparseParityFeatureLearning.traine… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix - v_Matrix * v_Matrix_2)… | `77395fd5` | 2 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix - v_Matrix * v_Matrix_1)… | `a92a45fb` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix_1 - v_Matrix_1 * v_Matri… | `5ecd5fc0` | 1 | — | 0 |
| `ctx_feature_learning` | `Real.cos` | (Real.cos (Real.pi / 2 * ∑ j ∈ v_Finset, OpenTheory.Gener… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Real.cos` | Real.cos (r + Real.pi / 2 * OpenTheory.Generative.SparseP… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Real.sin` | Real.sin (r + Real.pi / 2 * OpenTheory.Generative.SparseP… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `Singleton.singleton` | (OpenTheory.Generative.SparseParityFeatureLearning.unifCu… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `deriv` | \|deriv OpenTheory.Generative.ContinuousFeatureLearning.a… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `deriv` | deriv OpenTheory.Generative.SparseParityFeatureLearning.s… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `deriv` | deriv OpenTheory.Generative.SparseParityFeatureLearning.s… | `cd732a18` | 64 | — | 0 |
| `ctx_feature_learning` | `deriv` | deriv OpenTheory.Generative.ContinuousFeatureLearning.arc… | `cd732a18` | 64 | — | 0 |
| `ctx_full` | `pred:ContinuousXY` | ContinuousXY(f) | `a18fbda5` | 1 | — | 1 |
| `ctx_full` | `pred:ContinuousXZ` | ContinuousXZ(compXYZ(g, f)) | `8c7c8da0`, `51d70fa3` | 1 | — | 0 |
| `ctx_full` | `pred:CostLeXY` | CostLeXY(f, B₁) | — | 0 | — | 1 |
| `ctx_full` | `pred:CostLeXZ` | CostLeXZ(compXYZ(g, f), natAdd(B₂, B₁)) | `a0f21506` | 0 | `cc0f4b18`, `9247e638` | 0 |
| `ctx_full` | `pred:LipschitzXY` | LipschitzXY(L₁, f) | — | 0 | `4fe1cf11` | 0 |
| `ctx_full` | `pred:LipschitzXZ` | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `0779b2b5` | 0 | `8b6ac5ac`, `a18fbda5` | 0 |
| `ctx_full` | `pred:MeasurableXY` | MeasurableXY(f) | `4fe1cf11` | 3 | — | 0 |
| `ctx_full` | `pred:MeasurableXZ` | MeasurableXZ(compXYZ(g, f)) | `2e0078b9` | 3 | — | 0 |
| `ctx_full` | `pred:ProbLeX` | ProbLeX(unionX(E₁, E₂), ennrealAdd(δ₁, δ₂)) | `625c5315` | 0 | `789d36dc`, `3a7fd217` | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `94d781da` | 0 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv ctx.dataLaw (ctx.marginalGen x) ≤… | `40d3d26f` | 0 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `4e8de569` | 0 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv ctx.dataLaw (ctx.marginalGen x) ≤… | `44a3cbf5` | 2 | — | 0 |
| `ctx_generative_dro` | `Measurable` | ∃ f_pop g_task κ, (∀ (g : α), Measurable (f_pop g) ∧ Meas… | `8351ffdb` | 0 | — | 0 |
| `ctx_generative_dro` | `Measurable` | ∃ z_map dec_map, Measurable z_map ∧ MeasureTheory.Measure… | `653a62e9` | 0 | — | 0 |
| `ctx_generative_dro` | `Measurable` | ∃ enc_map, ∀ (φ : α_3), Measurable (Function.uncurry (enc… | `d1aaaa83` | 3 | — | 0 |
| `ctx_generative_dro` | `Measurable` | ∃ f_data f_gen, Measurable f_data ∧ MeasureTheory.Measure… | `5ad426da` | 0 | — | 0 |
| `ctx_generative_dro` | `MeasureTheory.IsProbabilityMeasure` | (∀ (g : Fin k), MeasureTheory.IsProbabilityMeasure ((Open… | `fba68f04` | 0 | `7fba9393` | 0 |
| `ctx_generative_dro` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (ctx.marginalGen x) | `a240914d` | 2 | — | 0 |
| `ctx_generative_dro` | `MeasureTheory.Measure.map` | MeasureTheory.Measure.map Prod.fst (OpenTheory.Generative… | `a58f626b` | 24 | — | 0 |
| `ctx_generative_dro` | `MeasureTheory.Measure.map` | MeasureTheory.Measure.map Prod.fst (OpenTheory.Generative… | `ff7e6805` | 1 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.discreteELBO` | OpenTheory.Generative.GenerativeModelingTheory.discreteEL… | `e952a53e` | 1 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.discreteExpectedLogLik` | OpenTheory.Generative.GenerativeModelingTheory.discreteEx… | `6c042c7f` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.encoderProb` | ∑ z, OpenTheory.Generative.GenerativeModelingTheory.encod… | `ff7e6805` | 1 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | ENNReal.ofReal (1 - r_1) ≤ (OpenTheory.Generative.Generat… | `791a8515` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | (∀ (w : α → ℝ), OpenTheory.Generative.GenerativeModelingT… | `c1abfe45` | 4 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | (OpenTheory.Generative.GenerativeModelingTheory.multiGrou… | `92b5c131` | 1 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.marginalGenProb` | OpenTheory.Generative.GenerativeModelingTheory.marginalGe… | `a240914d` | 2 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.mixtureEnnRisk` | ⨆ w, ⨆ (_ : OpenTheory.Generative.GenerativeModelingTheor… | `c1abfe45` | 4 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | OpenTheory.Generative.GenerativeModelingTheory.uniformAvg… | `c1abfe45` | 4 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk` | (OpenTheory.Generative.GenerativeModelingTheory.multiGrou… | `90b1ae84` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.MultiDistContext.groupEnnRisk` | ctx.groupEnnRisk x y ≤ ctx.worstGroupEnnRisk y | `a58f626b` | 24 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.MultiDistContext.worstGroupEnnRisk` | (OpenTheory.Generative.MultiDistContext.ofSetting s).wors… | `a58f626b` | 24 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist ctx.toMetric.toMeas.dataLa… | `07bb1ce9` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist ctx.dataLaw (ctx.genLaw x)… | `bbf36c7a` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 ctx.toMeas.dataLaw (c… | `56925b45` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 ctx.toMeas.dataLaw (c… | `a919c830` | 0 | — | 0 |
| `ctx_generative_dro` | `Singleton.singleton` | (OpenTheory.Generative.GenerativeModelingTheory.jointEnc … | `ba51f089` | 0 | — | 0 |
| `ctx_generative_dro` | `Singleton.singleton` | (OpenTheory.Generative.GenerativeModelingTheory.jointGen … | `bcd82318` | 3 | — | 0 |
| `ctx_info_theory` | `AntitoneOn` | AntitoneOn (OpenTheory.BinomialTail.binomCdf k k_1) (Set.… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `Finset.filter` | ↑{idx \| OpenTheory.BinomialTail.binomCdf k_1 (OpenTheory… | `4a0897b1` | 0 | — | 0 |
| `ctx_info_theory` | `Finset.filter` | ∑ A with A.card ≤ k_1, r ^ A.card * (1 - r) ^ (k - A.card… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `Finset.filter` | {seed \| OpenTheory.DesignSampling.derive seed ∈ v_Finset… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `Finset.filter` | {v \| OpenTheory.DesignSampling.deriveIndex v = v_Fin}.ca… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `07793ebc` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv μ μ_1 = ENNReal.ofReal (∑ x, (μ {… | `5b87301c` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | ENNReal.ofReal (r / 2) * (1 - ENNReal.ofReal √((Informati… | `a4462377` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `dc2f83b8` | 22 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | 1 - √((InformationTheory.klDiv μ μ_1).toReal / 2) ≤ μ.rea… | `aa9fd876` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (MeasureTheory.Measure.map f s.po… | `c6c28bf0` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (MeasureTheory.Measure.map f μ) (… | `894919b7` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (μ.bind ⇑κ) (μ_1.bind ⇑κ_1) ≤ Inf… | `84ffbbb0` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (s.population.bind ⇑κ) (s_1.popul… | `c699d87b` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv μ μ = 0 | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (μ.bind ⇑κ) (μ_1.bind ⇑κ) ≤ Infor… | `e789253e` | 1 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | ENNReal.ofReal (r / 2) * (1 - ENNReal.ofReal √((Informati… | `3f07c32f` | 0 | — | 0 |
| `ctx_info_theory` | `Inner.inner` | ∫ (x_5 : α), inner ℝ x x_5 * inner ℝ y x_5 ∂ProbabilityTh… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `Measurable` | MeasurableSet {z \| ℓ x z = 1} | `bdb0e261` | 4 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun x_8 => ‖v_LinearMap x_8‖ ^ … | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun x_5 => (1 + ‖x_5‖) ^ k) (Pr… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun x_5 => ‖x_5‖ ^ k) (Probabil… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun x_5 => inner ℝ x x_5 * inne… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure P | `af67492f` | 0 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.etvDist` | MeasureTheory.etvDist μ μ_1 ≤ 2 * OpenTheory.Probability.… | `d44b8c6e`, `7db4c81b` | 6 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | MeasureTheory.tvDist μ μ = 0 | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | 0 ≤ MeasureTheory.tvDist μ μ_1 | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | MeasureTheory.tvDist s.population s_1.population = ∫ (x :… | `3788211a` | 2 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | MeasureTheory.tvDist μ μ_2 ≤ MeasureTheory.tvDist μ μ_1 +… | `4c961cd0` | 8 | — | 0 |
| `ctx_info_theory` | `Norm.norm` | ∫ (x_5 : α), ‖v_LinearMap x_5‖ ^ 2 ∂ProbabilityTheory.std… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Assumptions.Task.Deterministic` | S {d \| ∃ h ∈ v_Finset, (∀ (i : Fin n), h (d i).1 = (d i)… | `3cd85e0e` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf 0 k r = 1 | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| OpenTh… | `1fc72fd9` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | 0 ≤ OpenTheory.BinomialTail.binomCdf k k_1 r | `c0b5a88f` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf k k_1 (↑k_2 / ↑k_3) = ↑(… | `b49ccf61` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf k k_1 r ≤ OpenTheory.Bin… | `b997b941` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | v_Sample ∈ {s \| OpenTheory.BinomialTail.binomCdf n (Open… | `ccd73887` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| OpenTh… | `82d70c19` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | v_Sample ∈ {s \| OpenTheory.BinomialTail.binomCdf n (Open… | `72cb43c7` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf k k_1 r = Polynomial.eva… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.count` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| OpenTh… | `b8ed0982` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.count` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| OpenTh… | `82d70c19` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.count` | OpenTheory.BinomialTail.count E v_Sample ≤ n | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.count` | {s \| OpenTheory.BinomialTail.count E s ≤ k} = ⋃ A ∈ {A \… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.cylinder` | (StatLean.StatisticalLearning.sampleLaw μ n).real (OpenTh… | `82d70c19` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.cylinder` | v_Sample ∈ OpenTheory.BinomialTail.cylinder E v_Finset ↔ … | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.measureReal_mem_Icc` | μ.real E ∈ Set.Icc 0 1 | `bfef2045` | 34 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.numErrors` | ↑(OpenTheory.BinomialTail.numErrors ℓ v_Sample x) = ↑n * … | `71926132` | 4 | — | 0 |
| `ctx_info_theory` | `OpenTheory.BinomialTail.tailNumerator` | OpenTheory.BinomialTail.tailNumerator k k_1 k_2 k_3 = ∑ i… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.bad` | OpenTheory.DesignSampling.bad f r ⊆ {seed \| OpenTheory.B… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f ∈ Set.Icc 0 1 | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f = (OpenTheory.Design… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.poolRate` | (OpenTheory.DesignSampling.poolRate fun j => ¬f j) = 1 - … | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (⋃ j, OpenTheory.Desig… | `10a05080` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac {s \| OpenTheory.Desig… | `2d0d8399` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (OpenTheory.DesignSamp… | `4a0897b1` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (E ∪ E_1) ≤ OpenTheory… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac {s \| OpenTheory.Desig… | `8be1af8b` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.uniformPool` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Desig… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.DesignSampling.uniformPool` | (OpenTheory.DesignSampling.uniformPool k).real {j \| f j}… | `76c7ea66` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.IsCoupling` | OpenTheory.Probability.IsCoupling μ_1 μ (MeasureTheory.Me… | `eb5978de` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.IsCoupling` | OpenTheory.Probability.IsCoupling μ μ (MeasureTheory.Meas… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.IsCoupling` | OpenTheory.Probability.IsCoupling μ μ_1 (μ.prod μ_1) | `dc2f83b8` | 22 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.IsCoupling` | ∃ γ, OpenTheory.Probability.IsCoupling μ μ_1 γ ∧ ∀ (g : α… | `dc2f83b8` | 22 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist μ μ_1).toReal = ∑ z, ((μ {… | `dc2f83b8` | 22 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal \|(μ E).toReal - (μ_1 E).toReal\| ≤ OpenTh… | `a5d6bdda` | 5 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ = 0 | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 2 * (OpenTheory.Probability.tvDist μ μ_1).toReal ^ 2 ≤ (I… | `3d5ca786` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 2 * (OpenTheory.Probability.tvDist μ μ_1).toReal = Measur… | `dc2f83b8` | 22 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | \|(μ E).toReal - (μ_1 E).toReal\| ≤ (OpenTheory.Probabili… | `58663d56` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist μ μ_1).toReal ≤ √((Informa… | `3d5ca786` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 ≤ ENNReal.ofReal √((I… | `3d5ca786` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_2 ≤ OpenTheory.Probabil… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 ≤ max (μ Set.univ) (μ… | `d44b8c6e`, `7db4c81b` | 6 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 1 - (OpenTheory.Probability.tvDist μ μ_1).toReal ≤ μ.real… | `31e1ba94` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 2 * OpenTheory.Probability.tvDist μ μ_1 ≤ MeasureTheory.e… | `5438d6cf`, `516c3c00` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (r / 2) * (1 - OpenTheory.Probability.tvDi… | `55624bb4` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (μ.bind ⇑κ) (μ_1.bind ⇑κ) ≤… | `7e55b6cc` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (MeasureTheory.Measure.map … | `d4c42928` | 13 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 = OpenTheory.Probabil… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\| ≤ r * (OpenTh… | `4415db36`, `934f4d5e` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (2 * (OpenTheory.Probability.tvDist μ μ_1)… | `dc2f83b8` | 22 | `47d22745`, `bfef2045` | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 ≤ 1 | `dc2f83b8` | 22 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (r / 2) * (1 - OpenTheory.Probability.tvDi… | `6de9ff43` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\| ≤ (OpenTheory… | `ca2a9787` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist (StatLean.StatisticalLearn… | `dc2f83b8` | 22 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 ≠ ⊤ | `d44b8c6e`, `7db4c81b` | 6 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | e * (1 - OpenTheory.Probability.tvDist μ μ_1) ≤ ∫⁻ (ω : α… | `2df2514e` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ μ_1 = 0 ↔ μ = μ_1 | `d44b8c6e`, `7db4c81b` | 6 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | 1 - OpenTheory.Probability.tvDist μ μ_1 ≤ μ E + μ_1 Eᶜ | `31e1ba94` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ_1 ≤ OpenTheory.Pr… | `812975f1` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ = 0 | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ_1 = OpenTheory.Pr… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `a72d1527` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `a95a148a` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ_1 ≤ e * OpenTheor… | `46b5d5e2` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\| ≤ ↑c * (OpenT… | `305b7388` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `8cc1a14b` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `e3b45a70` | 4 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | ENNReal.ofReal \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\… | `91fd00f9`, `0e5f49b8` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 μ μ_1 ≤ ∫⁻ (p : α × α… | `eb5978de` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2` | OpenTheory.Probability.wasserstein2 μ μ_1 = OpenTheory.Pr… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2` | OpenTheory.Probability.wasserstein2 μ μ = 0 | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2Sq` | OpenTheory.Probability.wasserstein2Sq μ μ = 0 | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2Sq` | OpenTheory.Probability.wasserstein2Sq μ μ_1 ≤ e ^ 2 * Ope… | `46b5d5e2` | 0 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2Sq` | OpenTheory.Probability.wasserstein2Sq μ μ_1 ≤ ∫⁻ (p : α ×… | `eb5978de` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein2Sq` | OpenTheory.Probability.wasserstein2Sq μ μ_1 = OpenTheory.… | `ddf1aff1` | 61 | — | 0 |
| `ctx_info_theory` | `Set.indicator` | ℓ x = {z \| ℓ x z = 1}.indicator 1 | `71926132` | 4 | — | 0 |
| `ctx_info_theory` | `Singleton.singleton` | ∃ γ, (∀ (z z' : α), 0 ≤ γ z z') ∧ (∀ (z : α), ∑ z', γ z z… | `dc2f83b8` | 22 | — | 0 |
| `ctx_info_theory` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| StatLe… | `22c53ef2` | 0 | — | 0 |
| `ctx_info_theory` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk μ ℓ x = μ.real {z \| ℓ … | `ff2b3189` | 3 | — | 0 |
| `ctx_info_theory` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `da3674d9` | 0 | — | 0 |
| `ctx_info_theory` | `bernsteinPolynomial` | Polynomial.derivative (∑ ν ∈ Finset.range (k_1 + 1), bern… | `ddf1aff1` | 61 | — | 0 |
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
| `ctx_l3_contexts` | `Continuous` | Continuous ((OpenTheory.Grammar.Properties.deepReluMlp k … | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous ((OpenTheory.Grammar.Zoo.residualMlp k k_1).ap… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous (f x) ∧ ∃ s, ∀ (x_1 : TorchLean.Tensor ℝ [k]),… | `e95af2a7` | 0 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous (f x) ∧ ∃ s, ∀ (x_1 : TorchLean.Tensor ℝ [k_1]… | `e2120546` | 0 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous ((OpenTheory.Grammar.Zoo.mlp k k_1 k_2).apply … | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous (f x) ∧ ∃ s, ∀ (x_1 : TorchLean.Tensor ℝ [k]),… | `faf85a73` | 0 | — | 0 |
| `ctx_l3_contexts` | `Continuous` | Continuous ((OpenTheory.Grammar.Properties.deepReluMlpHea… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `HSMul.hSMul` | f x (r • v_Tensor) = r • f x v_Tensor | `9e002029`, `75fd658c`, `1b79d9a3` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ f_pop g_task κ₁ κ₂, Measurable f_pop ∧ MeasureTheory.Me… | `0bdc4087` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure ((∫⁻ (z : α × β), f z … | `c9b98d5c` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure ctx.swap.coupledDatase… | `2787662a` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure S | `ceb2a198`, `c9b98d5c`, `1f1147a8` | 0 | `998a6efd` | 0 |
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
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ArchitectureExactly` | OpenTheory.Assumptions.Architecture.ArchitectureExactly v… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.ArchitectureExactlyPack` | OpenTheory.Assumptions.Architecture.ArchitectureExactlyPa… | `998a6efd` | 54 | — | 0 |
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
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.TorchMLP` | OpenTheory.Assumptions.Architecture.TorchMLP f ↔ OpenTheo… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesActivation` | OpenTheory.Assumptions.Architecture.UsesActivation v_Kind… | `a00dc0ca` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesActivationPack` | OpenTheory.Assumptions.Architecture.UsesActivationPack v_… | `a2c8900e` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesAttention` | ¬OpenTheory.Assumptions.Architecture.UsesAttention (OpenT… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesAttention` | OpenTheory.Assumptions.Architecture.UsesAttention (OpenTh… | `f764b17f` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesAttention` | OpenTheory.Assumptions.Architecture.UsesAttention v_Arch f | `eacaf15d`, `261281ba` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.UsesAttentionPack` | OpenTheory.Assumptions.Architecture.UsesAttentionPack v_A… | `928819ed`, `199fd40c` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Architecture.WidthLE` | OpenTheory.Assumptions.Architecture.WidthLE (max k (max k… | `79cbc8f0` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Setting.law` | ctx.left.law = ctx.right.law | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.InBox` | (∃ x, OpenTheory.Exact.InBox v_Box x) ∧ ∀ (x : TorchLean.… | `6f63a507` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.InBox` | OpenTheory.Exact.InBox (OpenTheory.OnRegion.ball v_List v… | `b5f3b694` | 1 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.Net.eval` | (OpenTheory.Exact.reluMLP k [k_1] k_2).eval ((v_LinearPar… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.CoupledContext.swap` | ctx.swap.swap = ctx | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.PairedContext.left` | (OpenTheory.Generative.PairedContext.ofSettingWithAlgorit… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.PairedContext.right` | (OpenTheory.Generative.PairedContext.ofSettingWithAlgorit… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.SaddleContext.maximinVal` | ctx.maximinVal ≤ ctx.minimaxVal | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.StreamContext.cumLoss` | ctx.cumLoss f k ≤ ↑(Nat.log 2 v_Finset.card) ∧ ctx.regret… | `b748aae3` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.StreamContext.regret` | ctx.regret f k x = 0 | `3c80a205` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.apply` | (OpenTheory.Grammar.Properties.deepReluMlp k k_1).apply (… | `300a22a5` | 1 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.apply` | (OpenTheory.Grammar.Properties.deepReluMlpHead k k_1 k_2)… | `f24b2c4e` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.apply` | (OpenTheory.Grammar.Properties.reluLayer k).apply (OpenTh… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (NN.GraphSpec.Models.ml… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine (f ∘ g) | `9dd78bbf` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine v_MLP.res… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine (Spec.lin… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine id | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ⇑v_Affine… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ⇑v_Linear… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine Activatio… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine v_MLP.for… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine fun x => … | `9dd78bbf` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous (Sp… | `dd4b9c60` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous v_M… | `7be2a7b1` | 1 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ⇑v_… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous fun… | `21efc118` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `effc1ea3` | 0 | `564a29af`, `ff7747fb` | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous (f … | `21efc118` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous id | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `5138a956` | 1 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `7fedef9c` | 3 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `bfbe5c85` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous Act… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `bfbe5c85` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous v_M… | `8f07a478` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.affineMapAdd` | (OpenTheory.Grammar.Properties.affineMapAdd v_AffineMap v… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.linearAffineMap` | (OpenTheory.Grammar.Properties.linearAffineMap v_LinearSp… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.matVecMulLinearMap` | (OpenTheory.Grammar.Properties.matVecMulLinearMap v_Tenso… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Zoo.torchMlpParams` | OpenTheory.Grammar.Zoo.torchMlpParams (OpenTheory.Assumpt… | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Predicts` | OpenTheory.Predicts (v_Net.eval v_Params v_Tensor) v_Fin | `0ea6f8c4` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Predicts` | OpenTheory.Predicts v_Tensor v_Fin | `92298b22` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Sound` | OpenTheory.Sound (MeasureTheory.Measure.dirac ()) (fun x … | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Sound` | OpenTheory.Sound (MeasureTheory.Measure.dirac ()) (fun x … | `998a6efd` | 54 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Torch.MLP.forward` | { first := { weights := r • v_MLP.first.weights, bias := … | `447248b1` | 0 | — | 0 |
| `ctx_l3_contexts` | `Spec.matVecMulSpec` | Spec.matVecMulSpec (r • v_Tensor) v_Tensor_1 = r • Spec.m… | `998a6efd` | 54 | — | 0 |
| `ctx_setting_bridge_near` | `AnalyticOnNhd` | (∃ g₁, (∀ (i : Fin k), g₁ (f i) = 0) ∧ ¬AnalyticOnNhd ℝ g… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `Bool.and` | v_Prop ∧ v_Prop_1 | `ff38c5ef` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Bool.true` | v_Prop_1 | `0d07330d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Continuous` | ∃ g₁, Continuous g₁ ∧ (∀ (i : Fin k), g₁ (f i) = 0) ∧ ¬Op… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `Continuous` | ∃ g, ∃ (hg : Measurable g), ¬Continuous g ∧ ∀ (n : ℕ) (φ … | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `Finite` | Fintype.card α ≤ k ∧ Finite α ∧ Countable α | `feb3aec9` | 0 | `1390a7e6` | 0 |
| `ctx_setting_bridge_near` | `Function.update` | (StatLean.StatisticalLearning.sampleLaw μ n) {S \| ∫ (S' … | `78495dea` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `HAppend.hAppend` | v_String ∈ List.map (fun x => x.bridgeModule) OpenTheory.… | `5b0bf64c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `HSMul.hSMul` | ∫⁻ (x : α), f x ∂μ = ∫⁻ (x_6 : α), (∑ g, f (g • x_6)) * (… | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `Inter.inter` | (μ.prod μ_1) {p \| f p.1 ∧ g p.2 ∧ s ∉ OpenTheory.Assumpt… | `7d8e902f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `LipschitzWith` | ∃ g, ∃ (hg : Measurable g), (∀ (L' : NNReal), ¬LipschitzW… | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `LipschitzWith` | ∃ g, ∃ (hg : Measurable g), ¬LipschitzWith c g ∧ ∫⁻ (d : … | `ab72ae0d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `List.map` | List.map (fun x => x.transferId) OpenTheory.Bridge.Genera… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `List.map` | List.map (fun x => x.entryId) OpenTheory.Bridge.Generativ… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | Measurable (OpenTheory.Bridge.Invariance.plurality γ f) | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ f, Measurable f ∧ MeasureTheory.Measure.map f MeasureTh… | `02f77394` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ f_init f_pol f_env f_upd, Measurable f_init ∧ MeasureTh… | `a9b32593` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | Measurable fun x_2 => ↑{g \| x_2 ∈ f g}.card | `50f2e45a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ g, Measurable g ∧ f =ᵐ[μ] g ∧ ¬Continuous g | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ F, Measurable F ∧ MeasureTheory.Measure.map F MeasureTh… | `b2964055` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ g, Measurable (Function.uncurry g) ∧ ∀ (x_4 : α), Measu… | `faff8dae` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | ∃ g, Measurable g ∧ f =ᵐ[μ] g ∧ ∀ (L : NNReal), ¬Lipschit… | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | Measurable (OpenTheory.Bridge.exampleSetting.pointLoss ()) | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `Measurable` | Measurable fun ρ => StatLean.StatisticalLearning.sampleLa… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | have P := MeasureTheory.volume.restrict (Set.Icc 0 1); ha… | `82e77456` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | have ρ₁ := ENNReal.ofReal (1 - r) • MeasureTheory.Measure… | `7ad03562` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ prompt κ, MeasureTheory.IsProbabilityMeasure prompt ∧ (… | `b2964055` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ ρ₁ ρ', MeasureTheory.IsProbabilityMeasure ρ₁ ∧ MeasureT… | `3af8bb06` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ μ₁, MeasureTheory.IsProbabilityMeasure μ₁ ∧ ¬OpenTheory… | `59cfd586` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ P_1 κ f g, MeasureTheory.IsProbabilityMeasure P_1 ∧ Pro… | `447cc6d4` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ P₁, MeasureTheory.IsProbabilityMeasure P₁ ∧ P₁ (OpenThe… | `b6ce80dc` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | have ρ₁ := ENNReal.ofReal (1 - r) • MeasureTheory.Measure… | `a4d80f8f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ P₁, MeasureTheory.IsProbabilityMeasure P₁ ∧ ¬OpenTheory… | `325e5df0` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ prompt κ f_prompt g_next, MeasureTheory.IsProbabilityMe… | `b2964055` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ ρ₁ ρ', MeasureTheory.IsProbabilityMeasure ρ₁ ∧ MeasureT… | `000e2b26` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | ∃ ρ₁, MeasureTheory.IsProbabilityMeasure ρ₁ ∧ ¬MeasureThe… | `c8765e26` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure OpenTheory.Bridge.Gene… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.law | `0070224c` | 3 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (ENNReal.ofReal (1 - r… | `f417eb68` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.Measure.bind` | S.bind (OpenTheory.Assumptions.Sampling.labelled (Probabi… | `5bdce883`, `90b80020` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.Measure.prod` | (μ.prod μ_1) E_2 ≤ e + e_1 | `5bcf5c13`, `85ee3673` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.SMulInvariantMeasure` | MeasureTheory.SMulInvariantMeasure (Equiv.Perm α)ᵈᵐᵃ (α →… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.SMulInvariantMeasure` | MeasureTheory.SMulInvariantMeasure (Equiv.Perm α)ᵈᵐᵃ (α →… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `NeZero` | NeZero v_NatArithSpec.pMod ∧ Nat.Prime v_NatArithSpec.pMo… | `156ff1ec` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Nonempty` | Nonempty γ | `a246737c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | OpenTheory.Assumptions.Architecture.ArchitectureIs v_Arch… | `d7c99c34` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.DepthLE` | OpenTheory.Assumptions.Architecture.DepthLE k v_Arch f ∧ … | `e07bae0a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.Realizes` | OpenTheory.Assumptions.Architecture.Realizes OpenTheory.B… | `f269d944` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.Realizes` | OpenTheory.Assumptions.Architecture.Realizes OpenTheory.B… | `60274946` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `48ec1231` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `f6fdd285` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `1316371e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `f6fdd285` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Near` | s ∈ OpenTheory.Assumptions.Near 0 {g \| OpenTheory.Assump… | `958fa2be` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Near` | OpenTheory.Assumptions.Near e E ⊆ OpenTheory.Assumptions.… | `9fd63751` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Near` | OpenTheory.Assumptions.Near e E ⊆ OpenTheory.Assumptions.… | `c5b09a5b` | 3 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Near` | OpenTheory.Assumptions.Near ⊤ E = {s \| ∃ f, OpenTheory.A… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.NearPopulation` | OpenTheory.Assumptions.NearPopulation v_TestClass_1 e E ⊆… | `0f80c6e7` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.NearPopulation` | OpenTheory.Assumptions.NearPopulation v_TestClass e E ⊆ O… | `9fd63751` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | `2fef1661` | 0 | `1390a7e6` | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Population.Gaussian` | OpenTheory.Assumptions.Population.Gaussian μ | `bbfd6c0f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | ∃ M, ∃ (_ : MeasureTheory.IsProbabilityMeasure M), ∃ S_mi… | `b0f6b627` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | ∃ M, ∃ (_ : MeasureTheory.IsProbabilityMeasure M), ∃ S_mi… | `a20169af` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | ∫⁻ (d : Fin n → α × β), A d ∂S ≤ e | `5d5d063b`, `95edfa5d` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | ∃ S₀ S₁ S_mix, OpenTheory.Assumptions.Sampling.WithoutRep… | `e6a4ca07` | 17 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.labelled` | ∃ g_1, ∃ (hg : Measurable g_1), ¬g g_1 ∧ ∫⁻ (d : Fin k → … | `06162693` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.labelled` | OpenTheory.Assumptions.Sampling.labelled (ProbabilityTheo… | `01b95ab3` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.empRisk` | s.sampling {S \| s.empRisk S x ≤ r_1 ∧ r < s.risk x} ≤ EN… | `5af75296` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.pointLoss` | s.pointLoss x v_Prod ∈ Set.Icc 0 1 | `bc5b64df` | 9 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.pointLoss` | (OpenTheory.Bridge.retask s hg).pointLoss = s.pointLoss | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.population` | {s \| s.population ∈ E ∧ MeasureTheory.IsFiniteMeasure s.… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.population` | (OpenTheory.Bridge.retask s hg).population = s.population | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk x ≤ s.risk y + r + 2 * r_1 * e.toReal | `2d36a889` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk x = (OpenTheory.Assumptions.taskDist s.population … | `3e6cec38` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {S \| r + 2 * √(Real.log (2 * ↑(Fintype.card γ… | `c620ae7a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | \|s.risk x - s_1.risk x\| ≤ r * (OpenTheory.Assumptions.t… | `614207a3` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | ∫ (S : Fin n → α × β), s.risk (A S) ∂s.sampling ≤ r_2 + (… | `3dd71eba` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk x = ∫ (x_6 : α), s.loss (s.model x x_6) (f x_6) ∂s… | `62a12365` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {S \| r + 2 * r_1 < s.risk (A S)} ≤ ENNReal.of… | `b0f43619` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk x ≤ r + r_1 * e.toReal | `62892d3c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.sampling` | s_1.sampling E ≤ e + e_1 | `8ea12dd2` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Deterministic` | ∃ f, OpenTheory.Assumptions.Task.Deterministic s.task f ∧… | `730feb59` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.GroupLaw` | ∃ g, OpenTheory.Assumptions.Task.GroupLaw ⇑g ∧ OpenTheory… | `5cb9c7d0` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.IsAddHom` | ∃ g, OpenTheory.Assumptions.Task.IsAddHom ⇑g ∧ (∀ (x_3 : … | `90936f3e` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.IsAddHom` | ∃ g, OpenTheory.Assumptions.Task.IsAddHom ⇑g ∧ OpenTheory… | `d1976a44` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.IsAddHom` | OpenTheory.Assumptions.Task.IsAddHom (OpenTheory.Bridge.D… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta v_Finset fun x => f (Op… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Junta` | ∃ g, OpenTheory.Assumptions.Task.Junta v_Finset g ∧ OpenT… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Junta` | ∃ g, OpenTheory.Assumptions.Task.Junta v_Finset g ∧ OpenT… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.TaskIn` | OpenTheory.Assumptions.TaskIn E ⊆ OpenTheory.Assumptions.… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.TaskIn` | OpenTheory.Assumptions.TaskIn E ⊆ OpenTheory.Assumptions.… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.TaskIn` | ∃ s' ∈ OpenTheory.Assumptions.TaskIn E, s'.population = s… | `30690447` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.dataLaw` | StatLean.StatisticalLearning.sampleLaw (OpenTheory.Assump… | `c755b69f` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.dataLaw` | ∃ g, ∃ (hg : Measurable g), ¬f g ∧ ∫⁻ (d : StatLean.Stati… | `734f8c53` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f E ≤ OpenTheory.Assum… | `cd07868e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet S f (OpenTheory.Bridge.s… | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet (ProbabilityTheory.unifo… | `da470649` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f (OpenTheory.Bridge.I… | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet (ProbabilityTheory.unifo… | `13e1eb08` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f E ≤ OpenTheory.Assum… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 = OpenTh… | `3d45554e` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_2 ≤ OpenTh… | `e160c86c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 ≤ OpenTh… | `ba0c462b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | ENNReal.ofReal \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\… | `a27fbe63` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ = 0 | `e0f85a38` | 8 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 ≤ ENNRea… | `3d45554e` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 ≤ ENNRea… | `6277b091` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 = 0 ↔ ∀ … | `3d45554e` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | ENNReal.ofReal \|μ.real Set.univ - μ_1.real Set.univ\| ≤ … | `d0a7fd0a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | μ_1 E ≤ e + OpenTheory.Assumptions.ipmDist v_TestClass μ … | `590b7367` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.ipmDist` | OpenTheory.Assumptions.ipmDist v_TestClass μ μ_1 ≠ ⊤ | `3d45554e` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f g = 0 ↔ f =ᵐ[μ] g | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist (ProbabilityTheory.unifor… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f g = OpenTheory.Assump… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f g ≤ 1 | `353666b0` | 32 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist (ProbabilityTheory.unifor… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | ∃ g ∈ E, OpenTheory.Assumptions.taskDist μ f g < e | `1067ff32` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | ENNReal.ofReal ((OpenTheory.Assumptions.taskDist s.popula… | `977890fb` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f f = 0 | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.taskDist` | OpenTheory.Assumptions.taskDist μ f f_2 ≤ OpenTheory.Assu… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.binomCdf` | s.sampling {S \| OpenTheory.BinomialTail.binomCdf n (Open… | `14ae16a6` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf 397 16 (303 / 5000) ≤ 1 … | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.count` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| ↑n * (… | `ee439b41` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.count` | OpenTheory.BinomialTail.count E v_Sample + OpenTheory.Bin… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.count` | ↑(OpenTheory.BinomialTail.count E v_Sample) = ∑ i, E.indi… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.count` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| ↑(Open… | `ee439b41` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.BinomialTail.tailNumerator` | 20 * OpenTheory.BinomialTail.tailNumerator 397 16 303 500… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw ((ProbabilityTheo… | `3bec6093` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| OpenT… | `0cb19906` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ_1 n) {qs \| ∃ k… | `4a9e0e80` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n_1) {qs \| Ope… | `b79fdcc5` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `5d6e4bdd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Bridg… | `48568544` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| OpenT… | `c4378157`, `b8d10571`, `6f90a928` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `be0b4c76` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw μ n_1).prod s.sa… | `c83ce0ad` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | have η := (3 - √5) / 2 * (r + r_1); have gap := 2 * √(Rea… | `5d6e4bdd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (OpenTheory.Bridge.Demo.groupLawQueryLaw p k) {qs \| Open… | `891b1696` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| OpenT… | `b8d10571` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `5bc8736f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw ((MeasureTheory.M… | `48568544` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `1d6a9db6` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw μ n_1).prod s.sa… | `185591af` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `d790351b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| ¬Open… | `b6741371` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw μ n_1).prod s.sa… | `4e9a7bcf` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `1c936670` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs \| ¬Open… | `169d9b6f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | OpenTheory.Bridge.Accepts f g r f_2 | `137c04b6` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `aa73e035` | 3 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `83efc7ab` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (S.prod (Probabil… | `d1c3c122` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ_1 n) {qs \| Ope… | `44d780ba` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.FirstAccepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `9cedcc9d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.FirstAccepts` | ((StatLean.StatisticalLearning.sampleLaw μ n_1).prod s.sa… | `63af87db` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.card_params` | Fintype.card (Fin k → ZMod 2) = 2 ^ k | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.pairLinear` | OpenTheory.Bridge.Demo.pairLinear (1, 1) = OpenTheory.Ass… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Demo.parity` | (OpenTheory.Bridge.Demo.parity fun i => if i ∈ v_Finset t… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.BridgePropagation.NatCostBudget.toCostVector` | v_NatCostBudget.toCostVector ≤ v_NatCostBudget_1.toCostVe… | `566bc6bf` | 0 | `1390a7e6` | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_query_all_nat_traj` | ∃ v, (∀ (i : Fin k), v (f i) = f_2 (f i)) ∧ ¬∀ (t : ℕ), g… | `0abe15bf` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_query_atTop_prefix` | ∃ g_1, (∀ (i : Fin k), g_1 (f i) = f_2 (f i)) ∧ ¬∀ᶠ (k : … | `28719ad8` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.BridgePropagation.heavyTailReal` | ∫⁻ (x : ℝ), ENNReal.ofReal (x ^ 2) ∂OpenTheory.Bridge.Gen… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.BridgePropagation.heavyTailReal` | ∫⁻ (x : ℝ), ENNReal.ofReal \|x\| ∂OpenTheory.Bridge.Gener… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.naive_tv_vacuous_of_sample_size` | r_3 ≤ r + r_1 * (↑k + 1) * r_2 | `8c37f043` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | Filter.Tendsto (fun n => r * (↑n + 1) * r_3 / ((r + r_1 /… | `3d5bcc09` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation` | r + (r_1 + r_2 / r_3) * r_4 < r_5 ∧ (∀ (n : ℕ), r_2 / (r_… | `5666e69c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` | μ_1 E ≤ e + e_1 | `e3104598` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.orbitCount` | ∃ y, ∀ (y' : β), OpenTheory.Bridge.Invariance.orbitCount … | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.orbitCount` | OpenTheory.Bridge.Invariance.orbitCount γ f x y ≤ OpenThe… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.orbitCount` | OpenTheory.Bridge.Invariance.orbitCount γ f (x • y) = Ope… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.pick` | OpenTheory.Bridge.Invariance.pick f x = OpenTheory.Bridge… | `fb461e20` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.plurality` | OpenTheory.Bridge.Invariance.plurality γ f (x • y) = Open… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Invariance.plurality` | OpenTheory.Bridge.Invariance.plurality γ f ∈ OpenTheory.B… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Junta.flipAt` | OpenTheory.Bridge.Junta.flipAt x (OpenTheory.Bridge.Junta… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Junta.flipRej` | 0 ≤ OpenTheory.Bridge.Junta.flipRej v_Finset f | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Junta.flipRej` | OpenTheory.Bridge.Junta.flipRej v_Finset f = 0 | `dab6508e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Junta.flipRej` | OpenTheory.Bridge.Junta.flipRej v_Finset f = 0 ↔ OpenTheo… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Linearity.rej` | OpenTheory.Bridge.Linearity.rej f = 0 | `60274946` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LinearityZMod.rej` | OpenTheory.Bridge.LinearityZMod.rej f = 0 | `60274946` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LinearityZMod.rej` | OpenTheory.Bridge.LinearityZMod.rej (OpenTheory.Assumptio… | `84ca2831` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Lipschitz.lipschitzSet` | ∃ g ∈ OpenTheory.Bridge.Lipschitz.lipschitzSet α c, {x \|… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e_1 | `c103e2b3` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal μ (OpenTheory.Bridge.Inva… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `d1976a44` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal S (S.prod (ProbabilityThe… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E_1 e | `9b0d8715` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `dc715dde` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.RetaskBound` | s ∈ OpenTheory.Bridge.RetaskBound E x r | `3d79ca76` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Sampling.Accepts` | (OpenTheory.Bridge.Sampling.twoSampleLaw v_EmpiricalDatas… | `31d47afb` | 4 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Sampling.Accepts` | (OpenTheory.Bridge.Sampling.twoSampleLaw μ μ_1 k) {x_3 \|… | `5778c934` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Sampling.Accepts` | (OpenTheory.Bridge.Sampling.twoSampleLaw μ μ_1 k) {x \| ¬… | `773a59d3` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleLoss` | OpenTheory.Bridge.exampleLoss u u = 0 | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleLoss` | 0 ≤ OpenTheory.Bridge.exampleLoss u u_1 ∧ OpenTheory.Brid… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∈ OpenTheory.Assumptions… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∈ OpenTheory.Bridge.Risk… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∉ OpenTheory.Assumptions… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∈ OpenTheory.Assumptions… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.exampleSetting` | OpenTheory.Bridge.exampleSetting ∈ OpenTheory.Bridge.Reta… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.flipCheck` | OpenTheory.Bridge.flipCheck v_Finset f v_Prod | `dab6508e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.invarianceCheck` | OpenTheory.Bridge.invarianceCheck f g v_Prod | `4967192a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.juntaCheck` | OpenTheory.Bridge.juntaCheck v_Finset f v_Prod | `dab6508e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.linearityCheck` | OpenTheory.Bridge.linearityCheck f v_Prod | `60274946` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.lipschitzCheck` | OpenTheory.Bridge.lipschitzCheck c f v_Prod | `50a9385b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej (ProbabilityTheory.uniformOn Set.un… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej μ f g = 0 | `6734b6f1` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej (ProbabilityTheory.uniformOn Set.un… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej (ProbabilityTheory.uniformOn Set.un… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.rej` | OpenTheory.Bridge.rej (OpenTheory.Bridge.Invariance.query… | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.retask` | OpenTheory.Bridge.retask s hg ∈ OpenTheory.Assumptions.Ta… | `14b67b8e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.symmetryCheck` | OpenTheory.Bridge.symmetryCheck f v_Prod | `eadc10e1` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.CostVector` | v_CostVector + v_CostVector_1 ≤ v_CostVector_2 + v_CostVe… | `6603dc7e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | 1 / 2 < OpenTheory.Generative.CoupledStabilityAndRobustne… | `11b1bb68` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.empRidgeGrad` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.empRidg… | `23885814` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | √(OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobN… | `93868d57` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNor… | `ae16b137` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.SequenceArchSeparation.causalRecurrentPred` | k_1 ≤ k ∧ ∀ (p : OpenTheory.Generative.SequenceArchSepara… | `cc10eacc` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.SubadditiveCost.costXZ` | v_SubadditiveCost.costXZ (g ∘ f) ≤ k_1 + k | `a159ed4c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist μ (ENNReal.ofReal (1 - r) •… | `f417eb68` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (OpenTheory.Assumptions.dat… | `353666b0` | 32 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Probability.tvDist` | 0 < OpenTheory.Probability.tvDist μ (ENNReal.ofReal (1 - … | `9dd3de86` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (OpenTheory.Assumptions.dat… | `e7032042` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.HasSubgaussianMGF` | ProbabilityTheory.HasSubgaussianMGF (fun S => A S - ∫ (S'… | `4c0f135b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ∃ κ h, (∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (… | `b2964055` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ∃ κ, (∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (κ … | `b2964055` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ∃ P_1 κ, ProbabilityTheory.IsMarkovKernel κ ∧ OpenTheory.… | `2765f60d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Assumptions.… | `84ca2831` | 7 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel κ | `326b4501` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.uniformOn` | (ProbabilityTheory.uniformOn Set.univ) {x \| f x} = ENNRe… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `ProbabilityTheory.uniformOn` | (ProbabilityTheory.uniformOn Set.univ) {g \| f g} = ↑(Fin… | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `Rat.cast` | (WithLp.toLp 2 fun i => ↑(f i)) ∈ OpenTheory.TrajectoryGe… | `77975016` | 0 | `1390a7e6` | 0 |
| `ctx_setting_bridge_near` | `Rat.cast` | 0 < ↑v_Rat ∧ (∀ (i : Fin k), 0 < ↑(f i)) ∧ ∀ (i : Fin k),… | `bcb13070` | 0 | `1390a7e6` | 0 |
| `ctx_setting_bridge_near` | `Rat.cast` | 0 < ↑v_Rat ∧ 0 < ↑v_Rat_1 ∧ OpenTheory.MLPContractive.non… | `bb1112e3` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Set.Nonempty` | E.Nonempty | `6587ce42` | 5 | — | 0 |
| `ctx_setting_bridge_near` | `Singleton.singleton` | (ProbabilityTheory.uniformOn Set.univ) {v_Prod} = 25⁻¹ | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_bridge_near` | `Singleton.singleton` | (OpenTheory.Assumptions.dataLaw μ (ProbabilityTheory.Kern… | `d0320382` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.empRisk` | ((StatLean.StatisticalLearning.sampleLaw P 397).prod (Ope… | `9f0fa493` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.empRisk` | ((StatLean.StatisticalLearning.sampleLaw v_EmpiricalDatas… | `7dd51a77` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `b019287e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (α × β) n),… | `a8814f5a` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | ENNReal.ofReal \|StatLean.StatisticalLearning.risk μ ℓ x … | `44d8c9be` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (α × β) n),… | `d3eb6cc7` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | 1 - 4 * ↑v_Finset.card * ENNReal.ofReal (Real.exp (-2 * ↑… | `5778c934` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | (StatLean.StatisticalLearning.sampleLaw μ n) {S \| ∫ (S' … | `6375651d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), ∫ (θ … | `22be23c3` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (α × β) n),… | `e783727e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `5ccdd5da` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (α × β) n),… | `2f6a75b7` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk P (fun g xy => (OpenThe… | `1185274a` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | ∫ (S : StatLean.StatisticalLearning.Sample (α × β) n), St… | `1439a4c5` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | (StatLean.StatisticalLearning.sampleLaw μ n) {S \| ∫ (S' … | `c97efff8` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `ZMod.commRing` | f + f = 0 | `1390a7e6` | 165 | — | 0 |
| `ctx_setting_iid` | `AEMeasurable` | AEMeasurable f μ | `3631b966` | 1 | — | 0 |
| `ctx_setting_iid` | `AddAut` | 2 ≤ Fintype.card (AddAut (Fin k → ZMod 2)) ∧ ∃ π₁ π₂, π₁ … | `c2b1580d` | 9 | — | 0 |
| `ctx_setting_iid` | `AddAut` | 2 ≤ Fintype.card (AddAut α) ∧ ∃ π₁ π₂, π₁ ≠ π₂ ∧ OpenTheo… | `1b63cae3` | 0 | — | 0 |
| `ctx_setting_iid` | `AddAut` | Nat.card ↑(OpenTheory.Generative.ExpandedAssumptionsTheor… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `AddAut` | p.totient * q.totient ≤ Fintype.card (AddAut (ZMod p × ZM… | `80d28cf9` | 0 | — | 0 |
| `ctx_setting_iid` | `ConvexOn` | ConvexOn ℝ (Set.Icc 0 1) (OpenTheory.PACBayes.catoni r) | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `ExistsUnique` | ∃! W_star, (∀ (c : β) (j : γ), OpenTheory.Generative.Empi… | `a1d6f6e9` | 6 | — | 0 |
| `ctx_setting_iid` | `Finset.filter` | {x \| Function.Injective x ∧ ∀ (i : Fin k), x i ∉ v_Finse… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Finset.filter` | {i \| OpenTheory.PoolRate.bitsOf k k_1 i = true}.card = ∑… | `2eed6091` | 0 | — | 0 |
| `ctx_setting_iid` | `Finset.filter` | {σ \| OpenTheory.Generative.ExpandedAssumptionsTheory.rel… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Finset.filter` | {x \| Function.Injective x}.card = (Fintype.card α).descF… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Finset.filter` | 2 * {h ∈ v_Finset \| h x = y}.card ≤ v_Finset.card | `44997997` | 0 | — | 0 |
| `ctx_setting_iid` | `Finset.sup'` | \|Finset.univ.sup' ⋯ f - Finset.univ.sup' ⋯ g\| ≤ Finset.… | `643922d7` | 8 | — | 0 |
| `ctx_setting_iid` | `Function.Bijective` | Function.Bijective ⇑(OpenTheory.Ridge.hessian v_Continuou… | `b5e6c54b` | 8 | — | 0 |
| `ctx_setting_iid` | `Function.Injective` | Function.Injective (OpenTheory.Generative.SequenceArchSep… | `70f49370` | 4 | — | 0 |
| `ctx_setting_iid` | `Function.Injective` | Function.Injective OpenTheory.Generative.ExpandedAssumpti… | `80d28cf9` | 0 | — | 0 |
| `ctx_setting_iid` | `Function.Injective` | Function.Injective (OpenTheory.Generative.ExpandedAssumpt… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Function.Injective` | Function.Injective (Fin.natAdd k) | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Function.Injective` | Function.Injective OpenTheory.Generative.SequenceArchSepa… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `HShiftRight.hShiftRight` | k < 2 ^ k_1 | `ca3fc986` | 0 | — | 0 |
| `ctx_setting_iid` | `HasDerivAt` | HasDerivAt (fun x => OpenTheory.Generative.EmpiricalRidge… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.Generative.EmpiricalRidge… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.Generative.EmpiricalRidge… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `HasDerivAt` | HasDerivAt (fun s => (f s).transpose * f s - g s * (g s).… | `8b9cf036` | 0 | — | 0 |
| `ctx_setting_iid` | `HasDerivAt` | HasDerivAt (fun x => OpenTheory.Generative.EmpiricalRidge… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.Generative.EmpiricalRidge… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.Generative.EmpiricalRidge… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `IsCompact` | ∃ models, (∀ g ∈ models, g ∈ E) ∧ ∀ h ∈ E, ∃ g ∈ models, … | `ec84b2b0` | 0 | — | 0 |
| `ctx_setting_iid` | `LinearMap.IsSymmetric` | (↑(OpenTheory.Ridge.hessian v_ContinuousLinearMap r r_1))… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Matrix.transpose` | (∀ (t : ℕ), (OpenTheory.Generative.EmpiricalRidgeAndSpect… | `c2683132` | 1 | — | 0 |
| `ctx_setting_iid` | `Matrix.transpose` | (f r).transpose * f r - g r * (g r).transpose = (f 0).tra… | `c7a42ecf` | 0 | — | 0 |
| `ctx_setting_iid` | `Measurable` | ∫ (θ : α), f θ ∂μ ≤ r * ∫ (θ : α), f θ ∂μ_1 | `2f57d2b7` | 0 | — | 0 |
| `ctx_setting_iid` | `Measurable` | Measurable (OpenTheory.QuantizedMLP.classificationLoss v_… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Measurable` | Measurable (OpenTheory.Generative.ExpandedAssumptionsTheo… | `b1dd3b6c` | 4 | — | 0 |
| `ctx_setting_iid` | `MeasurableSingletonClass` | MeasurableSingletonClass OpenTheory.QuantizedMLP.Observat… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.AEStronglyMeasurable` | MeasureTheory.AEStronglyMeasurable f μ | `f2d3cfd5` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (ℓ x) μ | `f59f37d8` | 2 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (s.pointLoss x) s.law | `fe123910` | 1 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun s => Real.exp (r - r_1 * ∑ … | `f59f37d8` | 2 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure μ | `93f65a78` | 8 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | ∃ ρ, MeasureTheory.IsProbabilityMeasure ρ ∧ OpenTheory.As… | `b6b79e4c` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `7a6dc151` | 2 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.sampling | `b73fd878` | 11 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `40ff54da` | 1 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `ed4a03ab` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `ed4a03ab` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Assumption… | `643922d7` | 8 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.uni… | `f84c3f20` | 1 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure S | `007850da` | 1 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.law | `b7e6c4e4` | 0 | `90ff1e73`, `800816de` | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure ((ProbabilityTheory.un… | `e78a2eaf` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Measure.AbsolutelyContinuous` | μ.AbsolutelyContinuous μ_1 ↔ ∀ (x : α), μ_1 {x} = 0 → μ {… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Measure.map` | S = MeasureTheory.Measure.map (fun x i => (x i, f (x i)))… | `fb635636` | 3 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Measure.map` | MeasureTheory.Measure.map (Function.eval v_Fin) (MeasureT… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Measure.rnDeriv` | μ.rnDeriv μ_1 x = μ {x} / μ_1 {x} | `74304bf9` | 0 | — | 0 |
| `ctx_setting_iid` | `Module.finrank` | Module.finrank ℝ ↥(↑v_ContinuousLinearMap).range ≤ k | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Module.finrank` | Module.finrank ℝ ↥(↑v_ContinuousLinearMap).range ≤ k_1 | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Module.finrank` | Module.finrank ℝ (OpenTheory.Parameters k) = k | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Nat.descFactorial` | S {d \| ∀ (i : Fin n), g (d i).1 = (d i).2} = ENNReal.ofR… | `f4c003ad` | 2 | — | 0 |
| `ctx_setting_iid` | `Nat.descFactorial` | S {d \| ∃ h ∈ v_Finset, h ≠ f ∧ ∀ (i : Fin n), h (d i).1 … | `f4c003ad` | 2 | — | 0 |
| `ctx_setting_iid` | `Nat.descFactorial` | ↑((k - k_1).descFactorial k_2) / ↑(k.descFactorial k_2) ≤… | `e5072534` | 0 | — | 0 |
| `ctx_setting_iid` | `Nat.descFactorial` | ↑((k - k_1).descFactorial k_2) / ↑(k.descFactorial k_2) ≤… | `e5072534` | 0 | — | 0 |
| `ctx_setting_iid` | `Nat.factorial` | k.factorial ≤ Fintype.card (AddAut (Fin k → ZMod 2)) | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ‖v_Parameters_1 - OpenTheory.BallCover.radialProj r v_Par… | `75d29fc3` | 0 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ‖OpenTheory.Generative.SequenceArchSeparation.attnLogits … | `f80bb6a5` | 21 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ‖OpenTheory.Generative.SequenceArchSeparation.indexedAttn… | `dbc09cdc` | 1 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ‖OpenTheory.BallCover.radialProj r v_Parameters‖ ≤ r | `fdbbfc53` | 69 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ∃ models, (∀ g ∈ models, ‖g‖ ≤ r) ∧ models.card ≤ (OpenTh… | `b5e6c54b` | 8 | — | 0 |
| `ctx_setting_iid` | `Norm.norm` | ‖x - x_2✝‖ ^ 2 ≤ 2 * ‖y - x_2✝‖ ^ 2 + 2 * r ^ 2 | `73cb8380` | 0 | — | 0 |
| `ctx_setting_iid` | `OfScientific.ofScientific` | Real.log (1 / (1 / 20 / 8)) ≤ 3 + 3 * 0.6931471808 | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.ActivationFunction.σ` | ∃ L, \|v_ActivationFunction.σ (OpenTheory.dotProduct f g)… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.ActivationFunction.σ` | \|v_ActivationFunction.σ (OpenTheory.dotProduct f g) - v_… | `0d7d11c3` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Algorithm.Deterministic` | v_Algorithm.Deterministic fun x_3 d => Optim.GD.step r (f… | `b36aac44` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.CountableClass` | OpenTheory.Assumptions.Architecture.CountableClass f | `33580869` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.CountableClass` | OpenTheory.Assumptions.Architecture.CountableClass s.model | `2de7dc92` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.EpsilonSampling` | OpenTheory.Assumptions.Architecture.EpsilonSampling 0 r f | `729a7bf4` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.FiniteClass` | OpenTheory.Assumptions.Architecture.FiniteClass OpenTheor… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.FiniteClass` | OpenTheory.Assumptions.Architecture.FiniteClass (OpenTheo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.MinP` | OpenTheory.Assumptions.Architecture.MinP 0 r f | `729a7bf4` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.TopK` | OpenTheory.Assumptions.Architecture.TopK (Fintype.card α)… | `729a7bf4` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.TopK` | OpenTheory.Assumptions.Architecture.TopK 1 r f | `e33f2489` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | `75ae1986` | 0 | `be6b09e4` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 (OpenTheory.Ge… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | `c1b0678c` | 7 | `be6b09e4` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 OpenTheory.Gen… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Nonneg` | OpenTheory.Assumptions.Objective.Nonneg s.loss | `d71d7293` | 14 | `be6b09e4` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Nonneg` | OpenTheory.Assumptions.Objective.Nonneg ℓ | `3e986bfe`, `85d21c6b` | 1 | `be6b09e4` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.ZeroOne` | OpenTheory.Assumptions.Objective.ZeroOne (OpenTheory.Gene… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.ZeroOne` | OpenTheory.Assumptions.Objective.ZeroOne OpenTheory.Gener… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Population.FiniteSupport` | OpenTheory.Assumptions.Population.FiniteSupport μ | `c0341b00`, `7a0c842f` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability μ | `1829019e` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability s.population | `a7e59476` | 1 | `10bd6df7` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.Contaminated` | OpenTheory.Assumptions.Sampling.Contaminated P Q 0 S ↔ Op… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.Exchangeable` | OpenTheory.Assumptions.Sampling.Exchangeable S | `f7094e84` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID P (OpenTheory.Assumpt… | `31b2c3f4` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID (OpenTheory.Generativ… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID P S ↔ S = OpenTheory.… | `31b2c3f4` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID OpenTheory.Generative… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | ¬OpenTheory.Assumptions.Sampling.IID P (OpenTheory.Genera… | `b06899fd` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID P S ↔ OpenTheory.Assu… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.MDependent` | OpenTheory.Assumptions.Sampling.MDependent k S | `f7094e84` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Sampling.Stationary` | OpenTheory.Assumptions.Sampling.Stationary S | `f7094e84` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.bayesRisk` | s.bayesRisk ≤ 0 | `cb908344` | 1 | `be1adefa` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.empRisk` | s.sampling {d \| ∃ θ, s.empRisk d θ = 0 ∧ r < s.risk θ} ≤… | `cf6e9a77` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.law` | s.law = s_1.law | `9b17643c` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.pointLoss` | s.pointLoss x v_Prod ∈ Set.Icc 0 1 | `c1b0678c` | 7 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.pointLoss` | s.pointLoss x v_Prod = 0 ∨ s.pointLoss x v_Prod = 1 | `c1b0678c` | 7 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d \| 4 * A_1 d + 6 * √(2 * Real.log (2 / r_1)… | `607008b6` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d \| ∃ θ, 2 * r + √(2 * Real.log (1 / r_1) / … | `efe42a8a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.risk x ≤ s.excessRisk x | `cb908344` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d \| ∃ θ, r < \|s.empRisk d θ - s.risk θ\|} ≤… | `c9e150c8` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d \| ∃ θ, r < \|s.empRisk d θ - s.risk θ\|} ≤… | `8d3417fd` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.task` | ⇑s.task =ᵐ[s.population] ⇑s_1.task | `090a09d1` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Task.Deterministic` | OpenTheory.Assumptions.Task.Deterministic (OpenTheory.Gen… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.dataLaw` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Assum… | `5024fcbc` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BallCover.axisCoord` | ∃ i, \|r_1 - OpenTheory.BallCover.axisCoord r k i\| ≤ 2 *… | `fe98ec6a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BallCover.coverAxis` | OpenTheory.BallCover.coverAxis r r_1 k ≤ OpenTheory.BallC… | `ac596a32` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BallCover.coverAxis` | (OpenTheory.BallCover.coverAxis r r_1 (k * k_1) + 1) ^ (k… | `bc10081c` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.binomCdf` | OpenTheory.BinomialTail.binomCdf k k_1 (↑k_2 / ↑k_3) ≤ 1 … | `43585287` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.count` | s.sampling {d \| OpenTheory.BinomialTail.count E d ≤ k} =… | `c5275486` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.numErrors` | OpenTheory.BinomialTail.numErrors (OpenTheory.QuantizedML… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.numErrors` | s.sampling {d \| OpenTheory.BinomialTail.numErrors s.poin… | `95cb43db` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | (StatLean.StatisticalLearning.sampleLaw μ n) (OpenTheory.… | `c5c81eb7` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | s.sampling (OpenTheory.BinomialTail.occamEvent s.pointLos… | `5d874c42` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | v_Sample ∈ OpenTheory.BinomialTail.occamEvent ℓ μ f n r_1 | `9f54677a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Checks.hornerState` | OpenTheory.Checks.hornerState k k_1 k_2 k_3 = (k_3, k.cho… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Checks.popTree` | OpenTheory.Checks.popTree k k_1 = ∑ i ∈ Finset.range (64 … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Checks.popWord` | OpenTheory.Checks.popWord k k_1 = ∑ i ∈ Finset.range k, i… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Checks.tailFast` | OpenTheory.Checks.tailFast k k_1 k_2 k_3 = OpenTheory.Bin… | `d415ece9` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Dataset.empiricalRisk` | v_Dataset.empiricalRisk (ℓ x) ℓ_1 = empiricalRisk k (supe… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f = ↑{j \| f j}.card /… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f ≤ r + r_1 + r_2 - 1 … | `f377978b` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f ≤ r + r_1 ∨ f_2 ∈ Op… | `2e30ea76` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.poolRate` | OpenTheory.DesignSampling.poolRate f ≤ r ∨ g ∈ OpenTheory… | `3bef3ddc` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (OpenTheory.JudgedRate… | `5b691a70` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (OpenTheory.RateGap.ba… | `70caa95d` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.SequenceArchSeparation.twoLayerAtt… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.DepthSeparationAndHierarchy.sampleMean_abs_sub_ge_le` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| r_1 ≤ … | `596dffc2` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.TwoLayerFactorState.a` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.twoLay… | `25546801` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.TwoLayerFactorState.a` | (∀ (t : ℕ), ↑t < Real.log (√(f x / 2) / v_TwoLayerFactorS… | `228fa27e` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.TwoLayerFactorState.a` | (∀ (t : ℕ), 0 < (OpenTheory.Generative.EmpiricalRidgeAndS… | `40c3ac56` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.VecAdamState.params` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.vecAda… | `5ab8c497` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.VecAdamState.params` | (∀ (t : ℕ), (OpenTheory.Generative.EmpiricalRidgeAndSpect… | `03bf72bd` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.adamWSignTrajectory` | (∀ (t : ℕ), \|OpenTheory.Generative.EmpiricalRidgeAndSpec… | `54f8e504` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.empRidgeLoss` | (∀ (t : ℕ), OpenTheory.Generative.EmpiricalRidgeAndSpectr… | `d31d44b5` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInn… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInn… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInn… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobIn… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInn… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInn… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | \|OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobI… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.empRid… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobIn… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInner` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobInn… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNor… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | √(OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobN… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | r / (r + r_2) < r_1 ∧ (OpenTheory.Generative.EmpiricalRid… | `9b610dd1` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | ((r / 2 * OpenTheory.Generative.EmpiricalRidgeAndSpectral… | `f7140136` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | 0 ≤ OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.fro… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | √(OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobN… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNor… | `f5393bea` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | √(OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobN… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | √(OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobN… | `de536cae` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNormSq` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.frobNo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.matFrobNormSq` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.matFrob… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.matrixFactorGDTrajectory` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.matrixF… | `8354e85e` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.oneHot_indicator_normSq` | ∑ c, (if c = x then 1 else 0) ^ 2 = 1 | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.one_sub_pow_mul_le_of_log` | (1 - r) ^ k * r_1 ≤ r_2 | `6abf18c5`, `8d310d22` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.one_sub_pow_mul_lt_of_log` | (1 - r) ^ k * r_1 < r_2 | `97ca0d58` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.popSqRisk` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.popSqRi… | `f00f69ac` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.popSqRisk` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.popSqRi… | `61119a39` | 11 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | (∀ (y : β) (j : γ), ℓ_1 (OpenTheory.Generative.EmpiricalR… | `f63f7058` | 3 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | (∀ (η : ℝ) (W₀ : β → γ → ℝ) (t : ℕ) (y : β) (j : γ), Open… | `b5321f46` | 10 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | (∀ (η : ℝ), 0 < η → η ≤ 1 / (r + r_1) → ∀ (t : ℕ) (y : β)… | `a5150943` | 3 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | ∑ y, ∑ j, (OpenTheory.Generative.EmpiricalRidgeAndSpectra… | `31b0b03b` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | Filter.Tendsto (fun t => \|ℓ_1 (OpenTheory.Generative.Emp… | `6dc8651b` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | Filter.Tendsto (fun t => \|OpenTheory.Generative.Empirica… | `94c35da5` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | Filter.Tendsto (fun t => \|ℓ_1 (OpenTheory.Generative.Emp… | `4ad55422` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGDTrajectory` | (∀ (η : ℝ), 0 < η → η < 2 / (r + r_1) → \|1 - η * (r + r_… | `a5150943` | 3 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralGrad` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectra… | `b5321f46` | 10 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralLoss` | (OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectr… | `be1c9414` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralMomentumTrajectory` | ∃ C, (∀ (y : β) (j : γ), 0 ≤ C y j) ∧ ∀ (t : ℕ) (y : β) (… | `fc45071a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralPred` | ∑ c, OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.sp… | `635a9d55` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralPred` | \|OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spect… | `9a32dcca` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectralPred` | OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectra… | `a7ca05df` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | Nat.card ↑(OpenTheory.Generative.ExpandedAssumptionsTheor… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | Nat.card ↑(OpenTheory.Generative.ExpandedAssumptionsTheor… | `80d28cf9` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | S {d \| ∃ f ∈ OpenTheory.Generative.ExpandedAssumptionsTh… | `7050798f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisFinset` | (OpenTheory.Generative.ExpandedAssumptionsTheory.groupHyp… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisFinset` | f ∈ OpenTheory.Generative.ExpandedAssumptionsTheory.group… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | 2 ^ OpenTheory.Generative.ExpandedAssumptionsTheory.onlin… | `7a85d33e` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | ∃ seq, (∃ h ∈ E, ∀ (t : Fin k), h (seq t).1 = (seq t).2) … | `1db149d7` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.prodZMod_card` | Fintype.card (ZMod p × ZMod q) = p * q | `80d28cf9` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTarget` | OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGr… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTarget` | OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGr… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTarget` | ∃ π₁ π₂, π₁ ≠ π₂ ∧ OpenTheory.Generative.ExpandedAssumpti… | `2dfac4e6` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTarget` | OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGr… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTarget` | OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGr… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTarget` | OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGr… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTarget` | OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGr… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGroupTask` | OpenTheory.Generative.ExpandedAssumptionsTheory.relabelGr… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ExpandedAssumptionsTheory.xorHypercube_card` | Fintype.card (Fin k → ZMod 2) = 2 ^ k | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeCount` | OpenTheory.Generative.FiniteWithoutReplacement.disagreeCo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | S {d \| ∀ (i : Fin n), g (d i).1 = (d i).2} ≤ ENNReal.ofR… | `37151f75` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | S {d \| ∃ h ∈ v_Finset, (∀ (i : Fin n), h (d i).1 = (d i)… | `b0de5c30` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | 0 ≤ OpenTheory.Generative.FiniteWithoutReplacement.disagr… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.FiniteWithoutReplacement.measurableSet_zero_empRisk` | MeasurableSet {d \| ∀ (i : Fin k), f (d i).1 = (d i).2} | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.FiniteWithoutReplacement.pow_one_sub_le_exp` | (1 - r) ^ k ≤ Real.exp (-↑k * r) | `5d5baa7a` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.FormWF` | OpenTheory.Generative.FormWF OpenTheory.Generative.sig₀ O… | `89bf5fcf` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.NativeRegionInconsistent` | OpenTheory.Generative.NativeRegionInconsistent {s \| Open… | `0162ad5c` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.NativeRegionInconsistent` | OpenTheory.Generative.NativeRegionInconsistent {s \| Open… | `7f7c3cf8` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.RepMixin.intervene` | v_RepMixin.intervene id x y = v_RepMixin.head x (v_RepMix… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.IndexedLinearSSM.b` | k_1 ≤ k_2 | `7920d8d4`, `210d8a82` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.IndexedRecurrentModel.readout` | k ^ k_1 ≤ Fintype.card α ∧ ↑k_1 * Real.log ↑k ≤ Real.log … | `ed6043b3` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.arNextToken` | OpenTheory.Generative.SequenceArchSeparation.arNextToken … | `cb97cd89` | 16 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.arSeqOf` | OpenTheory.Generative.SequenceArchSeparation.arSeqOf f g … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.arSeqOf` | OpenTheory.Generative.SequenceArchSeparation.arSeqOf f g … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.arSeqOf` | OpenTheory.Generative.SequenceArchSeparation.arSeqOf f g … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | OpenTheory.Generative.SequenceArchSeparation.argmaxToken … | `484d184b` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | (∀ (M : ℕ) [inst : NeZero M] (p : OpenTheory.Generative.S… | `e3b38583` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | (∀ (M : ℕ), 1 ≤ M → ∀ (vals : Fin M → Fin k) (q : Fin M),… | `354e134a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.attnLogits` | (∀ (c : Fin k), c ≠ OpenTheory.Generative.SequenceArchSep… | `53f9f0eb` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.causalMaskRow` | OpenTheory.Generative.SequenceArchSeparation.causalMaskRo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.causalMaskRow` | OpenTheory.Generative.SequenceArchSeparation.causalMaskRo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.causalRecurrentPred` | k ^ k_1 ≤ Fintype.card α ∧ (1 ≤ k → ↑k_1 * Real.log ↑k ≤ … | `1d846b6a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.inductionHead_margin_ge_half` | 1 / 2 ≤ 1 - 2 * (2 * ↑k * Real.exp (-r)) | `27163160` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.kvPrefix` | OpenTheory.Generative.SequenceArchSeparation.kvPrefix f g… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.kvPrefix` | OpenTheory.Generative.SequenceArchSeparation.kvPrefix f g… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.layer1RawScore` | OpenTheory.Generative.SequenceArchSeparation.layer1RawSco… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.layer2RawScore` | OpenTheory.Generative.SequenceArchSeparation.layer2RawSco… | `9c4aabed` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.layer2RawScore` | OpenTheory.Generative.SequenceArchSeparation.layer2RawSco… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | OpenTheory.Generative.SequenceArchSeparation.linearSSMLog… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | k_1 * (k - 1) ≤ k_2 | `f5c98313` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ennClassRisk` | OpenTheory.Generative.ennClassRisk s ≤ 1 | `fe123910` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ennRisk` | OpenTheory.Generative.ennRisk s x = ENNReal.ofReal (s.ris… | `6265a98a` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ge1_implies_pos` | 0 < k | `84362434` | 21 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ge2_implies_ge1` | 1 ≤ k | `c2b1580d` | 9 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ge5_implies_ge2` | 2 ≤ k | `c501d126`, `02845004` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.pos_real_implies_nonneg` | 0 ≤ r | `f4937bc7`, `85c44791` | 30 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.seqRolloutLaw` | OpenTheory.Generative.seqRolloutLaw S v_SeqChain = S | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.HeldOut.Claim` | OpenTheory.HeldOut.Claim ℓ x v_Sample k r r_1 | `be80599f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.HeldOut.Claim` | OpenTheory.HeldOut.Claim (OpenTheory.QuantizedMLP.classif… | `6eb2c052` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.InContextRetrieval.iclRowWeights` | 1 - OpenTheory.InContextRetrieval.iclRowWeights (OpenTheo… | `ed9c10f7` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.IsRademacherSignVec` | OpenTheory.IsRademacherSignVec fun i => -f i | `ffd8cb04` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.IsRademacherSignVec` | \|f v_Fin\| = 1 | `ffd8cb04` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.IsRademacherVec` | OpenTheory.IsRademacherVec fun i => -f i | `4f19b3ae` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.IsRademacherVec` | OpenTheory.IsRademacherVec f | `ffd8cb04` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.MLPBatchTrajectory.unflatten` | OpenTheory.MLPBatchTrajectory.unflatten (v_Parameters - v… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Observable.mean` | (OpenTheory.Observable.property (OpenTheory.RateGap.pairE… | `8bd5c786` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Observable.mean` | (OpenTheory.Observable.property (OpenTheory.RateGap.pairE… | `8bd5c786` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist f | `a55b0849` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist (OpenTheory.PACBayes.dirac x) | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist (OpenTheory.PACBayes.prodDist … | `55e924d1` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist (OpenTheory.PACBayes.uniformOn… | `df3fc2a8` | 7 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.badEvent` | s.sampling (OpenTheory.PACBayes.badEvent s.pointLoss s.la… | `4c8dbeba` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.badEvent` | (StatLean.StatisticalLearning.sampleLaw μ n) (OpenTheory.… | `cb316198` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.catoni` | ∫ (s : StatLean.StatisticalLearning.Sample α n), Real.exp… | `f59f37d8` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.catoni` | OpenTheory.PACBayes.catoni r r_1 ≤ r_2 ↔ r_1 ≤ (1 - Real.… | `97bae350` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.catoni` | r_2 ≤ (1 - 1 / r_3) / (1 - 1 / r_4) | `612ecc12` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.catoni_base_pos` | 0 < 1 - (1 - Real.exp (-r)) * r_1 | `032db8d1` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.exp_neg_mul_le` | Real.exp (-r * r_1) ≤ 1 - (1 - Real.exp (-r)) * r_1 | `032db8d1` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.expect` | OpenTheory.PACBayes.expect f f_2 ≤ OpenTheory.PACBayes.kl… | `e95c6c89` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.expect` | OpenTheory.PACBayes.expect (OpenTheory.PACBayes.dirac x) … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.uniformOn v_F… | `066931a9` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.dirac v_Code)… | `c2b1580d` | 9 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.dirac x) f = … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.prodDist ℓ) (… | `7014f85f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.prodDist` | 0 < OpenTheory.PACBayes.prodDist ℓ f | `45151409` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.prodDist` | ∑ h, OpenTheory.PACBayes.prodDist ℓ h = ∏ i, ∑ v, ℓ i v | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.prodDist` | ∑ h, OpenTheory.PACBayes.prodDist ℓ h * f (h v_Fin) = ∑ v… | `0240e453` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.prodDist` | ℓ v_Fin (f v_Fin) ≠ 0 | `b4024a74` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.sum_loss_mem` | ∑ i, ℓ x (v_Sample i) ∈ Set.Icc 0 ↑n | `bad68557` | 3 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.uniformOn` | v_Fin ∈ v_Finset | `79a64ee4` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Parameters` | \|inner ℝ v_Parameters v_Prod.1 - v_Prod.2\| ≤ 2 * r * r_… | `5e99cef0` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s \| OpenTheory.Assumpti… | `06c01458` | 0 | `643922d7` | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | ¬OpenTheory.Pillars.Identifiable {s \| OpenTheory.Assumpt… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s \| OpenTheory.Assumpti… | `2986c416` | 29 | `be6b09e4` | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s \| OpenTheory.Assumpti… | `2986c416` | 29 | `be6b09e4` | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Universal` | OpenTheory.Pillars.Universal {s \| OpenTheory.Assumptions… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PoolRate.Claim` | OpenTheory.PoolRate.Claim (OpenTheory.PoolRate.bitsOf k k… | `cef26d6a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PoolRate.Claim` | OpenTheory.PoolRate.Claim f k_1 (↑k_2 / ↑k_3) (1 / ↑k_4) | `2d33e9be` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.IntegrableLoss` | v_Population.IntegrableLoss (OpenTheory.predictionError f… | `dcc9aff7` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.IntegrableLoss` | v_Population.IntegrableLoss (ℓ x) | `cf579c3f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.IntegrableLoss` | v_Population.IntegrableLoss f ∧ v_Population.risk f ≤ v_P… | `78d010cf` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | \|v_Population.risk f - v_Population.risk g\| ≤ r | `c48b4f71` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | v_Population.risk (ℓ x) = populationRisk ℓ v_Population.l… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `af22e116` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `add76ff0` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | v_Population.risk (supervisedLossClass ℓ ℓ_1 x) - v_Popul… | `a69ef765` | 0 | `582cdd2a`, `d755c327` | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `9dc006da` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `3c2c0e74` | 1 | `36aad61a` | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `9a9c4311` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centre_mass_pos` | 0 < 1 - 3 / 2 ^ k | `c2b1580d` | 9 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centredPrior` | 0 < OpenTheory.QuantizedMLP.centredPrior k v_Code v_Code_1 | `c2b1580d` | 9 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centredPrior` | ∑ h, OpenTheory.QuantizedMLP.centredPrior k v_Code h = 1 | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centredWeight` | 0 < OpenTheory.QuantizedMLP.centredWeight k v_Code v_Fin … | `c2b1580d` | 9 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.centredWeight` | ∑ v, OpenTheory.QuantizedMLP.centredWeight k v_Code v_Fin… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.classificationLoss` | OpenTheory.QuantizedMLP.classificationLoss v_Arch v_Code … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.classificationLoss` | OpenTheory.QuantizedMLP.classificationLoss v_Arch v_Code … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.log_twenty_le_three` | Real.log 20 ≤ 3 | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.QuantizedMLP.numerical_tail_le` | 2 * 4 ^ 118 * Real.exp (-2 * 1400 * (1 / 4) ^ 2) ≤ 1 / 20 | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.RateGap.Params.qA` | 1 - v_Params.qA ≤ OpenTheory.DesignSampling.poolRate f ∧ … | `3ad82fdc` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Ridge.grad` | OpenTheory.Ridge.grad v_ContinuousLinearMap v_Parameters … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw k_1 k_2) (fun seed k… | `e3b47315` | 8 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (StatLean.StatisticalLearning.sampleLaw … | `abead13c` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw k_1 k_3) (fun s ps =… | `49254f6d` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) (fu… | `70caa95d` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) (fu… | `70caa95d` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) (fu… | `e51f7675` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw k_1 k_3) (fun s ps =… | `8cf73050` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound s.sampling (fun S kp => OpenTheory.Binom… | `ae7c453f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) f_2… | `dc6b4116` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property (OpenTheor… | `8bd5c786` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair v_… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair v_… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair (O… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property v_Property… | `cb97cd89` | 16 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property v_Property… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := (OpenTheory.Doma… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair (O… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property (OpenTheor… | `8bd5c786` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | { observable := OpenTheory.Observable.property v_Property… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := v_Domain.pair v_… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := (OpenTheory.Doma… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Spec.Target` | ¬{ observable := v_Observable, domain := OpenTheory.Domai… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNo… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPr… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3S… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4D… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5G… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.abs_min_one_sq_sub_le` | \|min 1 (r ^ 2) - min 1 (r_1 ^ 2)\| ≤ 2 * \|r - r_1\| | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.clippedSqLoss` | OpenTheory.TrajectoryGeneralization.clippedSqLoss r r_1 r… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.clippedSqLoss` | \|OpenTheory.TrajectoryGeneralization.clippedSqLoss r r_1… | `85c44791` | 30 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.paramLossLipConst` | 0 ≤ OpenTheory.TrajectoryGeneralization.paramLossLipConst… | `227fa081` | 7 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | ∃ models, (∀ g ∈ models, g ∈ OpenTheory.TrajectoryGeneral… | `d899f458` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := r * OpenTheory.TransformerGeneralization.transf… | `03a0b6d9` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | v_Parameters ∈ OpenTheory.TrajectoryGeneralization.trajec… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := r * OpenTheory.TransformerGeneralization.transf… | `ebf3236d` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | 2 * ((↑k - 1) * r_1 * Real.exp (-r_2 - ↑k_1 * r_3 * r_4))… | `f2fb62c4` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | OpenTheory.TransformerGeneralization.iclTotalRiskBound r … | `a48273c3` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.layerParameterPerturbationEnvelope` | OpenTheory.TransformerGeneralization.layerParameterPertur… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | 0 ≤ OpenTheory.TransformerGeneralization.transformerLossL… | `5c0cd0b8` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.transformerParamLoss` | \|OpenTheory.TransformerGeneralization.transformerParamLo… | `7cf66269` | 3 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.transformerStackLip` | OpenTheory.TransformerGeneralization.transformerStackLip … | `c62f726c` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.TransformerGeneralization.transformerStackLip` | 0 ≤ OpenTheory.TransformerGeneralization.transformerStack… | `160dbd0a` | 2 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.abs_mean_le_of_abs_le_one` | \|(↑k)⁻¹ * ∑ i, f i\| ≤ 1 | `2e6084ff` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.dotProduct` | \|OpenTheory.dotProduct f g - OpenTheory.dotProduct f f_2… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.dotProduct` | OpenTheory.dotProduct f g - OpenTheory.dotProduct f f_2 =… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.dotProduct` | \|OpenTheory.dotProduct f g\| ≤ OpenTheory.l2Norm f * Ope… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq v_Matrix ≤ ↑k * ↑k_1 * r ^ 2 | `8af6a314` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.frobeniusSq` | √(OpenTheory.frobeniusSq v_Matrix) ≤ √↑k ∧ √(OpenTheory.f… | `9be83f0d` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.frobeniusSq` | √(OpenTheory.frobeniusSq v_Matrix) ≤ √↑k * √↑k_1 * r | `8af6a314` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.gordonThreshold` | 0 < √↑k + √↑k_1 ∧ √↑k + √↑k_1 ≤ OpenTheory.gordonThreshol… | `b44c86f8` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.l2Norm` | OpenTheory.l2Norm (OpenTheory.matVec v_Matrix f) ≤ √(Open… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.l2Norm` | OpenTheory.l2Norm f = ‖WithLp.toLp 2 f‖ | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.l2Norm` | OpenTheory.l2Norm f ^ 2 = ∑ j, f j ^ 2 | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.l2Norm` | 0 ≤ OpenTheory.l2Norm f | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.matVec` | OpenTheory.matVec v_Matrix f v_Fin = OpenTheory.dotProduc… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.predictionError` | OpenTheory.predictionError f g f_2 x ≤ 3 * (↑c ^ 2 * ‖g x… | `eb3c7843` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | (OpenTheory.rademacherAvg f g fun x => ∑ k ∈ v_Finset, ℓ … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg f g f_2\| ≤ 1 | `71f7027e` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | (OpenTheory.rademacherAvg f g fun x => r * f_2 x) = r * O… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg ℓ f fun x => OpenTheory.dotPro… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | (OpenTheory.rademacherAvg ℓ f fun x => OpenTheory.dotProd… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|(↑k)⁻¹ * ∑ i, f_2 i * (f_3 (f i) - f_3 (g i))\| ≤ \|Ope… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | (↑k)⁻¹ * ∑ i, f_2 i * (f_3 (f i) - f_3 (g i)) = OpenTheor… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|(↑k)⁻¹ * ∑ i, f_2 i * (f_3 (f i) - f_3 (g i))\| ≤ 2 * r | `c59258de` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.seedLaw` | (OpenTheory.seedLaw n k) E = ENNReal.ofReal (OpenTheory.D… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.subGaussianOpTail` | 0 < OpenTheory.subGaussianOpTail r ∧ OpenTheory.subGaussi… | `8d85fd3a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.subGaussianOpTail` | OpenTheory.subGaussianOpTail r ≤ OpenTheory.subGaussianOp… | `77e14edc` | 0 | `706e6e1f`, `fdbbfc53` | 0 |
| `ctx_setting_iid` | `Optim.Adam.State.stepCount` | (OpenTheory.Generative.adamStep f 0 x { optimizerState :=… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Optim.Adam.State.stepCount` | (OpenTheory.Generative.iterStep (OpenTheory.Generative.ad… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Optim.AdamW.State.stepCount` | (OpenTheory.Generative.iterStep (OpenTheory.Generative.ad… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Optim.AdamW.State.stepCount` | (OpenTheory.Generative.adamWStep f 0 x { optimizerState :… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Optim.Step.parameters` | (OpenTheory.Generative.sgdStep f k x v_SGDState).paramete… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Optim.Step.parameters` | (OpenTheory.Generative.adamWStep f k x v_AdamWState).para… | — | 0 | `be6b09e4` | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.IsMarkovKernel` | ∃ κ, (∀ (i : Fin n), ProbabilityTheory.IsMarkovKernel (κ … | `f7094e84` | 0 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Generative.G… | `6bd892ee` | 0 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Generative.a… | `93e1a35f` | 0 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.cond` | (OpenTheory.Assumptions.Architecture.softmaxLaw r f)[\|{x… | `643922d7` | 8 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.uniformOn` | (ProbabilityTheory.uniformOn {x \| Function.Injective x})… | `d01e9a54` | 7 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.uniformOn` | ∫ (x : Bool), f x ∂ProbabilityTheory.uniformOn Set.univ =… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.uniformOn` | (ProbabilityTheory.uniformOn {x \| Function.Injective x})… | `797b8801` | 1 | — | 0 |
| `ctx_setting_iid` | `ProbabilityTheory.uniformOn` | (ProbabilityTheory.uniformOn {x \| Function.Injective x})… | `797b8801` | 1 | — | 0 |
| `ctx_setting_iid` | `Set.Nonempty` | {x \| Function.Injective x}.Nonempty | `f84c3f20` | 1 | — | 0 |
| `ctx_setting_iid` | `Set.iUnion` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `d4710fa8` | 1 | — | 0 |
| `ctx_setting_iid` | `Set.iUnion` | (StatLean.StatisticalLearning.sampleLaw μ n) (⋃ t ∈ v_Fin… | `d6a5cee9` | 0 | — | 0 |
| `ctx_setting_iid` | `Singleton.singleton` | (ProbabilityTheory.uniformOn Set.univ) {u} = 2⁻¹ | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Singleton.singleton` | ((OpenTheory.Generative.GenerativeModelingTheory.bernZMod… | `5d5baa7a` | 2 | — | 0 |
| `ctx_setting_iid` | `Singleton.singleton` | ((OpenTheory.Generative.GenerativeModelingTheory.bernZMod… | `fdbbfc53` | 69 | — | 0 |
| `ctx_setting_iid` | `Singleton.singleton` | (OpenTheory.Assumptions.Architecture.softmaxLaw r f) {x} … | `643922d7` | 8 | — | 0 |
| `ctx_setting_iid` | `Singleton.singleton` | (OpenTheory.Generative.GenerativeModelingTheory.bernZMod2… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `Singleton.singleton` | (OpenTheory.Generative.GenerativeModelingTheory.bernZMod2… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.IsERM` | StatLean.StatisticalLearning.IsERM (↑v_Finset) ℓ f (OpenT… | `df3fc2a8` | 7 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | ↑n * StatLean.StatisticalLearning.empRisk ℓ v_Sample x = … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw μ n) {s \| r * ↑n… | `cb316198` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | StatLean.StatisticalLearning.empRisk (OpenTheory.Quantize… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `58d0bc91` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `58d0bc91` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `2523f923` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | \|StatLean.StatisticalLearning.empRisk ℓ f x - StatLean.S… | `078726dd` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `107e6836` | 8 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `f6131ab8` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk μ ℓ x ∈ Set.Icc 0 1 | `f59f37d8` | 2 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.risk` | ∫ (z : α), Real.exp (-r * ℓ x z) ∂μ ≤ 1 - (1 - Real.exp (… | `f59f37d8` | 2 | — | 0 |
| `ctx_setting_iid` | `TorchLean.Tensor.getScalar` | (OpenTheory.InContextRetrieval.maskTensor (OpenTheory.Gen… | `ed9c10f7` | 0 | — | 0 |
| `ctx_setting_iid` | `WithLp.ofLp` | \|v_Parameters.ofLp v_Fin\| ≤ ‖v_Parameters‖ | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `ZMod.commRing` | f + f = 0 | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `deriv` | (∀ (t : ℝ), deriv (fun s => (g s).transpose * g s - f_2 s… | `fe6795cd` | 0 | — | 0 |
| `ctx_setting_iid` | `entropyIntegralTrunc` | s.sampling {d \| ∃ θ, 2 * (4 * r + 12 / √↑n * entropyInte… | `0b12b12e` | 0 | — | 0 |
| `ctx_setting_iid` | `tsum` | ∑' (x_1 : α), OpenTheory.BinomialTail.uniformWeight E x_1… | `be6b09e4` | 233 | — | 0 |
| `ctx_setting_iid` | `tsum` | ∑' (p : (i : α) × f i), g p.fst * ℓ p.fst p.snd ≤ 1 | `42fef4a2` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (OpenTheory.Assumptions.Canonical.initLast k) | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (OpenTheory.Assumptions.Instances.ModularAddit… | `3805326c` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable fun d => (OpenTheory.Generative.stdWithoutRepl… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (s.pointLoss x) | `6b9f157d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable ((OpenTheory.Generative.stdWithoutReplacementS… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (OpenTheory.Assumptions.Canonical.snocPair k) | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable fun d => s.algorithm.paramLaw d k_1 | `6b9f157d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable fun d => (OpenTheory.Generative.stdWithoutRepl… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable fun d => s.algorithm.stateLaw d k_1 | `6b9f157d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable f | `3c7d5b66` | 2 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable (s.algorithm.step k_1 f) | `6b9f157d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.Integrable` | MeasureTheory.Integrable f μ | `038bbb54` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure s.sampling | `bbc0c55b` | 3 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure (OpenTheory.Generative.stdW… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure s.population | `760e3ada` | 4 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Assumption… | `afda8492` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (s.algorithm.stateLaw … | `6b9f157d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Assumption… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Assumption… | `49eea910` | 3 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (s.sampling.bind fun d… | `6b9f157d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure ((OpenTheory.Generativ… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.sampling | `6b9f157d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure v_AdaptiveProtocol.joi… | `d3f07856` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (s.algorithm.paramLaw … | `6b9f157d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | ∃ μ, (∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (… | `477f87f1` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Assumption… | `afda8492` | 2 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | (∃ ρ, MeasureTheory.IsProbabilityMeasure ρ ∧ S = MeasureT… | `9d00efc8` | 1 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.law | `a4b069e9` | 3 | `760e3ada`, `1228518e` | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure (OpenTheory.Generative… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure v_AdaptiveProtocol.ini… | `d3f07856` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.AdaptiveProtocol.exampleStream` | v_AdaptiveProtocol.exampleStream = OpenTheory.Assumptions… | `da247fdc` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.AdaptiveProtocol.exampleStream` | v_AdaptiveProtocol.exampleStream = OpenTheory.Assumptions… | `a6dc2fba` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.Deterministic` | (OpenTheory.Generative.adamWAlgorithm r r_1 r_2 r_3 r_4 v… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.Deterministic` | (OpenTheory.Generative.momentumAlgorithm r r_1 v_Tensor f… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.Deterministic` | (OpenTheory.Generative.sgdAlgorithm r v_Tensor f).Determi… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.Deterministic` | (OpenTheory.Generative.adamAlgorithm r r_1 r_2 r_3 v_Tens… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.DeterministicInit` | (OpenTheory.Generative.adamAlgorithm r r_1 r_2 r_3 v_Tens… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.DeterministicInit` | (OpenTheory.Generative.sgdAlgorithm r v_Tensor f).Determi… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Algorithm.stateLaw` | v_Algorithm.stateLaw y k = MeasureTheory.Measure.dirac (O… | `b76aecad` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.DeepMLP` | OpenTheory.Assumptions.Architecture.DeepMLP Activation.Ki… | `3ea0dff2` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.EquivariantModel` | OpenTheory.Assumptions.Architecture.EquivariantModel (fun… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.InputLipschitz` | OpenTheory.Assumptions.Architecture.InputLipschitz f | `731a5cca` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.ModelRespects` | OpenTheory.Assumptions.Architecture.ModelRespects (MulAct… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.PiecewiseAffine` | OpenTheory.Assumptions.Architecture.PiecewiseAffine f | `6b2d7152`, `3ea0dff2` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.PositivelyHomogeneous` | OpenTheory.Assumptions.Architecture.PositivelyHomogeneous… | `340fe81f` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Architecture.TorchMLP` | OpenTheory.Assumptions.Architecture.TorchMLP f | `3ea0dff2` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.Chain.Markov` | v_Chain.Markov | `97c55a8e` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.chainLaw` | (OpenTheory.Assumptions.Canonical.chainLaw fun i => Proba… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.chainLaw` | OpenTheory.Assumptions.Canonical.chainLaw v_Chain = Measu… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.chainLaw` | OpenTheory.Assumptions.Canonical.chainLaw v_Chain = Measu… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Canonical.snocPair` | OpenTheory.Assumptions.Canonical.snocPair k (OpenTheory.A… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.ContinuousUniform` | OpenTheory.Assumptions.Population.ContinuousUniform μ E μ… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability (OpenTheory… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability μ | `94ab917d` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability s.population | `6b9f157d` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Uniform` | OpenTheory.Assumptions.Population.Uniform (OpenTheory.Gen… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Uniform` | OpenTheory.Assumptions.Population.Uniform OpenTheory.Gene… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.IsStoppingTime` | OpenTheory.Assumptions.RandomSize.IsStoppingTime fun ω =>… | `5348c88c` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.IsStoppingTime` | OpenTheory.Assumptions.RandomSize.IsStoppingTime fun x =>… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.sizeLaw` | OpenTheory.Assumptions.RandomSize.sizeLaw (OpenTheory.Ass… | `a5ccb017` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.sizeLaw` | OpenTheory.Assumptions.RandomSize.sizeLaw (OpenTheory.Ass… | `f9d3acdb` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.RandomSize.sizeLaw` | OpenTheory.Assumptions.RandomSize.sizeLaw (OpenTheory.Ass… | `eaa9af38` | 4 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofAlgorithm` | s ∈ OpenTheory.Assumptions.Region.ofAlgorithm f ↔ f s.alg… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofLoss` | s ∈ OpenTheory.Assumptions.Region.ofLoss f ↔ f s.loss | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofModel` | s ∈ OpenTheory.Assumptions.Region.ofModel f ↔ f s.model | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofPopulation` | s ∈ OpenTheory.Assumptions.Region.ofPopulation f ↔ f s.po… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofSampling` | s ∈ OpenTheory.Assumptions.Region.ofSampling f ↔ f s.samp… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.ofTask` | s ∈ OpenTheory.Assumptions.Region.ofTask f ↔ f s.task | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.pullback` | s ∈ OpenTheory.Assumptions.Region.pullback f v_Region ↔ f… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Region.satisfies` | s ∈ OpenTheory.Assumptions.Region.satisfies f ↔ f s | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Independent` | OpenTheory.Assumptions.Sampling.Independent f S ↔ S = Ope… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Independent` | OpenTheory.Assumptions.Sampling.Independent (fun i => P[\… | `171a73c4` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Shifted` | OpenTheory.Assumptions.Sampling.Shifted ((∫⁻ (z : α × β),… | `0e6a6a8d` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Shifted` | OpenTheory.Assumptions.Sampling.Shifted (OpenTheory.Assum… | `687e2fdd` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Shifted` | OpenTheory.Assumptions.Sampling.Shifted (OpenTheory.Assum… | `cfd4e465` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.Shifted` | OpenTheory.Assumptions.Sampling.Shifted Q S | `fee0ef3d` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.labelled` | OpenTheory.Assumptions.Sampling.labelled κ g = MeasureThe… | `70be7422` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.bayesRisk` | (OpenTheory.Generative.fairCoinNoisySetting k).bayesRisk … | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.empRisk` | (OpenTheory.Generative.shiftedAdversarialSetting k).empRi… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.empRisk` | (OpenTheory.Generative.shiftedAdversarialSetting n).sampl… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.excessRisk` | s.excessRisk x = s.risk y - s.bayesRisk + (s.empRisk f x … | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.excessRisk` | s.excessRisk x ≤ s.approxError + r + r_1 + r_2 + r_3 | `39c36455` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.law` | (s.withAlgorithm (OpenTheory.Generative.sgdAlgorithm r v_… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.law` | s.law = MeasureTheory.Measure.map (fun x => (x, f x)) s.p… | `71550921` | 3 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.learningLaw` | (s.withAlgorithm v_Algorithm).learningLaw k = (s_1.withAl… | `055c6446` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | OpenTheory.Generative.scaledMeasureSetting.risk u = 2 | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | 2 < \|OpenTheory.Generative.unboundedLossSetting.empRisk … | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | OpenTheory.Generative.unboundedLossSetting.risk u = 5 | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | (OpenTheory.Generative.fairCoinNoisySetting k).risk u = 1… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | s.risk x = ∫ (x_6 : α), s.loss (s.model x x_6) (f x_6) ∂s… | `51e6da76` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | (OpenTheory.Generative.shiftedAdversarialSetting k).risk … | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.sampling` | (OpenTheory.Generative.diracPopConstSetting n).sampling =… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.task` | (OpenTheory.Generative.diracPopConstSetting k).task ≠ (Op… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Stream.firstK` | OpenTheory.Assumptions.Stream.firstK n (OpenTheory.Assump… | `afda8492` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Stream.ofKernels` | (OpenTheory.Assumptions.Stream.ofKernels P fun x_2 => Pro… | `afda8492` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Deterministic` | OpenTheory.Assumptions.Task.Deterministic (OpenTheory.Gen… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Deterministic` | OpenTheory.Assumptions.Task.Deterministic OpenTheory.Gene… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Equivariant` | OpenTheory.Assumptions.Task.Equivariant (fun m x_2 => m •… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.FactorsThrough` | OpenTheory.Assumptions.Task.FactorsThrough f g ↔ OpenTheo… | `dd39f9ba` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.FactorsThrough` | OpenTheory.Assumptions.Task.FactorsThrough f g ↔ OpenTheo… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.FactorsThrough` | OpenTheory.Assumptions.Task.FactorsThrough f fun x i => x… | `3e5187e1` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Invariant` | OpenTheory.Assumptions.Task.Invariant (fun g x_2 => g • x… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Invariant` | OpenTheory.Assumptions.Task.Invariant f g ↔ OpenTheory.As… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.IsAddHom` | OpenTheory.Assumptions.Task.IsAddHom f | `e7c6de93` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta v_Finset f ↔ OpenTheory… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta v_Finset_1 f | `ceb58d72` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.KernelFactorsThrough` | OpenTheory.Assumptions.Task.KernelFactorsThrough κ g | `90087d88` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.KernelInvariant` | OpenTheory.Assumptions.Task.KernelInvariant f κ | `f906ac0c` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.Sparse` | OpenTheory.Assumptions.Task.Sparse ℂ (Set.range fun ψ => … | `bd91d432` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.ViaNoise` | OpenTheory.Assumptions.Task.ViaNoise (fun g => ∀ (x : α) … | `718c9293`, `52666365` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.ViaNoise` | OpenTheory.Assumptions.Task.ViaNoise g κ | `db69dcaf` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.TestClass.bound` | (OpenTheory.Assumptions.TestClass.ofUnitInterval E hm hb)… | `1cb613dc` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.TestClass.tests` | (OpenTheory.Assumptions.TestClass.ofUnitInterval E hm hb)… | `1cb613dc` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f ∅ = ⊤ | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f E = 0 | `783ab87b` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet μ f E_1 ≤ OpenTheory.Ass… | `1233811a` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.NativeRegionInconsistent` | OpenTheory.Generative.NativeRegionInconsistent v_Region | `31ab921a` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.NativeSequentNonVacuous` | OpenTheory.Generative.NativeSequentNonVacuous v_Region f | `5c7a7703` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.NativeSequentNonVacuous` | OpenTheory.Generative.NativeSequentNonVacuous (v_Region ∩… | `ca41d438` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.RandomSizeContext.stream` | ∀ᵐ (ω : ℕ → α × β) ∂ctx.stream, ctx.stoppingTime ω = ↑(ct… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting OpenTheory.Generat… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting OpenTheory.Generat… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting OpenTheory.Generat… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting OpenTheory.Generat… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Genera… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.ennClassRisk` | OpenTheory.Generative.ennClassRisk s ≤ OpenTheory.Generat… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.ennRisk` | OpenTheory.Generative.ennRisk s x = ENNReal.ofReal (s.ris… | `8f3e960b` | 0 | `421bd3a8` | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Generative.seqRolloutLaw` | OpenTheory.Generative.seqRolloutLaw S v_SeqChain = Measur… | `9c43b091` | 73 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable v_Region f | `3ca87239` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.Universal` | OpenTheory.Pillars.Universal v_Region f r | `06080c24` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.minimaxExcess` | OpenTheory.Pillars.minimaxExcess v_Region E_1 k_1 ≤ OpenT… | `1233811a` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.minimaxExcess` | OpenTheory.Pillars.minimaxExcess v_Region E k_1 ≤ OpenThe… | `44454070` | 4 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.minimaxExcess` | ENNReal.ofReal (r / 2) ≤ OpenTheory.Pillars.minimaxExcess… | `e93f69ac` | 0 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Assumptions.… | `3805326c` | 0 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (OpenTheory.Generative.s… | `315f6f37` | 0 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel s.task | `71550921`, `6b9f157d` | 3 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel (v_AdaptiveProtocol.step… | `68c39373` | 0 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel κ | `3c7d5b66` | 2 | — | 0 |
| `ctx_setting_wellposed` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk (OpenTheory.Generative.… | `9c43b091` | 73 | — | 0 |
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
| `ctx_training_dynamics` | `Continuous` | Continuous f | `f7a2174a` | 2 | `4f6f2813` | 0 |
| `ctx_training_dynamics` | `ContinuousLinearMap.comp` | OpenTheory.KernelRidge.kernelHessian v_ContinuousLinearMa… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `ContinuousLinearMap.comp` | v_ContinuousLinearMap ∘SL OpenTheory.RidgeRisk.hessianInv… | `f9447632` | 7 | — | 0 |
| `ctx_training_dynamics` | `Function.Bijective` | Function.Bijective ⇑(OpenTheory.Generative.ICLLinearAtten… | `b78c99d1` | 49 | — | 0 |
| `ctx_training_dynamics` | `Function.Bijective` | Function.Bijective ⇑(OpenTheory.KernelRidge.kernelHessian… | `f9447632` | 7 | — | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | f (x - OpenTheory.LocalSharpnessDescent.adaptiveStep r_2 … | `492b2fd6` | 0 | — | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | f (x - r • y) ≤ f x - OpenTheory.LocalSharpnessDescent.st… | `09e2a270` | 0 | `4f6f2813` | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | f (x - OpenTheory.LocalSharpnessDescent.adaptiveStep r • … | `c7cd0026` | 0 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun s => OpenTheory.Generative.ICLLinearAtten… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun s => OpenTheory.Generative.ICLLinearAtten… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.FeatureStep.sampleLoss ((… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun t => OpenTheory.FeatureStep.preactivation… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun s => OpenTheory.MultiStepSpectralBias.mod… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun s => OpenTheory.Generative.ICLLinearAtten… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun s => Real.exp (r * s) * r_1) (r * (Real.e… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun t => (OpenTheory.FeatureStep.replaceEntry… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `HasDerivAt` | HasDerivAt (fun z => OpenTheory.FeatureStep.sampleLoss z … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `Inner.inner` | inner ℝ (OpenTheory.MLPLocalSharpness.batchGrad v_TwoLaye… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `Inner.inner` | inner ℝ ((OpenTheory.KernelRidge.kernelHessian v_Continuo… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `Inner.inner` | inner ℝ ((OpenTheory.RidgeRisk.hessianInv v_ContinuousLin… | `f9447632` | 7 | — | 0 |
| `ctx_training_dynamics` | `LinearMap.IsSymmetric` | (↑(OpenTheory.RidgeRisk.hat v_ContinuousLinearMap r r_1 h… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `Matrix` | ∑ j, (v_Matrix * v_Matrix_1) v_Fin j ^ 2 = ∑ j, (v_Matrix… | `f99dec13` | 6 | — | 0 |
| `ctx_training_dynamics` | `Measurable` | Measurable (OpenTheory.TrainedRidge.normalizedLoss r r_1 … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `Measurable` | Measurable f | `da1079e1` | 3 | — | 0 |
| `ctx_training_dynamics` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (fun z => ‖OpenTheory.MLPFixedDe… | `677d4bfb` | 0 | — | 0 |
| `ctx_training_dynamics` | `Module.finrank` | Module.finrank ℝ ↥(↑(OpenTheory.KernelRidge.kernelOp v_Co… | `9a4a60d6` | 2 | — | 0 |
| `ctx_training_dynamics` | `Nat.iterate` | \|g k - f^[k] (g 0)\| ≤ ↑k * r | `3a2864bc` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖g k_1 - f^[k_1] (g 0)‖ ≤ r_1 / (1 - r) | `621eab9d` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖g k_1 - f^[k_1] (g 0)‖ ≤ ↑k_1 * r | `30731c57` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖f k_3‖ ≤ r_1 / √(↑k_2 * r) | `c719115e` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖v_Parameters_1‖ ≤ r_1 / √(↑k_2 * r) | `7632e630` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_1 f - f… | `bab688fe` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `c4498939` | 30 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.multiHeadOutput f f_2 f_3 f… | `1416b6fb` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `194901a4` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput (OpenTheory.InContextRetr… | `8fce06d2` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.initialOutput v_TwoLayerNet ℓ … | `8a9718dd` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.JointPLConvergence.unregGrad v_TwoLayerNet ℓ … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ∫ (z : OpenTheory.Parameters k_1), ‖(OpenTheory.RidgeRisk… | `55f0157b` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.postAttentionBlock f x (Ope… | `48a47bd5` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPBatchTrajectory.batchShiftEnvelop… | `bf6f3ba7` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `c5a3d7de` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖v_ContinuousLinearMa… | `c26ae417` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.ablatedMultiHeadOutput (f x… | `6de19406` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_2 f - O… | `81192059`, `079407df` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `efd42b52` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `cd9b56f2` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchStep v_TwoLa… | `24f1b4ef` | 4 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_3… | `efb42fc3` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.features (OpenTheory.MLPTrajec… | `9e48b187` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.RidgeRisk.ridgeSolution (OpenTheory.MLPFixedD… | `efa6d8d1` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput (OpenTheory.InContextRetr… | `b8abc42f` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `21d62dac` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_2 f - O… | `54db3fac`, `0c382c11` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchBounds.output v_TwoLayerNet ℓ v_Matri… | `75dfc129` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.flatten v_Matrix‖ ^ 2 = ∑ i, ∑… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | 0 ≤ ∑ h ∈ v_Finsetᶜ, ‖f h‖ * g h | `11bbd6b3` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPContractive.uniformShiftEnvelope … | `3b4a3d4c` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPContractive.uniformShiftEnvelope … | `3b4a3d4c` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ∫ (z : OpenTheory.Parameters k_1), ‖v_ContinuousLinearMap… | `cf6c1508` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPBatchTrajectory.batchShiftEnvelop… | `bf6f3ba7` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖(OpenTheory.RidgeRisk.hat v_ContinuousLinearMap r r_1 hc… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖v_ContinuousLinearMa… | `2ba718e2` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.postAttentionBlock f x (Ope… | `7e92d8e5` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `4423e469` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.linearBatchStep v_TwoLayer… | `1c9ca173` | 10 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖f z - v_ContinuousLi… | `1994d9cb` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.residualTrajectory k_1 (f v… | `6bb916fe` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPEndpoint.jacobian v_TwoLayerNet f‖ ^ 2 = O… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.residualTrajectory k f x - … | `403f8755` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `dd9deaac` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `eebd93f3` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `5f0436fb` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `e502618a` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPLocalSharpness.stepRemainder v_TwoLayerNet… | `9f0e1972` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_1 f - f… | `48341922` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `9c48ac2a` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖(OpenTheory.MLPBatchTrajectory.batchDesign v_TwoLayerNet… | `4bf7b69f` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖r_1 • v_ContinuousLinearMap ((OpenTheory.RidgeRisk.hessi… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖(OpenTheory.KernelRi… | `2ba718e2` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `d59ca785` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `09ab8490` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_1 f - f… | `e0b182d3` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `08c134cb` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.design (OpenTheory.MLPTrajecto… | `435b46c4` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_4… | `39c0146c` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.features v_TwoLayerNet f‖ ≤ √↑… | `5eb647c4` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.design v_TwoLayerNet ℓ‖ ≤ √↑k_… | `4bf7b69f` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `c8951c55` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput (OpenTheory.InContextRetr… | `cb7bd088` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `6c5af7ae` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `c0612670` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.headContribution f g f_2 f_… | `1b5b13cf` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_3… | `74ee1878` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory v… | `d0f2210b` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchStep v_TwoLa… | `d7b90c57` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `4bf7b69f` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory v… | `09ab8490` | 0 | `448c1d8e` | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_2), ‖OpenTheory.MLPFixedD… | `677d4bfb` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖(ContinuousLinearMap.adjoint (OpenTheory.MLPFixedDesign.… | `50e2e99d` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ∫ (z : OpenTheory.Parameters k_1), ‖(OpenTheory.RidgeRisk… | `55f0157b` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖f k_3‖ ≤ r_2 / √(↑k_2 * r) ∧ ‖OpenTheory.MLPBatchTraject… | `d59ca785` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have q := Optim.GD.q r r_1 (OpenTheory.Ridge.smoothness (… | `1c9ca173` | 10 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Attention.rowOutput` | OpenTheory.Attention.rowOutput v_Tensor v_Tensor_2 f - Op… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Attention.rowOutput` | OpenTheory.Attention.rowOutput v_Tensor v_Tensor_2 f - Op… | `fe728d55` | 5 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.ablateSingleHead` | OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_3 … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | v_ContinuousLinearMap (OpenTheory.AttentionAblation.ablat… | `34139e6a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | (∀ (z : γ), v_ContinuousLinearMap (OpenTheory.AttentionAb… | `7590f634` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.ablatedMultiHeadOutput` | OpenTheory.AttentionAblation.multiHeadOutput f g f_2 f_3 … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.headContribution` | OpenTheory.AttentionAblation.headContribution f g f_2 f_3… | `c3421215` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | (OpenTheory.AttentionAblation.residualPerturbationEnvelop… | `0ba2a9f7` | 37 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | 0 ≤ OpenTheory.AttentionAblation.residualPerturbationEnve… | `f9add575` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | OpenTheory.AttentionAblation.residualPerturbationEnvelope… | `1d0860b7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionAblation.residualPerturbationEnvelope` | (OpenTheory.AttentionAblation.residualPerturbationEnvelop… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | 0 ≤ OpenTheory.AttentionLogitStability.weightL1Diff v_Ten… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `214f0b05` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.AttentionLogitStability.weightL1Diff` | OpenTheory.AttentionLogitStability.weightL1Diff v_Tensor … | `a7a41842` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.archComplexity` | OpenTheory.ConvolutionalGeneralization.archComplexity (k … | `19b701bb` | 0 | `f66320ec`, `bdaa0aa7`, `85db51f0` | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.archComplexity` | OpenTheory.ConvolutionalGeneralization.archComplexity k ↑… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convAtDisplacement` | OpenTheory.ConvolutionalGeneralization.convAtDisplacement… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convAtDisplacement` | OpenTheory.ConvolutionalGeneralization.convAtDisplacement… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convAtDisplacement` | OpenTheory.ConvolutionalGeneralization.convAtDisplacement… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | \|∑ ch, v_ConvNet.α ch * OpenTheory.ConvolutionalGenerali… | `bba5f756` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | OpenTheory.ConvolutionalGeneralization.convFeatureMap v_C… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | OpenTheory.ConvolutionalGeneralization.convFeatureMap v_C… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convFeatureMap` | OpenTheory.ConvolutionalGeneralization.convFeatureMap v_C… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convForward` | \|OpenTheory.ConvolutionalGeneralization.convForward (Ope… | `e39a870f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convForward` | OpenTheory.ConvolutionalGeneralization.convForward v_Conv… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | OpenTheory.ConvolutionalGeneralization.convLossLipConst k… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | 0 ≤ OpenTheory.ConvolutionalGeneralization.convLossLipCon… | `3e4b2fd7` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | OpenTheory.ConvolutionalGeneralization.convLossLipConst k… | `17f49800` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convLossLipConst` | OpenTheory.ConvolutionalGeneralization.convLossLipConst k… | `6bfcaff1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convParamLoss` | \|OpenTheory.ConvolutionalGeneralization.convParamLoss v_… | `88612dec` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convPreShift` | \|OpenTheory.ConvolutionalGeneralization.convPreShift (Op… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convPreactivation` | OpenTheory.ConvolutionalGeneralization.convPreactivation … | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convPreactivation` | OpenTheory.ConvolutionalGeneralization.convPreactivation … | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.cyclicPatch` | OpenTheory.ConvolutionalGeneralization.cyclicPatch f g v_… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.cyclicPatch` | OpenTheory.ConvolutionalGeneralization.cyclicPatch f (Ope… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.flattenConv` | OpenTheory.ConvolutionalGeneralization.flattenConv (OpenT… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | OpenTheory.ConvolutionalGeneralization.patchEnergy f g v_… | `0279740d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | OpenTheory.ConvolutionalGeneralization.patchEnergy f g v_… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.patchEnergy` | 0 ≤ OpenTheory.ConvolutionalGeneralization.patchEnergy f … | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.spatialShift` | OpenTheory.ConvolutionalGeneralization.spatialShift v_Fin… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.spatialShift` | OpenTheory.ConvolutionalGeneralization.spatialShift v_Fin… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.spatialShift` | OpenTheory.ConvolutionalGeneralization.spatialShift 0 f =… | `8495d7c4` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.unflattenConv` | OpenTheory.ConvolutionalGeneralization.unflattenConv (v_P… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.unflattenConv` | OpenTheory.ConvolutionalGeneralization.unflattenConv (Ope… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.DeepResidualScaling.deepResidual` | OpenTheory.DeepResidualScaling.deepResidual 0 f r g = g | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.DeepResidualScaling.deepResidual` | (OpenTheory.DeepResidualScaling.deepResidual k_1 f r fun … | `4972a8d9` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.DeepResidualScaling.deepResidual` | OpenTheory.DeepResidualScaling.deepResidual (k_1 + 1) f r… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.DeepResidualScaling.one_add_div_pow_le_exp` | (1 + r / ↑k) ^ k ≤ Real.exp r | `f07001f2` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.EmpiricalRisk` | OpenTheory.EmpiricalRisk v_Sample (f r_2) ≤ r + Real.exp … | `a92f12db` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.inputEnergy` | 0 ≤ OpenTheory.FeatureStep.inputEnergy f | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.outputResidual` | \|OpenTheory.FeatureStep.outputResidual (OpenTheory.MLPTr… | `be657466` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `e01efd5f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | ∑ i, v_TwoLayerNet.W₂ 0 i * deriv v_TwoLayerNet.act.σ (Op… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.MLPTraje… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `a7d3f837` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `f2851cb6` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `b3cd079f` | 6 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | r_1 ^ 3 ≤ \|OpenTheory.FeatureStep.preactivation (OpenThe… | `9c4ad0dc` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.replaceEntry` | OpenTheory.FeatureStep.replaceEntry v_TwoLayerNet v_Fin v… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | v_ICLRegime.WStar = (↑v_ICLRegime.N / (↑v_ICLRegime.N + ↑… | `247d7c7d` | 0 | `4f6f2813` | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | v_ICLRegime.popGDTraj r k - v_ICLRegime.WStar = -((1 - 2 … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.cEff` | 0 < v_ICLRegime.cEff | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.cEff` | v_ICLRegime.alphaStar * v_ICLRegime.cEff = 1 | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.cEff` | 1 ≤ v_ICLRegime.cEff | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.quadLoss` | v_ICLRegime.quadLoss v_Matrix = v_ICLRegime.optMSE + v_IC… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.σ₂` | 0 < ↑v_ICLRegime.N + ↑v_ICLRegime.d + v_ICLRegime.κ₄ - 2 … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLScaleBase.σ₂` | Filter.Tendsto (fun N => if hN : 1 ≤ N then ↑N * (v_ICLSc… | `a6bffaa4` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.decodeLinAttn` | (OpenTheory.Generative.ICLLinearAttentionGD.decodeLinAttn… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.empRidgeGrad` | OpenTheory.Generative.ICLLinearAttentionGD.empRidgeGrad f… | `b78c99d1` | 49 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.empRidgeGrad` | OpenTheory.Generative.ICLLinearAttentionGD.empRidgeGrad f… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.empRidgeLoss` | OpenTheory.Generative.ICLLinearAttentionGD.empRidgeLoss f… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobInner` | OpenTheory.Generative.ICLLinearAttentionGD.frobInner ((Op… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobInner` | OpenTheory.Generative.ICLLinearAttentionGD.frobInner v_Ma… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq (Op… | `c45e76f0` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq (r … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq ((O… | `b78c99d1` | 49 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq v_M… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq (Op… | `ec2583b5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq (v_… | `072ac622` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | 0 ≤ OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.empRidgeLoss f… | `b78c99d1` | 49 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq 1 =… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq v_M… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.gaussHermite6` | ∑ k, OpenTheory.Generative.ICLLinearAttentionGD.gaussHerm… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE v_Is… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE v_Is… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.iclPromptLoss` | \|OpenTheory.Generative.ICLLinearAttentionGD.iclPromptLos… | `49952fa0` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.iclPromptLoss` | OpenTheory.Generative.ICLLinearAttentionGD.iclPromptLoss … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred v_… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred (r… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Generative.ICLLinearAttentionGD.updateEntry` | OpenTheory.Generative.ICLLinearAttentionGD.updateEntry v_… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.bilinearScore` | OpenTheory.InContextRetrieval.bilinearScore r (ℓ v_Fin) ℓ… | `efb305a8` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.bilinearScore` | OpenTheory.InContextRetrieval.bilinearScore r (fun l => f… | `268747dc` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.bilinearScore` | OpenTheory.InContextRetrieval.bilinearScore r (fun l => f… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.exp_neg_trajectory_margin_eq` | Real.exp (-(r + ↑k * r_1 * r_2)) = Real.exp (-r) * Real.e… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.iclRowWeights` | OpenTheory.InContextRetrieval.iclRowWeights (OpenTheory.G… | `56782b3a` | 0 | `4f6f2813` | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreStep` | OpenTheory.InContextRetrieval.scoreStep r f g v_Fin_1 ≤ O… | `01799d28` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreTrajectory` | OpenTheory.InContextRetrieval.scoreTrajectory r f ℓ k_1 v… | `7016120f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreTrajectory` | OpenTheory.InContextRetrieval.scoreTrajectory r f ℓ 0 = f | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreTrajectory` | OpenTheory.InContextRetrieval.scoreTrajectory r f ℓ (k_1 … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.feature_learning_contraction_rate_strict_improvement` | 1 - r_1 ^ 2 / ↑k / r_2 < 1 - r ^ 2 / ↑k / r_2 ∧ (1 - r_1 … | `fafe3742` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.joint_vs_single_layer_contraction_strict_improvement` | 1 - (r ^ 2 + r_1 ^ 2) / ↑k / r_2 < 1 - r ^ 2 / ↑k / r_2 ∧… | `24ded471` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregGrad` | OpenTheory.JointPLConvergence.unregGrad v_TwoLayerNet ℓ v… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | 2 * ((r ^ 2 + r_1 ^ 2) / ↑k_2) * OpenTheory.JointPLConver… | `621c9983` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | 0 ≤ OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `c5a3d7de` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet ℓ v_… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have r_u := OpenTheory.MLPBatchTrajectory.batchOutput v_T… | `f6f9254b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet ℓ v_… | `b6597137` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `76acf621` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet ℓ v_… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | OpenTheory.JointPLConvergence.unregMSE v_TwoLayerNet ℓ v_… | `afdda243` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | 2 * (r ^ 2 / ↑k_2) * OpenTheory.JointPLConvergence.unregM… | `7ad7da8f` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.KernelRidge.kernelHessian` | (OpenTheory.KernelRidge.kernelInv v_ContinuousLinearMap r… | `f9447632` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.KernelRidge.kernelInv` | (OpenTheory.KernelRidge.kernelHessian v_ContinuousLinearM… | `f9447632` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.KernelRidge.kernelInv` | (OpenTheory.KernelRidge.kernelInv v_ContinuousLinearMap r… | `f9447632` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.KernelRidge.kernelSmoother` | OpenTheory.KernelRidge.kernelSmoother v_ContinuousLinearM… | `9910f5d5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have g := OpenTheory.MLPLocalSharpness.batchGrad v_TwoLay… | `f845def5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have u := OpenTheory.MLPBatchTrajectory.nonlinearBatchTra… | `2a92e2bc` | 0 | `1841fc41` | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | 0 ≤ OpenTheory.LocalSharpnessDescent.batchRegularizedObje… | `3847fbd1` | 74 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `f845def5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `4423e469` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `afdda243` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have u := OpenTheory.MLPBatchTrajectory.nonlinearBatchTra… | `b3bc332d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `8278c809` | 4 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have S_loc := OpenTheory.MLPLocalSharpness.mlpLocalSharpn… | `20a0d949` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.pl_trajectory_geometric_convergence` | f (g k) - r ≤ (1 - r_1 / r_2) ^ k * (f (g 0) - r) | `40352791` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `9a4a60d6` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | 0 ≤ OpenTheory.LocalSharpnessDescent.stepProgress r r_1 r… | `853cd9ed` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `000212ff` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `6b727d9b` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `f25b7f18` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress r r_1 r_2 ≤… | `2947f399` | 21 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchDesign` | OpenTheory.MLPBatchTrajectory.batchDesign v_TwoLayerNet ℓ… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchGrowth` | 1 ≤ OpenTheory.MLPBatchTrajectory.batchGrowth k k_1 r r_1… | `86b5a0e5` | 16 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchOutput` | OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet ℓ… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchOutput` | OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet ℓ… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchOutput` | OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet ℓ… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.batchOutput` | OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet ℓ… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.linearBatchStep` | OpenTheory.MLPBatchTrajectory.linearBatchStep v_TwoLayerN… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.linearBatchStep` | OpenTheory.MLPBatchTrajectory.nonlinearBatchStep v_TwoLay… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.nonlinearBatchStep` | OpenTheory.MLPBatchTrajectory.nonlinearBatchStep v_TwoLay… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory` | OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory v_… | `09ab8490` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.unflatten` | OpenTheory.MLPBatchTrajectory.unflatten 0 = 0 | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.unflatten` | OpenTheory.MLPBatchTrajectory.unflatten (v_Parameters + v… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.unflatten` | ∑ i, ∑ j, OpenTheory.MLPBatchTrajectory.unflatten v_Param… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPBatchTrajectory.unflatten` | OpenTheory.MLPBatchTrajectory.unflatten (OpenTheory.MLPFi… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.kernel` | 0 ≤ OpenTheory.MLPComparison.kernel v_TwoLayerNet f | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.kernel` | \|OpenTheory.MLPComparison.crossKernel v_TwoLayerNet f v_… | `54161304` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.linearPrediction` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `0d20ffd1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.linearPrediction` | have D := ↑k_2 * (r_1 * r_5 * r_3 * r_4 * OpenTheory.Feat… | `1fb8af2e` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.predictionStep` | \|OpenTheory.MLPComparison.predictionStep v_TwoLayerNet f… | `5ede021b` | 5 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.predictionStep` | OpenTheory.MLPTrajectory.linearizedForward v_TwoLayerNet … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearRate` | OpenTheory.MLPContractive.nonlinearRate k k_1 r r_1 r_2 r… | `e30abcd6` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearRate` | OpenTheory.MLPContractive.nonlinearRate k k_1 r r_1 r_2 r… | `1a8442a7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearRate` | 0 ≤ OpenTheory.MLPContractive.nonlinearRate k k_1 r_1 r r… | `9c98833e` | 12 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearStepConst` | 0 ≤ OpenTheory.MLPContractive.nonlinearStepConst k k_1 r … | `86b5a0e5` | 16 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.uniformNormEnvelope` | 0 ≤ OpenTheory.MLPContractive.uniformNormEnvelope k k_1 r… | `fac4d53c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.uniformResidualEnvelope` | 0 ≤ OpenTheory.MLPContractive.uniformResidualEnvelope k k… | `fac4d53c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.uniformShiftEnvelope` | 0 ≤ OpenTheory.MLPContractive.uniformShiftEnvelope k k_1 … | `fac4d53c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | Filter.Tendsto (OpenTheory.MLPComparison.linearPrediction… | `b17a7630` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | OpenTheory.MLPComparison.predictionStep v_TwoLayerNet f r… | `b14ac059` | 14 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | \|OpenTheory.MLPComparison.linearPrediction v_TwoLayerNet… | `b14ac059` | 14 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | have D := ↑k_2 * (r_1 * r_5 * r_3 * r_4 * OpenTheory.Feat… | `854020f9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | \|v_TwoLayerNet.forward f - OpenTheory.MLPEndpoint.endpoi… | `601473ec` | 41 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `a6e608af` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.ridgeWeights` | (OpenTheory.MLPEndpoint.design v_TwoLayerNet f) (OpenTheo… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPFixedDesign.design` | OpenTheory.MLPFixedDesign.design (OpenTheory.MLPTrajector… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPFixedDesign.flatten` | OpenTheory.MLPFixedDesign.flatten 0 = 0 | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPFixedDesign.flatten` | OpenTheory.MLPFixedDesign.flatten (OpenTheory.MLPBatchTra… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPFixedDesign.initialOutput` | OpenTheory.MLPFixedDesign.initialOutput (OpenTheory.MLPTr… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | 0 < OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 … | `f5c3534f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | 0 < OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 … | `0cd46acf` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | r ≤ OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 … | `9d1172ae` | 14 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 r r_… | `da448678` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpLocalSharpness` | OpenTheory.MLPLocalSharpness.mlpLocalSharpness k k_1 r r_… | `e30abcd6` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpOutputCurv` | 0 ≤ OpenTheory.MLPLocalSharpness.mlpOutputCurv k k_1 r r_… | `3e4b2fd7` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPLocalSharpness.mlpOutputLip` | 0 ≤ OpenTheory.MLPLocalSharpness.mlpOutputLip k k_1 r r_1… | `3e4b2fd7` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPResidual.growth` | 1 ≤ OpenTheory.MLPResidual.growth k r r_1 r_2 r_3 | `86b5a0e5` | 16 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.atDisplacement` | OpenTheory.MLPTrajectory.atDisplacement (OpenTheory.MLPTr… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.atDisplacement` | OpenTheory.MLPTrajectory.atDisplacement (OpenTheory.MLPTr… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.atDisplacement` | OpenTheory.MLPTrajectory.atDisplacement (OpenTheory.MLPTr… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `3d312eef` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | OpenTheory.MLPTrajectory.linearizedForward v_TwoLayerNet … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | OpenTheory.MLPTrajectory.linearizedForward v_TwoLayerNet … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `b697b42e` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPBatchT… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPTrajec… | `43c7f662` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPTrajecto… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPBatchT… | `09ab8490` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPBatchT… | `5f0436fb` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPTrajec… | `6254102b` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.preShift` | \|OpenTheory.MLPTrajectory.preShift (OpenTheory.MLPBatchT… | `aa173e38` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.regularizedStep` | v_TwoLayerNet.W₁ v_Fin v_Fin_1 + OpenTheory.MLPTrajectory… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MuPScaling.input_dim_pos` | 0 < ↑k | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | OpenTheory.MultiStepSpectralBias.modeAmpCont r r_2 r_3 ≤ … | `ace61c80` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | 0 < OpenTheory.MultiStepSpectralBias.modeAmpCont r r_1 r_2 | `b14ac059` | 14 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | OpenTheory.MultiStepSpectralBias.modeAmpCont r r_1 r_3 ≤ … | `b46c8a3c` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | 0 ≤ OpenTheory.MultiStepSpectralBias.modeAmpCont r r_1 r_2 | `28758474` | 73 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | OpenTheory.MultiStepSpectralBias.modeAmpCont r 0 r_1 = r_1 | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | OpenTheory.MultiStepSpectralBias.modeAmpDisc r r_1 k r_3 … | `4ea30967` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | r_2 < OpenTheory.MultiStepSpectralBias.modeAmpDisc r r_1 … | `cad6bc2f` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | OpenTheory.MultiStepSpectralBias.modeAmpDisc r r_1 0 r_2 … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | OpenTheory.MultiStepSpectralBias.modeAmpDisc r r_1 (k + 1… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpDisc` | r_2 < r_3 ∧ 1 - r_3 ^ 2 / ↑k_1 / r_4 < 1 - r_2 ^ 2 / ↑k_1… | `a447847a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.multistep_kernel_strict_growth` | r_2 < r_3 | `e89740fd` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `221908a1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `0c1010b3` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `3995465f` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `25d8006e` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `0f27eaa2` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun z => ‖OpenTheory.Attenti… | `49b00108` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | have rad := OpenTheory.MLPContractive.uniformNormEnvelope… | `f8cdae5b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress (fun x => … | `c55acafe` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress (OpenTheor… | `c55acafe` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress (fun x => … | `9a4a60d6` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress f g v_Para… | `1210b5bb` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.coordProgress` | OpenTheory.PreconditionedDescent.coordProgress (OpenTheor… | `1210b5bb` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.l1Norm` | 0 ≤ OpenTheory.PreconditionedDescent.l1Norm v_Parameters | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.optimalDiagStep` | OpenTheory.PreconditionedDescent.optimalDiagStep f v_Fin … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (g k_1) - r ≤ (1 - r_1) ^ k_1 * (f (g 0) - r) | `94a69100` | 0 | `5f8b174e` | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (OpenTheory.PreconditionedDescent.preconditionedStep (O… | `3bda83b1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (OpenTheory.PreconditionedDescent.preconditionedStep (O… | `62fe32de` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (OpenTheory.PreconditionedDescent.preconditionedStep g … | `82233c4c` | 0 | `4f6f2813` | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.realSign` | r * OpenTheory.PreconditionedDescent.realSign r = \|r\| | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.realSign` | OpenTheory.PreconditionedDescent.realSign r * r = \|r\| | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.realSign` | 0 ≤ OpenTheory.PreconditionedDescent.realSign r ^ 2 | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.realSign` | OpenTheory.PreconditionedDescent.realSign r ^ 2 ≤ 1 | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress r v_Pa… | `60cd5367` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress r v_Pa… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.coordProgress (OpenTheor… | `de8334f2` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress r v_Pa… | `e9397bed` | 0 | `4f6f2813` | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress r v_Pa… | `bfd087ff` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.signStep` | OpenTheory.PreconditionedDescent.signStep r v_Parameters … | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.signStep` | f (OpenTheory.PreconditionedDescent.signStep r v_Paramete… | `df9b8ca2`, `4f86fef9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.signStep` | f (OpenTheory.PreconditionedDescent.signStep (OpenTheory.… | `b41b6974` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.grad` | OpenTheory.Ridge.grad v_ContinuousLinearMap v_Parameters … | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.hessian` | (OpenTheory.RidgeRisk.hessianInv v_ContinuousLinearMap r … | `f9447632` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.objective` | ∃ w, (∀ (v : OpenTheory.MLPEndpoint.TangentParameters k k… | `601473ec` | 41 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.objective` | OpenTheory.Ridge.objective v_ContinuousLinearMap v_Parame… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.degreesOfFreedom` | OpenTheory.RidgeRisk.degreesOfFreedom v_ContinuousLinearM… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.degreesOfFreedom` | 0 ≤ OpenTheory.RidgeRisk.degreesOfFreedom v_ContinuousLin… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.hat` | OpenTheory.RidgeRisk.hat v_ContinuousLinearMap r r_1 hc h… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.hessianInv` | (OpenTheory.Ridge.hessian v_ContinuousLinearMap r r_1) ((… | `f9447632` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.hessianInv` | (OpenTheory.RidgeRisk.hessianInv v_ContinuousLinearMap r … | `f9447632` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | v_ContinuousLinearMap (OpenTheory.RidgeRisk.ridgeSolution… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | (OpenTheory.Ridge.hessian v_ContinuousLinearMap r r_1) (O… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | ∃ uStar, uStar = OpenTheory.RidgeRisk.ridgeSolution (Open… | `953f5df3` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | v_ContinuousLinearMap (OpenTheory.RidgeRisk.ridgeSolution… | `82757645` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | v_ContinuousLinearMap (OpenTheory.RidgeRisk.ridgeSolution… | `29b7d208` | 26 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | ∃ xStar, xStar = OpenTheory.RidgeRisk.ridgeSolution v_Con… | `6db8fac1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization` | ∃ C, 0 < C ∧ ∀ (P : MeasureTheory.Measure ((Fin k → ℝ) × … | — | 0 | — | 1 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.bulk` | 0 < ↑k ∧ 1 < (1 + r * v_SpectralGap.leading) / (1 + r * v… | `6a1c5796` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.bulk` | ((1 + r * v_SpectralGap.leading) / (1 + r * v_SpectralGap… | `016b1295` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.bulk` | 1 + r * v_SpectralGap.gap / (1 + r * v_SpectralGap.bulk) … | `b78c99d1` | 49 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 1 - r_2 / r_1 * Real.exp (-2 * v_SpectralGap.gap * r) ≤ O… | `4bf8bb97` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 1 - r_2 / r_1 * Real.exp (-2 * v_SpikedModel.gap.gap * r)… | `e88372fb` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 0 < 2 * v_MuPScaling.lr_W1 * v_SpectralGap.gap ∧ 1 - r_2 … | `c41b8f90` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | r_4 * r_1 ≤ Real.exp (-2 * v_SpectralGap.gap * r) * (r_3 … | `7a548f1c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | r_4 / r_3 ≤ r_2 / r_1 * Real.exp (-2 * v_SpectralGap.gap … | `7a548f1c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.leading` | 0 < v_SpectralGap.leading | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.leading` | 1 - r_2 / r_1 * ((1 + r * v_SpectralGap.bulk) / (1 + r * … | `6a1c5796` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.leading` | r_4 / r_3 ≤ r_2 / r_1 * ((1 + r * v_SpectralGap.bulk) / (… | `016b1295` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | (OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerNet… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `1877803f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `fa280e69` | 7 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `936b02db` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `af40edb9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.boundedSet` | MeasurableSet (OpenTheory.TrainedRidge.boundedSet k r r_1) | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.normalizedLoss` | OpenTheory.TrainedRidge.normalizedLoss r r_1 r_2 v_Parame… | `800a989c` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.normalizedLoss` | \|OpenTheory.TrainedRidge.normalizedLoss r r_1 r_2 v_Para… | `7bfd5102` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.normalizedLoss` | 0 ≤ OpenTheory.TrainedRidge.normalizedLoss r r_1 r_2 v_Pa… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrainedRidge.normalizedLoss` | OpenTheory.TrainedRidge.normalizedLoss r r_1 r_2 v_Parame… | `800a989c` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.paramLoss` | \|OpenTheory.TrajectoryGeneralization.paramLoss v_TwoLaye… | `ffbe6dde` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.paramLoss` | \|OpenTheory.TrajectoryGeneralization.paramLoss v_TwoLaye… | `c07305ef` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | ∃ models, (∀ g ∈ models, g ∈ OpenTheory.TrajectoryGeneral… | `1333abf7` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.ConvolutionalGeneralization.convLoss… | `66fc4f00` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.TrajectoryGeneralization.paramLossLi… | `667ffb7f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.ConvolutionalGeneralization.convLoss… | `04730528` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.TrajectoryGeneralization.paramLossLi… | `7f65518a` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | ∃ models, (∀ g ∈ models, g ∈ OpenTheory.TrajectoryGeneral… | `e40299a0` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TransformerGeneralization.transformerParamLoss` | \|OpenTheory.TransformerGeneralization.transformerParamLo… | `6b587e52` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.act` | ∃ m net, net.act = v_ActivationFunction ∧ OpenTheory.empi… | `ca480a55` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.act` | ∃ net, net.act = v_ActivationFunction ∧ (∀ (j : Fin k_1),… | `ad2fd94d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.act` | (OpenTheory.subspaceLiftNet v_SpikedModel v_TwoLayerNet).… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.act` | ∃ m net, net.act = v_ActivationFunction ∧ OpenTheory.empi… | `76537d48` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | v_TwoLayerNet.forward f = ∑ i, v_TwoLayerNet.W₂ 0 i * v_T… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | v_TwoLayerNet.forward f = ∑ k_2, v_TwoLayerNet.W₂ 0 k_2 *… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | ∃ C, \|v_TwoLayerNet.forward f - v_TwoLayerNet.forward g\… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | (v_TwoLayerNet.forward fun x => 0) = (∑ k_2, v_TwoLayerNe… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `5eb647c4` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | (OpenTheory.subspaceLiftNet v_SpikedModel v_TwoLayerNet).… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | \|v_TwoLayerNet.forward f - v_TwoLayerNet.forward g\| ≤ (… | `6d91d838` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `5ed860b5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | have S := \|v_TwoLayerNet.forward f - r\| + r_6; have R :… | `a3da1058` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.alignment` | 0 ≤ OpenTheory.alignment v_Matrix v_Matrix_1 | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.alignment` | OpenTheory.alignment v_Matrix v_Matrix_1 ≤ 1 | `f99dec13` | 6 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.dotProduct` | OpenTheory.dotProduct f g ≤ OpenTheory.l2Norm f * OpenThe… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.empiricalApproxError` | OpenTheory.empiricalApproxError (OpenTheory.subspaceLiftN… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.empiricalApproxError` | OpenTheory.empiricalApproxError v_TwoLayerNet (fun x => f… | `891b6130` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.empiricalApproxError` | OpenTheory.empiricalApproxError v_TwoLayerNet f v_Sample … | `de7cb0b6` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix - v_Matrix * v_Matrix_1)… | `f99dec13` | 6 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix - v_Matrix * v_Matrix_1)… | `56a384bf` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix * v_Matrix_1) ≤ OpenTheo… | `f99dec13` | 6 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧ r / (r + r_1) ≤ Ope… | `1e816fad` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | 0 ≤ OpenTheory.frobeniusSq v_Matrix | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun x => 0) = 0 | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.residualStep f v_R… | `4a3ab8e3` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm f - OpenTheory.l2Norm g ≤ OpenTheory.l2… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => f i - g i) = OpenTheory.l2Nor… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.residualStep f v_R… | `4b61a215` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.DeepResidualScalin… | `0d60a15b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.DeepResidualScalin… | `51fb28aa` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm (OpenTheory.DeepResidualScaling.deepRes… | `2adebd98` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => r * f i) = \|r\| * OpenTheory… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (1 - \|r\| * r_2) * OpenTheory.l2Norm f ≤ OpenTheory.l2No… | `ba90d074` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => f i - f_2 i) ≤ (OpenTheory.l2… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm f ^ 2 = ∑ i, f i ^ 2 | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => f i + g i) ≤ OpenTheory.l2Nor… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | ∃ lip, 0 ≤ lip ∧ lip ≤ 1 + r_1 / √↑k_1 ∧ ∀ (x y : Fin k →… | `4b61a215` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => -f i) = OpenTheory.l2Norm f | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.residualStep f v_R… | `4c76869a` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun i => OpenTheory.DeepResidualScalin… | `a4b2a108` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | 0 ≤ OpenTheory.l2Norm f | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg ℓ f v_TwoLayerNet.forward\| ≤ … | `eb510b1e` | 12 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.residualStep` | OpenTheory.residualStep f v_ResidualBranch r = fun i => f… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.subspaceLiftWeights` | ∑ j, OpenTheory.subspaceLiftWeights hk v_Matrix v_Fin j *… | `17555709` | 0 | — | 0 |
| `ctx_training_dynamics` | `StatLean.StatisticalLearning.empRisk` | StatLean.StatisticalLearning.empRisk (OpenTheory.TrainedR… | `024be25c` | 0 | — | 0 |
| `ctx_training_dynamics` | `StatLean.StatisticalLearning.risk` | ∫ (S : StatLean.StatisticalLearning.Sample α n), StatLean… | `f9f8c08f` | 0 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.Attention.rowWeights v_Tensor v_Tensor_1).get… | `ab2370d4` | 0 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.Attention.rowWeights v_Tensor v_Tensor_1).get… | `b3fdf2f7` | 3 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.InContextRetrieval.maskTensor f).getScalar v_… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | ∑ j ∈ Finset.univ.erase v_Fin, (OpenTheory.Attention.rowW… | `fb220d8d` | 3 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | 1 - (OpenTheory.Attention.rowWeights (OpenTheory.InContex… | `e33f620e` | 2 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.InContextRetrieval.scoreTensor f).getScalar v… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.InContextRetrieval.scoreTensor (OpenTheory.In… | `74a475fe` | 0 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | 1 - (OpenTheory.Attention.rowWeights (OpenTheory.InContex… | `e33f620e` | 2 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (∀ (j : Fin k), j ≠ v_Fin → (OpenTheory.Attention.rowWeig… | `dc5b0e09` | 2 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | ∑ j ∈ Finset.univ.erase v_Fin, (OpenTheory.Attention.rowW… | `aa290694` | 2 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (OpenTheory.Torch.legacyForward v_TwoLayerNet (OpenTheory… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | ∑ i, v_Parameters.ofLp i ^ 2 / (2 * r) ≤ OpenTheory.Preco… | `60cd5367` | 0 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | ∑ i, r * OpenTheory.PreconditionedDescent.realSign (v_Par… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | OpenTheory.PreconditionedDescent.signStepVec r v_Paramete… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | (OpenTheory.PreconditionedDescent.signStep r v_Parameters… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | (OpenTheory.PreconditionedDescent.preconditionedStep f v_… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | ∑ i, v_Parameters.ofLp i ^ 2 / (2 * r) < OpenTheory.Preco… | `bfd087ff` | 0 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | OpenTheory.PreconditionedDescent.coordProgress (OpenTheor… | `de8334f2` | 1 | — | 0 |
| `ctx_training_dynamics` | `WithLp.ofLp` | (OpenTheory.MLPFixedDesign.predict v_TwoLayerNet ℓ (OpenT… | `4f6f2813` | 247 | — | 0 |
| `ctx_training_dynamics` | `deriv` | \|f r_1 - f r_2 - deriv f r_2 * (r_1 - r_2)\| ≤ r * \|r_1… | `1031770a` | 0 | — | 0 |

## Multi-Polarity `(Region × Claim Template)` Generative Frontier Grid

*Showing 1190 boundary cells (3132 purely `inherited-proved` interior cells collapsed — see `frontier-brackets.json` for full cell index).*

| Context | Region | Claim Template | Cell Status | Proved / Inherited+ | Disproved / Inherited− | Open Conjectures |
|---|---|---|---|---:|---:|---:|
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [23d5d3] | `bridge_near_transfer` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [cc171c] | `bridge_near_transfer` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [75d16f] | `bridge_near_transfer` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (… [df5f88] | `bridge_near_transfer` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [8b440d] | `bridge_near_transfer` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStability… [5e0335] | `bridge_near_transfer` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (ω : α_5), Measurable fun p => ctx.s… [0f0046] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [f27a67] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStability… [5b8cae] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [75f7b8] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [cd61e0] | `gen_gap` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [9370a9] | `gen_gap` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (ω : α_5), OpenTheory.Generative.Cou… [9f517e] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStability… [bbef68] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) [0e7b2c] | `identifiable` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | 0 ≤ r [7963ff] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [21be0f] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) [0e7b2c] | `risk_upper` | `covered-mixed` | 6 / 0 | 1 / 0 | 0 |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStability… [732f74] | `risk_upper` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | LipschitzWith 1 f ∧ 0 < r ∧ 1 ≤ k [bcf8dc] | `risk_upper` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsFiniteMeasure P [f5fd46] | `risk_upper` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | OpenTheory.Probability.IsCoupling μ μ_… [4fb433] | `risk_upper` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | OpenTheory.Generative.CoupledStability… [86b24a] | `risk_upper` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | MeasureTheory.IsProbabilityMeasure μ [c8c431] | `risk_upper` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | MeasureTheory.Integrable (fun xy => Op… [b8ed2b] | `risk_upper` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) [0e7b2c] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [9fcec8] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | 0 < r ∧ 1 ≤ k_2 [6b4f3e] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | 0 ≤ r [7963ff] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [03fda0] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | LipschitzWith 1 f [12b04f] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | 0 < r ∧ 1 ≤ k [301d73] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (… [d450d3] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) [0e7b2c] | `transfer` | `open-frontier` | 0 / 0 | 0 / 0 | 1 |
| `ctx_depth_hierarchy` | 1 ≤ k [761a98] | `approx_error` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | r ∈ Set.Icc 0 1 [9a2160] | `approx_error` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) [e6db60] | `approx_error` | `covered-proved` | 5 / 0 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | r ∈ Set.Icc 0 1 ∧ k_1 < 2 ^ k [4794bf] | `approx_error` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | 1 ≤ k [761a98] | `bridge_whitebox` | `covered-proved` | 2 / 2 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) [e6db60] | `bridge_whitebox` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) [7d6857] | `bridge_whitebox` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) [7d6857] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationA… [96c5b2] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationA… [d26fb6] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | ∀ j < k, f_4 j ≤ 1 ∧ ∀ (ℓ : ℕ) (u v w… [fc86f5] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ)… [8b7342] | `risk_upper` | `covered-proved` | 1 / 35 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | 1 ≤ k [761a98] | `risk_upper` | `covered-proved` | 2 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k… [e75921] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | r_2 ∈ v_Finset ∧ OpenTheory.Generative… [dda5e3] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | k_1 < k [08a647] | `risk_upper` | `covered-proved` | 2 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ ∀ (i : Fin… [914d62] | `risk_upper` | `covered-proved` | 1 / 35 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | r ∈ Set.Icc 0 1 [9a2160] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | k_1 ≤ k [1a3da4] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ… [273774] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ k_1 < k [72a13e] | `risk_upper` | `covered-proved` | 1 / 37 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ… [71009a] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | r = 1 ∨ r = -1 ∧ r_1 = 1 ∨ r_1 = -1 [6bb37b] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) [e6db60] | `risk_upper` | `covered-proved` | 32 / 0 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ 1 ≤ k [32d76e] | `risk_upper` | `covered-proved` | 2 / 37 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree [fa8899] | `risk_upper` | `covered-proved` | 3 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ OpenTheory… [95def2] | `risk_upper` | `covered-proved` | 1 / 35 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationA… [816bde] | `risk_upper` | `covered-proved` | 1 / 34 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationA… [96c5b2] | `risk_upper` | `covered-proved` | 2 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | k_2 ≤ k [a34f17] | `risk_upper` | `covered-proved` | 2 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ v_Fin_1 ≠… [c5ab6d] | `risk_upper` | `covered-proved` | 1 / 35 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationA… [6ebe87] | `risk_upper` | `covered-proved` | 1 / 34 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ k_1 ≤ k [12d338] | `risk_upper` | `covered-proved` | 2 / 36 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_Finset ≠ v_Finset_1 [a61807] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | ∀ (x : Fin k → Bool), 0 ≤ f x [3f5815] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k… [f160af] | `risk_upper` | `covered-proved` | 1 / 35 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | ∀ i ∈ v_Finset, OpenTheory.Generative.… [3a6d32] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | OpenTheory.Generative.DepthSeparationA… [11b0fc] | `risk_upper` | `covered-proved` | 1 / 34 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ v_Fin_1 ≠… [c2ef16] | `risk_upper` | `covered-proved` | 1 / 39 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | r_1 ∈ E ∧ r_3 ∈ E ∧ r_2 ∈ E ∧ OpenTheo… [f7191f] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_Finset.Nonempty [c30d2e] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧… [5e2633] | `sample_complexity` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_depth_hierarchy` | ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3… [7910ae] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) [b7fa9a] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | NeZero k [034fff] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | OpenTheory.Generative.GuardedSymmetric… [661ea7] | `identifiable` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ∀ (i : α), ProbabilityTheory.IsMarkovK… [23bfaf] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | E ⊆ E_1 [572acf] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ∀ (b : Fin k → Bool), ∃ h ∈ v_Finset,… [591e95] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | MeasureTheory.IsProbabilityMeasure P ∧… [7558b1] | `risk_upper` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) [b7fa9a] | `risk_upper` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | OpenTheory.Generative.ExpandedAssumpti… [03724b] | `risk_upper` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ctx.adaptLaw = ctx.pretrainSetting.law [ad750f] | `risk_upper` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | ∀ (j : Fin (n / k)), MeasureTheory.Mea… [686132] | `risk_upper` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | v_Finset.Nonempty [00cdbf] | `risk_upper` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | OpenTheory.Assumptions.Sampling.IID P… [0d623f] | `risk_upper` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_expanded_assumptions` | MeasureTheory.IsProbabilityMeasure P [c82689] | `risk_upper` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_feature_learning` | ⊤ (empty assumptions) [732a18] | `identifiable` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ u ∈ v_Finset_1, (g u).totalDegree <… [9599fa] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_2 ∧ r + r_2 ≤ r_1 ∧ 0 ≤ r ∧ 0 <… [aac4bd] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | v_EuclideanSpace ∈ v_Submodule [990859] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | ⊤ (empty assumptions) [732a18] | `minimax_lower` | `covered-mixed` | 1 / 0 | 2 / 0 | 0 |
| `ctx_feature_learning` | k_2 ≤ k [4b9911] | `minimax_lower` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | v_MvPolynomial.totalDegree < v_Finset.… [6f4d6f] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | 2 ≤ v_Finset.card [c23f5a] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix ∧… [b5234d] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | k_2 ≤ k ∧ 1 ≤ k_2 [2ac7b7] | `minimax_lower` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (t : Fin k_1), (OpenTheory.Generativ… [6ce646] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatur… [dc419a] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [740ebb] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | ⊤ (empty assumptions) [732a18] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_ActivationFunction.σ 0 = r ∧ v… [9b2f0f] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [375557] | `opt_error` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [bf729f] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [eec51b] | `opt_error` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_feature_learning` | (OpenTheory.Generative.ContinuousFeatu… [d05380] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∫ (z : α), f z ∂μ = 0 ∧ v_Fin ≠ v_Fin_… [60e26a] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 ≤ r [c22664] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTh… [a7bff4] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Gen… [0e1945] | `risk_upper` | `covered-proved` | 1 / 99 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r [9a4379] | `risk_upper` | `covered-proved` | 2 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | k_2 ≤ k_1 [ce4ee4] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (x : Fin k → ZMod 2), r_4 ≤ \|OpenTh… [2d43c8] | `risk_upper` | `covered-proved` | 1 / 100 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (j : Fin k), MeasureTheory.Integrabl… [73c516] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∑ w, g w = 1 ∧ ∑ w, g w * f_2 w ^ 2 =… [fa8605] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | (1 + r * v_SpectralGap.leading) ^ (2 *… [0d2cdc] | `risk_upper` | `covered-proved` | 1 / 100 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_2 ∧ r * r_4 ^ 2 < r_2 * r_3 ^ 2… [0b503b] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (x : Fin k → ZMod 2), \|OpenTheory.G… [ca6878] | `risk_upper` | `covered-proved` | 1 / 99 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (r_1 : Fin k_1), OpenTheory.Generati… [8512f0] | `risk_upper` | `covered-proved` | 2 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_TwoLayerNet.act.σ (OpenTheory.… [2709fc] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | Odd k_1 [4acec6] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (r : Fin k_1) (j : Fin k), \|(↑k_2)⁻… [5dc473] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_2… [04430a] | `risk_upper` | `covered-proved` | 1 / 101 | 0 / 0 | 0 |
| `ctx_feature_learning` | v_Finset.card < k_1 [d5de6b] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (x : Fin k → ZMod 2), 0 ≤ f x [13a39e] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ h ∈ v_Finset, Measurable (ℓ h) ∧ ∀ h… [00e7ad] | `risk_upper` | `covered-proved` | 1 / 100 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (x : Fin k → ZMod 2), \|f x - g x\|… [0b378c] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | r + r_2 ≠ 0 ∧ r_1 + r_2 ≠ 0 [a9125b] | `risk_upper` | `covered-proved` | 3 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | v_Fin ∈ v_Finset [fbff6e] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_2 ∧ 0 ≤ r ∧ r < r_1 ∧ r_3 ≠ 0 [d3d9d3] | `risk_upper` | `covered-proved` | 2 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | v_Fin_1 ∉ OpenTheory.Generative.Sparse… [636c01] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (j : Fin k), MeasureTheory.Integrabl… [b8a638] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | ⊤ (empty assumptions) [732a18] | `risk_upper` | `covered-proved` | 97 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (j : Fin k), MeasureTheory.Integrabl… [483494] | `risk_upper` | `covered-proved` | 1 / 101 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < OpenTheory.Generative.ContinuousFe… [510e4c] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (x : Fin k → ZMod 2), f x ≤ g x [81b678] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∃ i₀, v_TwoLayerNet.W₂ 0 i₀ ≠ 0 ∧ deri… [c3ac9c] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_1 [5013ac] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | v_MvPolynomial.totalDegree < v_Finset.… [6f4d6f] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | (OpenTheory.Generative.ContinuousFeatu… [ccc4fd] | `risk_upper` | `covered-proved` | 1 / 100 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∫ (z : α), f z ∂μ = 0 ∧ MeasureTheory.… [09b047] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | 2 ≤ v_Finset.card [c23f5a] | `risk_upper` | `covered-proved` | 2 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_2… [395fd5] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j… [34cdac] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_2… [cd5fc0] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.IsOrthoProjector v_Matrix_1 [2a45fb] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | deriv v_ActivationFunction.σ 0 = r ∧ v… [48401e] | `risk_upper` | `covered-proved` | 1 / 97 | 0 / 0 | 0 |
| `ctx_feature_learning` | 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1… [f12644] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatur… [26bdff] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | (StatLean.StatisticalLearning.sampleLa… [2bcb31] | `risk_upper` | `covered-proved` | 1 / 98 | 0 / 0 | 0 |
| `ctx_feature_learning` | ∀ (x : Fin k → ZMod 2), \|OpenTheory.G… [7284d8] | `sample_complexity` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_feature_learning` | ⊤ (empty assumptions) [732a18] | `sample_complexity` | `open-frontier` | 0 / 0 | 0 / 0 | 2 |
| `ctx_feature_learning` | OpenTheory.Generative.ContinuousFeatur… [97c182] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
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
| `ctx_generative_dro` | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenThe… [b1ae84] | `gen_gap` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_generative_dro` | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenThe… [b5c131] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.… [40914d] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | Nonempty γ ∧ Nonempty β [51ffdb] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_generative_dro` | NeZero k ∧ 2 ≤ k [a68f04] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | ⊤ (empty assumptions) [8f626b] | `identifiable` | `inherited-disproved` | 0 / 0 | 0 / 1 | 0 |
| `ctx_generative_dro` | Nonempty β [aaaa83] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | NeZero k [ba9393] | `identifiable` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
| `ctx_generative_dro` | Nonempty α ∧ MeasureTheory.IsProbabili… [d426da] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | ∀ (x_1 : α) (z : β), 0 < OpenTheory.Ge… [042c7f] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.… [a3cbf5] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | (ctx.marginalGen x).compProd κ = OpenT… [8de569] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_generative_dro` | InformationTheory.klDiv (OpenTheory.Ge… [d3d26f] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | Nonempty β ∧ ProbabilityTheory.IsMarko… [d781da] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_generative_dro` | InformationTheory.klDiv ctx.dataLaw (c… [f36c7a] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | ctx.toMetric.toMeas.dataLaw = OpenTheo… [bb1ce9] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | ∀ (x_1 : α) (z : β), 0 < OpenTheory.Ge… [52a53e] | `risk_upper` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.… [40914d] | `risk_upper` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.… [d82318] | `risk_upper` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_generative_dro` | ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenThe… [1a8515] | `risk_upper` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_generative_dro` | ⊤ (empty assumptions) [8f626b] | `risk_upper` | `covered-proved` | 3 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | Nonempty α ∧ Nonempty β ∧ MeasureTheor… [3a62e9] | `risk_upper` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_generative_dro` | MeasureTheory.IsFiniteMeasure ctx.data… [51f089] | `risk_upper` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_generative_dro` | ProbabilityTheory.IsMarkovKernel (ctx.… [7e6805] | `risk_upper` | `covered-proved` | 2 / 3 | 0 / 0 | 0 |
| `ctx_generative_dro` | Nonempty α [abfe45] | `risk_upper` | `covered-proved` | 3 / 3 | 0 / 0 | 0 |
| `ctx_generative_dro` | MeasureTheory.IsProbabilityMeasure (ct… [925b45] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_generative_dro` | ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx… [19c830] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [3674d9] | `bridge_near_transfer` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 [926132] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Ope… [c53ef2] | `gen_gap` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.Probability.IsCoupling μ μ_… [67492f] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀… [462377] | `minimax_lower` | `covered-proved` | 1 / 18 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ ∧… [4b8c6e] | `minimax_lower` | `covered-proved` | 4 / 7 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (x_2 y : α), edist x_2 y ≤ e ∧ Measu… [b5d5e2] | `minimax_lower` | `covered-proved` | 2 / 14 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ t < k, InformationTheory.klDiv ((Ope… [793ebc] | `minimax_lower` | `covered-proved` | 1 / 14 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 [d22745] | `minimax_lower` | `covered-mixed` | 0 / 6 | 1 / 0 | 0 |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ Me… [5ca786] | `minimax_lower` | `covered-proved` | 3 / 14 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (x : α), μ {x} ≠ 0 → μ_1 {x} ≠ 0 ∧ M… [87301c] | `minimax_lower` | `covered-proved` | 1 / 14 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1… [e1ba94] | `minimax_lower` | `covered-proved` | 2 / 15 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.popu… [88211a] | `minimax_lower` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable… [e9ff43] | `minimax_lower` | `covered-proved` | 1 / 14 | 0 / 0 | 0 |
| `ctx_info_theory` | ⊤ (empty assumptions) [f1aff1] | `minimax_lower` | `covered-mixed` | 6 / 0 | 0 / 1 | 0 |
| `ctx_info_theory` | ∀ (x : α), f x ≤ 1 ∧ ∀ (x : α), 0 ≤ f… [2a9787] | `minimax_lower` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.popu… [99d87b] | `minimax_lower` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.popu… [c28bf0] | `minimax_lower` | `covered-proved` | 1 / 8 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (ω : α), e ≤ f ω + g ω ∧ MeasureTheo… [f2514e] | `minimax_lower` | `covered-proved` | 1 / 14 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ Prob… [89253e] | `minimax_lower` | `covered-proved` | 1 / 11 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ Meas… [b4c81b] | `minimax_lower` | `covered-proved` | 4 / 7 | 0 / 0 | 0 |
| `ctx_info_theory` | ProbabilityTheory.IsMarkovKernel κ_1 ∧… [ffbbb0] | `minimax_lower` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ ∧ Meas… [4919b7] | `minimax_lower` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasurableSet E [d6bdda] | `minimax_lower` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure μ_1 [961cd0] | `minimax_lower` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ Me… [9fd876] | `minimax_lower` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | μ Set.univ = μ_1 Set.univ ∧ MeasureThe… [38d6cf] | `minimax_lower` | `covered-proved` | 1 / 11 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (θ : β), r ≤ f θ + g θ ∧ MeasureTheo… [624bb4] | `minimax_lower` | `covered-proved` | 1 / 16 | 0 / 0 | 0 |
| `ctx_info_theory` | μ Set.univ = μ_1 Set.univ ∧ MeasureThe… [6c3c00] | `minimax_lower` | `covered-proved` | 1 / 11 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ [ef2045] | `minimax_lower` | `covered-mixed` | 0 / 6 | 1 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1… [55b6cc] | `minimax_lower` | `covered-proved` | 1 / 14 | 0 / 0 | 0 |
| `ctx_info_theory` | InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀… [07c32f] | `minimax_lower` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1… [2f83b8] | `minimax_lower` | `covered-proved` | 8 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | Measurable f [c42928] | `minimax_lower` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (x : α), 0 ≤ f x ∧ f x ≤ r ∧ Measure… [15db36] | `minimax_lower` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasurableSet E ∧ MeasureTheory.IsFini… [663d56] | `minimax_lower` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (x : α), f x ≤ r ∧ ∀ (x : α), 0 ≤ f… [4f4d5e] | `minimax_lower` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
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
| `ctx_info_theory` | OpenTheory.Probability.tvDist (Measure… [d85e0e] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | r ∈ Set.Icc 0 1 ∧ k_1 ≤ k_2 [97b941] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.BinomialTail.binomCdf n k r… [ed0982] | `risk_upper` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ [ef2045] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.Probability.IsCoupling μ μ_… [5978de] | `risk_upper` | `covered-proved` | 1 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | NeZero k ∧ 0 ≤ r [0897b1] | `risk_upper` | `covered-proved` | 2 / 25 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.BinomialTail.count E v_Samp… [cb43c7] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1… [2f83b8] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_info_theory` | NeZero k [c7ea66] | `risk_upper` | `covered-proved` | 6 / 19 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ r <… [d73887] | `risk_upper` | `covered-proved` | 1 / 24 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Mea… [c72fd9] | `risk_upper` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_info_theory` | Measurable f ∧ Measurable g [b45a70] | `stability_robustness` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | Measurable fun p => edist p.1 p.2 ∧ Me… [2975f1] | `stability_robustness` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | LipschitzWith c f ∧ MeasureTheory.IsPr… [fd00f9] | `stability_robustness` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_info_theory` | ⊤ (empty assumptions) [f1aff1] | `stability_robustness` | `covered-proved` | 6 / 0 | 0 / 0 | 0 |
| `ctx_info_theory` | LipschitzWith c f ∧ ∀ (x : α), \|f x\|… [5f49b8] | `stability_robustness` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), edist (f z) (g z) ≤ e ∧ Mea… [5a148a] | `stability_robustness` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_info_theory` | ∀ (z : α), edist (f z) (g z) ≤ e ∧ Lip… [2d1527] | `stability_robustness` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_info_theory` | LipschitzWith c f ∧ MeasureTheory.IsPr… [c1a14b] | `stability_robustness` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | OpenTheory.Probability.IsCoupling μ μ_… [5978de] | `stability_robustness` | `covered-proved` | 2 / 6 | 0 / 0 | 0 |
| `ctx_info_theory` | LipschitzWith c f ∧ OpenTheory.Probabi… [5b7388] | `stability_robustness` | `covered-proved` | 1 / 8 | 0 / 0 | 0 |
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
| `ctx_l3_contexts` | ⊤ (empty assumptions) [8a6efd] | `approx_error` | `covered-mixed` | 15 / 0 | 0 / 1 | 0 |
| `ctx_l3_contexts` | v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 [fc1ea3] | `approx_error` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_Tensor_3 = 0 [4a29af] | `approx_error` | `covered-mixed` | 0 / 15 | 1 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Grammar.Properties.IsPositi… [efc118] | `approx_error` | `covered-proved` | 2 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_MLP.first.bias = 0 ∧ v_MLP.second.bi… [07a478] | `approx_error` | `covered-proved` | 1 / 15 | 0 / 0 | 0 |
| `ctx_l3_contexts` | v_Tensor_1 = 0 [7747fb] | `approx_error` | `covered-mixed` | 0 / 15 | 1 / 0 | 0 |
| `ctx_l3_contexts` | ⊤ (empty assumptions) [8a6efd] | `bridge_whitebox` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.OnRegion.certify v_Net v_Ru… [63a507] | `bridge_whitebox` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_l3_contexts` | Nonempty α ∧ Nonempty β ∧ MeasureTheor… [dc4087] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Generative.GuardedContamina… [b2a198] | `identifiable` | `covered-proved` | 2 / 0 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ⊤ (empty assumptions) [8a6efd] | `identifiable` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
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
| `ctx_l3_contexts` | ∃ hstar ∈ v_Finset, ∀ (t : Fin k), hst… [48aae3] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∀ (θ : α), (g θ).first.bias = 0 ∧ ∀ (θ… [fd658c] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.He… [9fd40c] | `risk_upper` | `covered-proved` | 2 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.GR… [210b0f] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.RN… [c8630d] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | ∀ (θ : α), (f_2 θ).bias = 0 ∧ ∀ (θ : α… [79d9a3] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.Assumptions.Architecture.Si… [56aee4] | `risk_upper` | `covered-proved` | 1 / 20 | 0 / 0 | 0 |
| `ctx_l3_contexts` | OpenTheory.OnRegion.certify v_Net v_Ru… [a6f8c4] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p [ca2831] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty α ∧ 0 ≤ r_1 [6a9db6] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LinearityZMod.voteRa… [936670] | `bridge_blackbox` | `covered-proved` | 1 / 24 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej μ f g < e_1 → Op… [378157] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLo… [5591af] | `bridge_blackbox` | `covered-proved` | 1 / 24 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LocalToGlobal μ_1 μ… [d10571] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∃ y, ∀ (y' : α), f y' ≤ f y [461e20] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Measurable f [320382] | `bridge_blackbox` | `covered-proved` | 4 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (f_1 : β → γ), ∃ g ∈ E, ↑{x \| f_1 x… [715dde] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLo… [9fdcc5] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory… [568544] | `bridge_blackbox` | `covered-proved` | 2 / 27 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LocalToGlobal μ μ_1… [0d8715] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LinearityZMod.rej f… [936f3e] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_Finsetᶜ.Nonempty ∧ 0 ≤ r_1 [0b4c76] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | r + r_1 ≤ (OpenTheory.Bridge.rej μ f g… [b19906] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 ≤ r_1 ∧ MeasureTheory.IsProbabilityM… [c3c122] | `bridge_blackbox` | `covered-proved` | 1 / 27 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (θ : α_3) (z : α × β), 0 ≤ s.pointLo… [3ce0ad] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (x_2 : α), x_2 + x_2 = 0 [976a44] | `bridge_blackbox` | `covered-proved` | 2 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 [73e035] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.BinomialTail.binomCdf n k r… [f75296] | `bridge_blackbox` | `covered-proved` | 1 / 24 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.IsAddHom f [274946] | `bridge_blackbox` | `covered-proved` | 3 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.distToSet μ_1 g… [90a928] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | (OpenTheory.Bridge.rej μ f g).toReal ≤… [741371] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p ∧ OpenTheory.Bridge.Linearity… [b9c7d0] | `bridge_blackbox` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p ∧ 1 / 2 < OpenTheory.Bridge.L… [90351b] | `bridge_blackbox` | `covered-proved` | 1 / 26 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.model = OpenTheory.Bridge.Demo.pairL… [6e4bdd] | `bridge_blackbox` | `covered-proved` | 1 / 26 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej μ f g = 0 ∧ 0 ≤… [9d9b6f] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.IsAddHom f… [69d944] | `bridge_blackbox` | `covered-proved` | 1 / 27 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v… [78c934] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej μ_1 f g < ENNRea… [d780ba] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Junta v_Fi… [b6508e] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (z : α × β), s.pointLoss x z = 0 ∨ s… [ae16a6] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (q : γ), f g q ∧ 0 ≤ r [7c04b6] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [90a7e6] | `bridge_blackbox` | `covered-proved` | 23 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p ∧ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 [1b1696] | `bridge_blackbox` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (x_2 : α), x_2 + x_2 = 0 ∧ 0 ≤ r_1 [c8736f] | `bridge_blackbox` | `covered-proved` | 1 / 25 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LocalToGlobal μ μ_1… [03e2b3] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty β ∧ 0 ≤ r_1 [ec6093] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (g : β), MeasurableSet (f g) [f2e45a] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (k : Fin k), ENNReal.ofReal (f_2 k +… [9e0e80] | `bridge_blackbox` | `covered-proved` | 1 / 23 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [9a7bcf] | `bridge_near_transfer` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.LocalToGlobal μ_1 μ… [d10571] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.model = OpenTheory.Bridge.Demo.parit… [edcc9d] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | e ≤ e_1 ∧ OpenTheory.Assumptions.Holds… [16371e] | `bridge_near_transfer` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.taskDist μ f g… [83727e] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | e ≤ e_1 [d63751] | `bridge_near_transfer` | `covered-proved` | 2 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | μ {ω₁ \| f ω₁ ∧ s ∉ OpenTheory.Assumpt… [8e902f] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | E.indicator 1 ∈ v_TestClass.tests ∧ Me… [0b7367] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [19287e] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Instances.P… [8fa2be] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.model = OpenTheory.Bridge.Demo.pairL… [6e4bdd] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 [fdd285] | `bridge_near_transfer` | `covered-proved` | 2 / 7 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v… [78c934] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [90a7e6] | `bridge_near_transfer` | `covered-proved` | 6 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.model = OpenTheory.Bridge.Demo.parit… [efc7ab] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | E ⊆ E_1 [b09a5b] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_TestClass.tests ⊆ v_TestClass_1.tests [80c6e7] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | μ E ≤ e ∧ MeasureTheory.IsFiniteMeasur… [104598] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | e ≠ ⊤ ∧ 0 ≤ r_1 [ec1231] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [af87db] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s.sampling E ≤ e ∧ ENNReal.ofReal \|(s… [a12dd2] | `bridge_near_transfer` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧… [b95ab3] | `bridge_untestable` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (i : Fin n), (MeasureTheory.Measure.… [dce883] | `bridge_untestable` | `covered-proved` | 1 / 8 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∃ f_1 g_1, Measurable f_1 ∧ Measurable… [162693] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Measurable f [320382] | `bridge_untestable` | `covered-proved` | 4 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (d : Fin n → ℝ), A d ≤ 1 ∧ ∀ (μ : Me… [765e26] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (s : Fin n → OpenTheory.Parameters k… [ce80dc] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (s : Fin n → OpenTheory.Parameters k… [cfd586] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (f : ℝ → ℝ) (hf : Measurable f), Lip… [72ae0d] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (f_1 : α → β) (hf : Measurable f_1),… [4f8c53] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 1 ≤ n [a4ca07] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 ≤ r ∧ 1 ≤ n [e77456] | `bridge_untestable` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 2 ≤ n [0169af] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (s : Fin n_1 → Fin n → ℝ), A s ≤ 1 ∧… [5e5df0] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n),… [b80020] | `bridge_untestable` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (k : ℕ), ∃ y, ¬g k y [719ad8] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [90a7e6] | `bridge_untestable` | `covered-proved` | 3 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈… [5d063b] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (k : ℕ), ∃ y, ¬g k y [be15bf] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (d : (Fin n → Bool) × (Fin n → Bool)… [f8bb06] | `bridge_untestable` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 2 ≤ n / k ∧ 1 ≤ k [f6b627] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (d : (Fin n → ℝ) × (Fin n → ℝ)), f d… [0e2b26] | `bridge_untestable` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g [55b69f] | `bridge_untestable` | `covered-proved` | 1 / 7 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ ρ ∈ E_1, MeasureTheory.IsProbability… [edfa5d] | `bridge_untestable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.Generative.BridgePro… [10eacc] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_CostVector_1 ≤ v_CostVector_3 ∧ v_Co… [03dc7e] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | u = true → v_Prop ∧ u_1 = true → v_Pro… [38c5ef] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Generative.CoupledStability… [b1bb68] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_Prop → E_2 ⊆ E ×ˢ Set.univ ∪ Set.uni… [cf5c13] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.Generative.BridgePro… [b13070] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Architecture.Ar… [7bae0a] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1… [ee3673] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_Prop → v_Prop_1 ∧ u = true → v_Prop… [07330d] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [90a7e6] | `bridge_whitebox` | `covered-disproved` | 0 / 0 | 5 / 0 | 0 |
| `ctx_setting_bridge_near` | decide (Fintype.card α ≤ k) = true [b3aec9] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | (decide (v_SubadditiveCost.costXY f ≤… [59ed4c] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.Generative.BridgePro… [6bc6bf] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.Generative.BridgePro… [975016] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (i : Fin k_1), v_TwoLayerNet.W₂ 0 i… [1112e3] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Architecture.Ar… [c99c34] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧… [ef1661] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.Generative.BridgePro… [6ff1ec] | `bridge_whitebox` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_EmpiricalDatasetLocalizationCert.los… [d51a77] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | NeZero p [ca2831] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ℓ x ∈ v_Finset ∧ ∀ (z : α × β), ℓ x z… [0fa493] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty α ∧ MeasureTheory.IsProbabili… [964055] | `identifiable` | `covered-proved` | 5 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Determinis… [70224c] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty γ ∧ Nonempty α ∧ Nonempty β ∧… [b32593] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty α ∧ MeasureTheory.IsProbabili… [f77394] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty β ∧ MeasureTheory.IsFiniteMea… [65f60d] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty β ∧ ProbabilityTheory.IsMarko… [ff8dae] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Determinis… [6b4501] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [90a7e6] | `identifiable` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ_1… [17eb68] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Nonempty α ∧ Nonempty β ∧ MeasureTheor… [7cc6d4] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∫⁻ (p : StatLean.StatisticalLearning.S… [d80f8f] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (d : Fin n → α), A d ≤ 1 ∧ ∫⁻ (d : S… [d03562] | `identifiable` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ v_Region ∧ OpenTheory.Assumptions.… [7890fb] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Measurable f ∧ MeasureTheory.IsProbabi… [032042] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [cdd5da] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ [3666b0] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 < (μ {x}).toReal ∧ MeasureTheory.IsP… [d3de86] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ_1… [17eb68] | `minimax_lower` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | (OpenTheory.Probability.tvDist P Q).to… [eb6cc7] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 < r_2 ∧ (r_3 - r) / (r_1 * r_2) - 1… [37f043] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | g ∈ E [07868e] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | Measurable f [320382] | `risk_upper` | `covered-proved` | 4 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_TestClass.tests ⊆ v_TestClass_1.test… [0c462b] | `risk_upper` | `covered-proved` | 1 / 33 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | (fun x => 1) ∈ v_TestClass.tests ∧ Mea… [a7fd0a] | `risk_upper` | `covered-proved` | 1 / 33 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory… [690447] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroO… [5b64df] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasurableSet E ∧ 0 ≤ r ∧ MeasureTheor… [439b41] | `risk_upper` | `covered-proved` | 2 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ [f85a38] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, Measurable g ∧ s ∈ OpenTheory… [892d3c] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧… [87ce42] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (S : Fin n → α) (i : Fin n) (z' : α)… [495dea] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ℓ x ∈ v_Finset ∧ ∀ t ∈ v_Finset, Measu… [d8c9be] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 < r_2 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_1 [5bcc09] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (S : Fin n → α) (i : Fin n) (z' : α)… [0f135b] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure P [85274a] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.distToSet μ f E… [67ff32] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Objective.ZeroO… [6cec38] | `risk_upper` | `covered-proved` | 1 / 30 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, ∫ (S : StatLean.StatisticalLe… [d71eba] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Population.StdG… [fd6c0f] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (q : γ), f g q [34b6f1] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [f43619] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ t ∈ v_TestClass.tests, ∀ (x : α), \|… [77b091] | `risk_upper` | `covered-proved` | 1 / 33 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | r_4 < (r_5 - r) / (r_1 + r_2 / r_3) ∧… [66e69c] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej (ProbabilityTheo… [470649] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (y : β), ∑ c, ℓ_1 y c ^ 2 ≤ r_1 ^ 2… [16b137] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.IsAddHom f [274946] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Bridge.rej (ProbabilityTheo… [e1eb08] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 < k [d47afb] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [20ae7a] | `risk_upper` | `covered-proved` | 1 / 30 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ Meas… [60c86c] | `risk_upper` | `covered-proved` | 1 / 33 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | f ∈ v_TestClass.tests ∧ MeasureTheory.… [7fbe63] | `risk_upper` | `covered-proved` | 1 / 33 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.taskDist μ f g… [814f5a] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsProbabilityMeasure μ [3666b0] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Generative.CoupledStability… [7efff8] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Invariant… [dc10e1] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Assumptions.Near e E ∧… [0feb59] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Invariant… [67192a] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Determinis… [a12365] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, ∀ (hg : Measurable g), OpenTh… [79ca76] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Junta v_Fi… [b6508e] | `risk_upper` | `covered-proved` | 2 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | v_String ∈ OpenTheory.Bridge.Generativ… [0bf64c] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | MeasureTheory.IsFiniteMeasure μ ∧ Meas… [45554e] | `risk_upper` | `covered-proved` | 4 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) [90a7e6] | `risk_upper` | `covered-proved` | 28 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (y : β), ∑ c, ℓ_1 y c ^ 2 ≤ r_2 ^ 2… [868d57] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s_1.model = s.model ∧ ∀ (o : γ) (y : β… [4207a3] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v… [3a59d3] | `risk_upper` | `covered-proved` | 1 / 30 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | f ∈ E ∧ Measurable f [b67b8e] | `risk_upper` | `covered-proved` | 1 / 32 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | s ∈ OpenTheory.Bridge.RiskRegular r_1… [36a889] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | 0 < r ∧ 1 ≤ k [885814] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤… [be23c3] | `risk_upper` | `covered-proved` | 1 / 29 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ g ∈ E, OpenTheory.Assumptions.Archit… [46737c] | `risk_upper` | `covered-proved` | 1 / 30 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (W W' : β → γ → ℝ) (z : α × β), \|ℓ_… [6a75b7] | `risk_upper` | `covered-proved` | 1 / 28 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Generative.CoupledStability… [75651d] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | OpenTheory.Assumptions.Task.Lipschitz… [a9385b] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_bridge_near` | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ Meas… [39a4c5] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [6b09e4] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k)… [2f726c] | `approx_error` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [99f458] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k)… [0dbd0a] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [7008b6] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measu… [d76ff0] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set… [22e116] | `approx_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (s : StatLean.StatisticalLearning.Sa… [a0b6d9] | `approx_error` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [6b09e4] | `gen_gap` | `covered-mixed` | 9 / 0 | 0 / 1 | 0 |
| `ctx_setting_iid` | v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r [710fa8] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ n [7e6836] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [3417fd] | `gen_gap` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : α), \|ℓ x z - ℓ y z\| ≤ r ∧ 1 ≤… [8726dd] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Finset.Nonempty ∧ r_1 * r_2 + (↑v_Ar… [23f923] | `gen_gap` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [12b12e] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : OpenTheory.QuantizedMLP.Code 11… [131ab8] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [f3236d] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.Withou… [6e9a77] | `gen_gap` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measu… [2c0e74] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (θ : α), 0 ≤ f θ ∧ ∑ θ, f θ = 1 [5b0849] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.BinomialTail.binomCdf n k r… [54677a] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β… [a5cee9] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [e42a8a] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | \|OpenTheory.rademacherAvg g (fun i =>… [9258de] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h ∈ E, Measu… [aad61a] | `gen_gap` | `covered-mixed` | 0 / 9 | 1 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [874c42] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assu… [8dbeba] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β… [316198] | `gen_gap` | `covered-proved` | 2 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [275486] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [e150c8] | `gen_gap` | `covered-proved` | 1 / 10 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : OpenTheory.QuantizedMLP.Code k… [d0bc91] | `gen_gap` | `covered-proved` | 2 / 10 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (x : α), \|f_2 x\| ≤ 1 ∧ OpenTheory.… [f7027e] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β… [c81eb7] | `gen_gap` | `covered-proved` | 1 / 9 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [6b09e4] | `identifiable` | `covered-mixed` | 2 / 0 | 2 / 2 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID P… [094e84] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nonempty α ∧ 0 < k [c01458] | `identifiable` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ r ≤ 1 [ff54da] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure ctx… [4a03ab] | `identifiable` | `covered-proved` | 2 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Task.Determinis… [1adefa] | `identifiable` | `covered-mixed` | 0 / 2 | 0 / 1 | 0 |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure S [6dc151] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [ff1e73] | `identifiable` | `covered-mixed` | 0 / 2 | 1 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.Withou… [7850da] | `identifiable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_iid` | 2 ≤ k [b1580d] | `identifiable` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nonempty α ∧ OpenTheory.Assumptions.Ta… [0816de] | `identifiable` | `covered-mixed` | 0 / 3 | 1 / 0 | 0 |
| `ctx_setting_iid` | s ∈ {s \| OpenTheory.Assumptions.Sampl… [0a09d1] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nonempty α [3922d7] | `identifiable` | `covered-mixed` | 1 / 2 | 1 / 1 | 0 |
| `ctx_setting_iid` | 2 ≤ Fintype.card (AddAut α) [fac4e6] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | ProbabilityTheory.IsMarkovKernel (ctx.… [e1a35f] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [bd6df7] | `identifiable` | `covered-mixed` | 0 / 2 | 0 / 1 | 0 |
| `ctx_setting_iid` | k_1 ≤ k [f49370] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∃ g, g + g ≠ 0 [63cae3] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [3fd878] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | k ≤ Fintype.card α [4c3f20] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (a : ZMod 2), 0 ≤ f a ∧ ∀ (a : ZMod… [d892ee] | `identifiable` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < k [86c416] | `identifiable` | `covered-proved` | 2 / 2 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Chain.IgnoresPast ∧ v_Chain.Identica… [b79e4c] | `identifiable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [e6c4e4] | `identifiable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_iid` | k ≤ Fintype.card α ∧ ProbabilityTheory… [8a2eaf] | `identifiable` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (p : OpenTheory.Generative.SequenceA… [c98313] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (b : Fin k → Bool), ∃ h ∈ E, ∀ (i :… [b149d7] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (p : OpenTheory.Generative.SequenceA… [20d8d4] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (vals : Fin k_1 → Fin k) (q : Fin k_… [0d8a82] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (p : OpenTheory.Generative.SequenceA… [846b6a] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (vals : Fin k_1 → Fin k) (q : Fin k_… [6043b3] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | r_2 < 1 ∧ 0 < r ∧ 0 ≤ r_2 ∧ r * r_1 <… [f8e504] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_TwoLayerFactorState.a x ^ 2 < f x /… [8fa27e] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [321f46] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [150943] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | Real.log ((∑ y, ∑ j, (ℓ_4 y j - r / (r… [b0b03b] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (y… [45071a] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (c : β) (j : γ), OpenTheory.Generati… [1d44b5] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (… [6795cd] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (… [683132] | `opt_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β… [9f37d8] | `risk_upper` | `covered-proved` | 5 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Finset.Nonempty [3fc2a8] | `risk_upper` | `covered-proved` | 2 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bound… [1d7293] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [6b09e4] | `risk_upper` | `covered-mixed` | 150 / 0 | 5 / 4 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ ∀ (s : Fin (k_… [6b4116] | `risk_upper` | `covered-proved` | 1 / 164 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_VecAdamState.m1 x = 0 ∧ v_VecAdamSta… [bf72bd] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤… [caa95d] | `risk_upper` | `covered-proved` | 3 / 161 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID P… [094e84] | `risk_upper` | `covered-proved` | 3 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < k ∧ 0 < k_1 ∧ 0 ≤ r [4c86f8] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_4 * OpenTheory.BinomialTail.tailNume… [33e9be] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 [254f6d] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (a b : ℝ), \|f a - f b\| ≤ r * \|a -… [937bc7] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Fin ≠ ⟨2 * ↑v_UniqueQueryPrompt.quer… [4aabed] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [e59476] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i… [14f85f] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | Real.log (r_1 / r_2) / r < ↑k ∧ 0 < r_… [ca0d58] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Finset.Nonempty ∧ OpenTheory.Generat… [997997] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure P [b2c3f4] | `risk_upper` | `covered-proved` | 2 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ r ≤ r_1 [e14edc] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.Integrable f μ [d3cfd5] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∑ j, ℓ x j ^ 2 ≤ r ∧ 0 ≤ r [32dcca] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_TwoLayerFactorState.a x = v_TwoLayer… [546801] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Task.Determinis… [1adefa] | `risk_upper` | `covered-mixed` | 0 / 150 | 1 / 0 | 0 |
| `ctx_setting_iid` | k_2 ≤ k_3 [15ece9] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ h ∈ v_Finset, ∀ (z : α), ℓ h z ∈ Set… [c006da] | `risk_upper` | `covered-proved` | 1 / 155 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bound… [986bfe] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.AEStronglyMeasurable (Op… [c9aff7] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ ‖v_Parameters_1‖ ≤ r [d29fc3] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_4 * OpenTheory.BinomialTail.tailNume… [585287] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.Fi… [e7dc92] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < Fintype.card α ∧ n ≤ Fintype.card α [7b8801] | `risk_upper` | `covered-proved` | 2 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : α), ∑' (x : f i), ℓ i x ≤ 1 ∧ ∑… [fef4a2] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k), OpenTheory.PACBayes.IsD… [e924d1] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | k ≤ k_1 ∧ 0 ≤ r ∧ 0 < r_1 [596a32] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [17643c] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), \|v_Dataset.empiricalRisk (… [2cdd2a] | `risk_upper` | `covered-mixed` | 0 / 150 | 1 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β) (z : α), ℓ h z ∈ Set.Icc 0 1 [d68557] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Finset.Nonempty ∧ ∃ hstar ∈ v_Finset… [85d33e] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Mea… [ead13c] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), v_Dataset.empiricalRisk (ℓ… [55c327] | `risk_upper` | `covered-mixed` | 0 / 150 | 1 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ OpenTheory.PoolRate.Claim (… [ef3ddc] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | r ≤ r_1 [6e6e1f] | `risk_upper` | `covered-mixed` | 0 / 150 | 1 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k) (j : Fin k_1), \|v_Matri… [f6a314] | `risk_upper` | `covered-proved` | 2 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | √(2 * Real.log 2) < r [85fd3a] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k), \|f i\| ≤ 1 ∧ 0 < k [6084ff] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ OpenTheory.PoolRate.Claim (… [77978b] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (M : ℕ) (p : OpenTheory.Generative.S… [b38583] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [321f46] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_VecAdamState.m1 x = 0 ∧ v_VecAdamSta… [b8c497] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.PACBayes.IsDist f ∧ ∀ (h :… [5c6c89] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | r_2 ∈ Set.Icc 0 1 ∧ OpenTheory.PACBaye… [2ecc12] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_1 ≤ k_2 ∧ k < 2 ^ k_1 [ed6091] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | r_1 ∈ Set.Icc 0 1 ∧ 0 < r [bae350] | `risk_upper` | `covered-proved` | 1 / 155 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ OpenTheory.Rat… [d82fdc] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Prod ∈ OpenTheory.Specs.Generative.m… [bf5fcf] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < r_2 ∧ Real.log (r_1 / r_2) / r ≤ ↑… [bf18c5] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | Measurable f [31b966] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | k >>> k_1 = 0 [3fc986] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ \|r_1\| ≤ r ∧ 1 ≤ k [98ec6a] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.Te… [9a7bf4] | `risk_upper` | `covered-proved` | 3 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | ProbabilityTheory.IsFiniteKernel κ ∧ O… [635636] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 1 ≤ k_1 [dd3b6c] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : α), f z ∈ Set.Icc (-r) r ∧ 0 <… [6dffc2] | `risk_upper` | `covered-proved` | 1 / 155 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 < r_1 [e6c54b] | `risk_upper` | `covered-proved` | 2 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∑ j, ℓ x j ^ 2 ≤ r [5a9d55] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ ∀ (c : Fin k), c ≠ v_Fin →… [4d184b] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ OpenTheory.JudgedRate.Claim… [30ea76] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Algorithm.GradientDescent r f [6aac44] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ProbabilityTheory.IsFiniteKernel κ ∧ O… [c003ad] | `risk_upper` | `covered-proved` | 2 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [150943] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | 2 ≤ k [b1580d] | `risk_upper` | `covered-proved` | 5 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_1 ∧ 0 <… [140136] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 [d5c786] | `risk_upper` | `covered-proved` | 4 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (t : ℝ) (j : Fin k_1) (k_3 : Fin k_2… [a42ecf] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (c : β) (j : γ), OpenTheory.Generati… [393bea] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | 1 ≤ k [362434] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nontrivial α [62ad5c] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 1 ≤ ↑v_Fin ∧ 0 ≤ r [9c10f7] | `risk_upper` | `covered-proved` | 2 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [341b00] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (x : α), ∑ j, ℓ x j ^ 2 ≤ r_2 ∧ ∀ (y… [0f69ac] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.PACBayes.prodDist ℓ f ≠ 0 [024a74] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < r [c44791] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : α), \|f z - g z\| ≤ r ∧ Measure… [8b4f71] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ᵐ (z : α) ∂v_Population.law, 0 ≤ f z… [d010cf] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.IsRademacherVec f [19b3ae] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Dira… [0c842f] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nonempty α [3922d7] | `risk_upper` | `covered-proved` | 3 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | n ≤ Fintype.card α [1e9a54] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | μ.AbsolutelyContinuous μ_1 ∧ MeasureTh… [304bf9] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2… [f73050] | `risk_upper` | `covered-proved` | 1 / 158 | 0 / 0 | 0 |
| `ctx_setting_iid` | ↑k_1 * r_3 * r_4 ≥ Real.log ((↑k - 1)… [fb62c4] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ h ∈ v_Finset, Measurable (supervised… [9c4311] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_TwoLayerFactorState.a x ≤ √(f x) ∧ 0… [c3ac56] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | r ≤ 1 [5baa7a] | `risk_upper` | `covered-proved` | 2 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | Nat.Prime k [01d126] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero q ∧ NeZero p [d28cf9] | `risk_upper` | `covered-proved` | 4 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : α), \|ℓ x z\| ≤ r ∧ Measurable… [579c3f] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Nonne… [65a98a] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k [97cd89] | `risk_upper` | `covered-proved` | 2 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [7fa081] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | Real.log (8 * ↑k) ≤ r ∧ 1 ≤ k [163160] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | f ≠ g [7c3cf8] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ‖v_Prod.1‖ ≤ r_1 ∧ 0 ≤ r ∧ ‖v_Paramete… [99cef0] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Task.Determinis… [24fcbc] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [610dd1] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [1c9414] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.Gr… [3f2489] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroO… [908344] | `risk_upper` | `covered-proved` | 2 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k)… [0cd0b8] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Architecture.Fi… [580869] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ‖x - y‖ ≤ r ∧ 0 ≤ r [cb8380] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [bd6df7] | `risk_upper` | `covered-mixed` | 0 / 150 | 1 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r [bbfc53] | `risk_upper` | `covered-mixed` | 2 / 150 | 1 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Population.Unif… [29019e] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < r ∧ 1 ≤ k [d6f6e9] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r [b47315] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2… [f9f0eb] | `risk_upper` | `covered-proved` | 1 / 157 | 0 / 0 | 0 |
| `ctx_setting_iid` | ProbabilityTheory.IsFiniteKernel κ ∧ 0… [151f75] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ 0 ≤ r ∧ 1 ≤ k_1 [c09cdc] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | r_1 ∈ Set.Icc 0 1 [2db8d1] | `risk_upper` | `covered-proved` | 2 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ProbabilityTheory.IsFiniteKernel κ ∧ O… [de5c30] | `risk_upper` | `covered-proved` | 1 / 157 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroO… [ae1986] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (h : β), \|v_Dataset.empiricalRisk (… [9ef765] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ 2 ≤ k [4e134a] | `risk_upper` | `covered-proved` | 1 / 158 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧… [10081c] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < k ∧ k_1 ≤ k ∧ k_2 ≤ k [072534] | `risk_upper` | `covered-proved` | 2 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.Withou… [50798f] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β), \|ℓ h z -… [84b2b0] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Checks.poolCheck k k_1 k_2… [f26d6a] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (v : Fin k), 0 < f v ∧ v_Finset.None… [6931a9] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k) (j : Fin k_1), HasDerivA… [9cf036] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_2 y) = ℓ_2 y ∧ OpenT… [ca05df] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.ZeroO… [b0678c] | `risk_upper` | `covered-proved` | 3 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [7c453f] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k) (j : Fin k_1), \|v_Matri… [e83f0d] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ k_1 ≤ k_2 ∧ 0 ≤ r ∧ 0 ≤ r_2… [691a70] | `risk_upper` | `covered-proved` | 1 / 157 | 0 / 0 | 0 |
| `ctx_setting_iid` | k ≤ Fintype.card α [4c3f20] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E… [57d2b7] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [3f7058] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (x : α) (y : β), ℓ_2 x y = OpenTheor… [119a39] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Sampling.IID s.… [cb43db] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Bound… [123910] | `risk_upper` | `covered-proved` | 2 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [c35da5] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | MeasureTheory.IsProbabilityMeasure μ [f65a78] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ Ope… [80599f] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | NeZero k ∧ NeZero k_1 ∧ 0 ≤ r_3 ∧ 0 ≤… [1f7675] | `risk_upper` | `covered-proved` | 1 / 164 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_3 * OpenTheory.BinomialTail.tailNume… [b2c052] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.Assumptions.Objective.Squar… [d21c6b] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | k_1 ≤ k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ k… [8273c3] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k), ∑ v, ℓ i v = 1 [40e453] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ i v [151409] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.IsRademacherSignVec f [d8cb04] | `risk_upper` | `covered-proved` | 3 / 151 | 0 / 0 | 0 |
| `ctx_setting_iid` | 2 ≤ k ∧ 0 < P E ∧ MeasurableSet E ∧ P… [6899fd] | `risk_upper` | `covered-proved` | 1 / 158 | 0 / 0 | 0 |
| `ctx_setting_iid` | LipschitzWith c f [3c7843] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < r_2 ∧ r < 1 ∧ Real.log (r_1 / r_2)… [310d22] | `risk_upper` | `covered-proved` | 1 / 154 | 0 / 0 | 0 |
| `ctx_setting_iid` | 5 ≤ k [845004] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_setting_iid` | v_Matrix.transpose * v_Matrix = 1 ∧ v_… [54e85e] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | OpenTheory.PACBayes.uniformOn v_Finset… [a64ee4] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 ≤ r ∧ 0 ≤ r_1 [0bb6a5] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_setting_iid` | ⊤ (empty assumptions) [6b09e4] | `stability_robustness` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_iid` | 0 < r [c44791] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [c8651b] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x… [d55422] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ p₂ y\| ≤… [f66269] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (a b : ℝ), \|v_ActivationFunction.σ… [7d11c3] | `stability_robustness` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_setting_iid` | ∀ (i : Fin k), ∑ c, (f i).2 c ^ 2 ≤ r_… [536cae] | `stability_robustness` | `covered-proved` | 1 / 2 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | s.empRisk f x ≤ s.empRisk f y + r_1 ∧… [c36455] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) [43b091] | `gen_gap` | `covered-proved` | 4 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | Nonempty α [00efc8] | `identifiable` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Prob… [0e3ada] | `identifiable` | `covered-mixed` | 0 / 12 | 1 / 0 | 0 |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) [43b091] | `identifiable` | `covered-mixed` | 12 / 0 | 0 / 1 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [550921] | `identifiable` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Pillars.Identifiable v_Regi… [a87239] | `identifiable` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | k ≤ Fintype.card Bool [5f6f37] | `identifiable` | `covered-proved` | 6 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ProbabilityTheory.IsMarkovKernel s.task [28518e] | `identifiable` | `covered-mixed` | 0 / 12 | 1 / 0 | 0 |
| `ctx_setting_wellposed` | v_Chain.IgnoresPast ∧ Nonempty α [7f87f1] | `identifiable` | `covered-proved` | 1 / 13 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | NeZero p [05326c] | `identifiable` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting… [9f157d] | `identifiable` | `covered-proved` | 6 / 13 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P [da8492] | `identifiable` | `covered-proved` | 2 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure v_A… [f07856] | `identifiable` | `covered-proved` | 2 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [7d5b66] | `identifiable` | `covered-proved` | 1 / 13 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ProbabilityTheory.IsMarkovKernel (v_Ad… [c39373] | `identifiable` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ProbabilityTheory.IsMarkovKernel κ [eea910] | `identifiable` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Prob… [b069e9] | `identifiable` | `covered-proved` | 1 / 12 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | s ∈ v_Region ∧ ∀ A ∈ E, MeasureTheory.… [3f69ac] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | E ⊆ E_1 [33811a] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | v_Region ⊆ v_Region_1 [454070] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Dira… [ab917d] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | Measurable f ∧ ∀ (x_2 : α), κ x_2 = Me… [8c9293] | `risk_upper` | `covered-proved` | 1 / 48 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | Measurable f [a9af38] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ M… [3e960b] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Sampling.Covari… [d4e465] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Prob… [0e3ada] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.FactorsThr… [087d88] | `risk_upper` | `covered-proved` | 1 / 49 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.Re… [2d7152] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Junta v_Fi… [5187e1] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (t : ℕ) (d : α), Measurable (v_Algor… [6aecad] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) [43b091] | `risk_upper` | `covered-mixed` | 47 / 0 | 0 / 1 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Generative.NativeRegionInco… [ab921a] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.Integrable (s.pointLoss… [1bd3a8] | `risk_upper` | `covered-mixed` | 0 / 47 | 1 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [550921] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ProbabilityTheory.IsFiniteKernel κ ∧ O… [be7422] | `risk_upper` | `covered-proved` | 1 / 49 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Pillars.Universal v_Region_… [080c24] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsFiniteMeasure P ∧ Open… [1a73c4] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.Mo… [0fe81f] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | E ⊆ E_1 [33811a] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.To… [1a5cca] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.FourierSpa… [91d432] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | k ≤ Fintype.card Bool [5f6f37] | `risk_upper` | `covered-proved` | 4 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | Nonempty β [39f9ba] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | NeZero p [05326c] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (s : OpenTheory.Assumptions.Setting… [41d438] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [e6da76] | `risk_upper` | `covered-proved` | 1 / 48 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasurableSet E [48c88c] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | v_Chain.IgnoresPast [c55a8e] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Junta v_Fi… [b58d72] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (u : γ), v_AdaptiveProtocol.initData… [247fdc] | `risk_upper` | `covered-proved` | 1 / 49 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | f ∈ E [3ab87b] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [06ac0c] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.GroupLaw f [c6de93] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ (g_1 : α → ↑unitInterval → β), f g_1… [69dcaf] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | ∀ t ∈ E, Measurable t ∧ ∀ t ∈ E, ∀ (x… [b613dc] | `risk_upper` | `covered-proved` | 2 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Architecture.Gr… [a0dff2] | `risk_upper` | `covered-proved` | 3 / 48 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Generative.WellPosedSetting… [9f157d] | `risk_upper` | `covered-proved` | 4 / 49 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Sampling.Bootst… [7e2fdd] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds v_Region… [7a7703] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | s.sampling = s_1.sampling [5c6446] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [666365] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.RandomSize.IsSt… [d3acdb] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure S [ccb017] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P [da8492] | `risk_upper` | `covered-proved` | 2 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Determinis… [7d5b66] | `risk_upper` | `covered-proved` | 1 / 48 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure s.s… [c0c55b] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Sampling.Select… [6a6a8d] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure P ∧… [dc2fba] | `risk_upper` | `covered-proved` | 1 / 49 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | MeasureTheory.IsFiniteMeasure μ ∧ f ∈… [8bbb54] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Sampling.Import… [e0ef3d] | `risk_upper` | `covered-proved` | 1 / 47 | 0 / 0 | 0 |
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
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∃ i, v_Tensor_1.getScalar i… [341922] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [7ffb7f] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [730528] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_ActivationFunction.σ 0 ≠ 0 ∧ ∀ (i :… [537d48] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true ∧ ∀… [b182d3] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ m net_sig, net_sig.act = v_Activatio… [480a55] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k_1) (y : α), ‖f v_Paramete… [b916fe] | `approx_error` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [cdae5b] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [65518a] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧… [951c55] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧… [d42b52] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖Op… [d62dac] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (k_3 : Fin k_1), \|v_TwoLaye… [510b1e] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖Op… [48ac2a] | `gen_gap` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k_1), v_Dataset i ∈ OpenThe… [4be25c] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ⊤ (empty assumptions) [6f2813] | `gen_gap` | `open-frontier` | 0 / 0 | 0 / 0 | 1 |
| `ctx_training_dynamics` | 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [fc4f00] | `gen_gap` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 ≤ r_1 ∧ OpenTheory.IsOrthoPr… [816fad] | `minimax_lower` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 [98833e] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 1 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_Desce… [2f12db] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (Open… [a69100] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ ∀ (i : Fin k), 0 < f i [8334f2] | `opt_error` | `covered-proved` | 2 / 3 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [b5a0e5] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 1 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [8c1d8e] | `opt_error` | `covered-mixed` | 0 / 1 | 1 / 0 | 0 |
| `ctx_training_dynamics` | r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g… [352791] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (Open… [8b174e] | `opt_error` | `covered-mixed` | 0 / 1 | 1 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ f 0 = 0 ∧… [9ca785] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < f i [5acafe] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Parameters.ofLp v_Fin ≠ 0 ∧ f v_Fin… [d087ff] | `opt_error` | `covered-proved` | 2 / 3 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [92e2bc] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 [758474] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 2 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧… [f1b4ef] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 1 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k), 0 < g i [10b5bb] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2… [45def5] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory… [9b8ca2] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 2 * r * v_ICLRegime.cEff ≤ 1 [2ac622] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv… [851cb6] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r [47fbd1] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 2 | 0 |
| `ctx_training_dynamics` | f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_… [e2a270] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [4b2fd7] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 1 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [41fc41] | `opt_error` | `covered-mixed` | 0 / 1 | 1 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory… [f8bb97] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [dda243] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v… [1c5796] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheor… [19115e] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧… [a3d7de] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPS… [1b8f90] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ v_Tensor.getScalar v_Fin = tru… [3f620e] | `opt_error` | `covered-proved` | 2 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r_1 * OpenTheory.Gen… [2583b5] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ ∀ (i : Fin k), 0 < f i ∧ ∀ (i… [cd5367] | `opt_error` | `covered-proved` | 2 / 5 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 [498939] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 1 | 0 |
| `ctx_training_dynamics` | f (OpenTheory.PreconditionedDescent.pr… [fe32de] | `opt_error` | `covered-proved` | 1 / 3 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r ≠ 0 [4a60d6] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_1 [1473ec] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 1 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 [a2a9f7] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 1 | 0 |
| `ctx_training_dynamics` | f (OpenTheory.PreconditionedDescent.pr… [233c4c] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [ab8490] | `opt_error` | `covered-proved` | 4 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory… [86fef9] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ⊤ (empty assumptions) [6f2813] | `opt_error` | `covered-mixed` | 1 / 0 | 2 / 3 | 0 |
| `ctx_training_dynamics` | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6b02db] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Rid… [9ca173] | `opt_error` | `covered-proved` | 1 / 1 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧… [4a3d4c] | `opt_error` | `covered-proved` | 2 / 2 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 [1172ae] | `opt_error` | `covered-mixed` | 0 / 1 | 0 / 1 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheor… [a6d8d1] | `risk_upper` | `covered-proved` | 1 / 148 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k_2), \|v_TwoLayerNet.forwa… [7cb0b6] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ t < k_1, ‖g (t + 1) - f (g t)‖ ≤ r ∧… [731c57] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 [98833e] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (a b : ℝ), \|f a - f b\| ≤ \|a - b\|… [2864bc] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (… [548f1c] | `risk_upper` | `covered-proved` | 2 / 155 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤… [6f3ba7] | `risk_upper` | `covered-proved` | 2 / 162 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ MeasureTheory.IsProb… [f8c08f] | `risk_upper` | `covered-proved` | 1 / 159 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k), ‖f i‖ ≤ r ∧ ∃ i, v_Tens… [192059] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ g t ∧ 0 < OpenTheor… [1b6974] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBra… [3ab8e3] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [597137] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ f_2 v_Fin_1 = true ∧… [799d28] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < k_1 ∧ 0 < r_4 ∧ 0 < r_5… [47847a] | `risk_upper` | `covered-proved` | 1 / 164 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [40edb9] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (… [8372fb] | `risk_upper` | `covered-proved` | 1 / 159 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k), ‖f i‖ ≤ r [db3fac] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r… [9b56f2] | `risk_upper` | `covered-proved` | 1 / 163 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [bc332d] | `risk_upper` | `covered-proved` | 1 / 156 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (j : Fin k), v_Ten… [abc42f] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin [cd079f] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ ∀ (a b : ℝ), \|deriv v_TwoLa… [280e69] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [b5a0e5] | `risk_upper` | `covered-proved` | 3 / 147 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, 0 ≤ g h [bbd6b3] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧… [4901a4] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (ch : Fi… [9a870f] | `risk_upper` | `covered-proved` | 1 / 161 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ‖OpenTheor… [5af7ae] | `risk_upper` | `covered-proved` | 1 / 145 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * ‖OpenT… [1c9983] | `risk_upper` | `covered-proved` | 1 / 145 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_4 [0abcd6] | `risk_upper` | `covered-proved` | 2 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [c4d53c] | `risk_upper` | `covered-proved` | 3 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r ≠ 0 ∧ f (x - OpenTheory.LocalSharpne… [cd0026] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ f t ∧ ∀ (t : Fin k)… [0860b7] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 [4ac059] | `risk_upper` | `covered-proved` | 3 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ MeasureTheory.Integrable (fu… [94d9cb] | `risk_upper` | `covered-proved` | 1 / 149 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_TwoLayerNet.act = v_ActivationFuncti… [1b6130] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_… [4020f9] | `risk_upper` | `covered-proved` | 1 / 149 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [b647c4] | `risk_upper` | `covered-proved` | 2 / 147 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧… [23e469] | `risk_upper` | `covered-proved` | 2 / 151 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [c7f662] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | k_1 ≤ k [555709] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Popula… [d8006e] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLaye… [312eef] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_1 ∧ ‖OpenTheor… [32e630] | `risk_upper` | `covered-proved` | 1 / 149 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 ∧ 0 ≤ r_1 [a30967] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.AEStronglyMeasurable (fu… [1010b3] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matri… [a384bf] | `risk_upper` | `covered-proved` | 1 / 146 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 [758474] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ MeasureTheory.IsProb… [6c1508] | `risk_upper` | `covered-proved` | 1 / 161 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(Open… [61a215] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ (t : ℕ) (j : Fin k… [ce06d2] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤… [f2210b] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_ICLRegime.κ₄ = 3 [7d7c7d] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2… [b42fc3] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ r * ‖OpenTheory.MLPB… [d7da8f] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (k_3 : Fin k_1), \… [d860b5] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ OpenTheory.KernelRid… [757645] | `risk_upper` | `covered-proved` | 1 / 159 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4 ∧… [f1b4ef] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r [8c99d1] | `risk_upper` | `covered-proved` | 5 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 2 * r_1 * (f v_Parameters - r) ≤ ∑ i,… [da83b1] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 2 * r_1 * (f x - r) ≤ ‖y‖ ^… [2b2fd6] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 ≤ r_2 ∧ ‖OpenTheor… [173e38] | `risk_upper` | `covered-proved` | 1 / 148 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 ∧ OpenTheory.KernelRid… [10f5d5] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ‖OpenTheory.MLPFixedDesign.i… [78c809] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2… [45def5] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 < r_1 [447632] | `risk_upper` | `covered-proved` | 9 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProb… [6ae417] | `risk_upper` | `covered-proved` | 1 / 148 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r… [612670] | `risk_upper` | `covered-proved` | 1 / 165 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ r_3 ≤ r_4 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [fcaff1] | `risk_upper` | `covered-proved` | 1 / 147 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ \|1 - r_1 * (OpenTheory.MLPC… [7a7630] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | (OpenTheory.Attention.rowWeights v_Ten… [4f0b05] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_… [e608af] | `risk_upper` | `covered-proved` | 1 / 146 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 1 ≤ k_2 [5e76f0] | `risk_upper` | `covered-proved` | 1 / 146 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin… [dfc129] | `risk_upper` | `covered-proved` | 1 / 147 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r [47fbd1] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, (g v_Fin).getScalar i = true ∧ ∀… [ee1878] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLSca… [bffaa4] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ‖v_Parameters_1‖ ≤ r [9718dd] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r ≤ 2 / r_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 [3cd9ed] | `risk_upper` | `covered-proved` | 1 / 155 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧… [fe3742] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [54102b] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i : Fin k_1), (g v_Fin).getScalar i… [421215] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 [4b2fd7] | `risk_upper` | `covered-proved` | 3 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ r_1 ≤ r_2 [6c8a3c] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTh… [95465f] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Populati… [1908a1] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [0e1972] | `risk_upper` | `covered-proved` | 1 / 147 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤… [0436fb] | `risk_upper` | `covered-proved` | 2 / 145 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv f a - der… [31770a] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ r_5 ≤ r_6 ∧ 0 ≤ r_4 [448678] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true [fdf2f7] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [dda243] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [0299a0] | `risk_upper` | `covered-proved` | 1 / 165 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (ch : Fin k_2), \|… [a5f756] | `risk_upper` | `covered-proved` | 1 / 157 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r_1 ≠ 0 ∧ r ≠ 0 [0212ff] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < r_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0… [f49800] | `risk_upper` | `covered-proved` | 1 / 162 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖Op… [02618a] | `risk_upper` | `covered-proved` | 1 / 164 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [5b46c4] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 =… [16120f] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | NeZero k [95d7c4] | `risk_upper` | `covered-proved` | 14 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧… [a3d7de] | `risk_upper` | `covered-proved` | 1 / 165 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [b8af2e] | `risk_upper` | `covered-proved` | 1 / 145 | 0 / 0 | 0 |
| `ctx_training_dynamics` | MeasureTheory.Integrable (fun z => ‖Op… [c134cb] | `risk_upper` | `covered-proved` | 1 / 163 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [f7b69f] | `risk_upper` | `covered-proved` | 3 / 147 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true [728d55] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ 0 < r_1 [47f399] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ 0 < r ∧ 0 < r_3 ∧ 0… [c3534f] | `risk_upper` | `covered-proved` | 1 / 163 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoL… [d3f837] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧… [a0d949] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(Op… [3f5df3] | `risk_upper` | `covered-proved` | 1 / 160 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true ∧ (… [290694] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 ≤ r [7001f2] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ v_Tensor_1.getScalar… [2370d4] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (i j : Fin k_1), ∑ l, ℓ i l * OpenTh… [2fd94d] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, (g v_Fin).getScalar i = true ∧ ∀… [5b13cf] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_2 * ↑(Op… [b8fac1] | `risk_upper` | `covered-proved` | 1 / 162 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (h : Fin k), ∃ i, (g h).getScalar i… [c0146c] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3… [bd93f3] | `risk_upper` | `covered-proved` | 1 / 146 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ (1 + r * r… [9740fd] | `risk_upper` | `covered-proved` | 1 / 163 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 [b7d208] | `risk_upper` | `covered-proved` | 11 / 148 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 [498939] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_1 ∧… [d46acf] | `risk_upper` | `covered-proved` | 1 / 147 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [161304] | `risk_upper` | `covered-proved` | 1 / 148 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), LipschitzWith (f_2 t) (… [3f8755] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r ≠ 0 [4a60d6] | `risk_upper` | `covered-proved` | 2 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ 0 < r_1 ∧ 1 ≤ k [d6bc2f] | `risk_upper` | `covered-proved` | 1 / 162 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [48b187] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProb… [7d4bfb] | `risk_upper` | `covered-proved` | 2 / 147 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k)… [add575] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBra… [76869a] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ f v_Fin_1 =… [b305a8] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r_1 ≠ 0 [5b7f18] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayer… [1efd5f] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProb… [a718e2] | `risk_upper` | `covered-proved` | 2 / 146 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_2… [e19406] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √… [8442a7] | `risk_upper` | `covered-proved` | 1 / 148 | 0 / 0 | 0 |
| `ctx_training_dynamics` | OpenTheory.IsOrthoProjector v_Matrix_1 [9dec13] | `risk_upper` | `covered-proved` | 4 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [97b42e] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖Ope… [f9254b] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_4 ∧ 0 < ↑k - 1 ∧ 0 ≤ r ∧ 0 < r_3… [7bd088] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ (a b : ℝ), \|v_ResidualBra… [90d074] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | NeZero k ∧ Function.Injective f [79740d] | `risk_upper` | `covered-proved` | 1 / 155 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_1 [1473ec] | `risk_upper` | `covered-proved` | 2 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (z : β) (t : Fin k), LipschitzWith (… [27eaa2] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧… [acf621] | `risk_upper` | `covered-proved` | 1 / 153 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ r ≤ r_1 ∧ 0 ≤ r_2 [e61c80] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ‖v_Parameters‖ ^ 2 / r < OpenTheory.Pr… [397bed] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | LipschitzWith c f ∧ ∀ (i : Fin k_1), ‖… [a47bd5] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 =… [8747dc] | `risk_upper` | `covered-proved` | 1 / 144 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < r_2 ∧ 0 < r_3 ∧ (r ^ 2 + r… [ded471] | `risk_upper` | `covered-proved` | 1 / 146 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finset, v_ContinuousLinearMap… [139e6a] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4… [20ffd1] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_… [da1058] | `risk_upper` | `covered-proved` | 1 / 146 | 0 / 0 | 0 |
| `ctx_training_dynamics` | r < 1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ t < k_1, ‖… [1eab9d] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (k_3 : F… [9deaac] | `risk_upper` | `covered-proved` | 1 / 150 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [b90c57] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk… [b00108] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀… [382c11] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i : F… [77803f] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ‖v_Parameters‖ ≤ 2 * r ∧ 0 ≤ r… [0a989c] | `risk_upper` | `covered-proved` | 2 / 147 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ 0 ≤ r_1 [a2a9f7] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ h ∈ v_Finsetᶜ, ∀ (i : Fin k_1), ‖f_3… [92d8e5] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ OpenTheory.RidgeRisk… [f0157b] | `risk_upper` | `covered-proved` | 2 / 159 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ↑v_Fin < ↑v_Fin_1 [782b3a] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_2.getScalar i = true ∧ ∀… [9407df] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_2 ∧ 0 < r ∧ r < r_1 [727d9b] | `risk_upper` | `covered-proved` | 1 / 149 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Tensor_1.getScalar v_Fin = true ∧ ∀… [5b0e09] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [e2e99d] | `risk_upper` | `covered-proved` | 1 / 152 | 0 / 0 | 0 |
| `ctx_training_dynamics` | v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ v_Tensor.get… [a475fe] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | Continuous f [1079e1] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ⊤ (empty assumptions) [6f2813] | `risk_upper` | `covered-mixed` | 141 / 0 | 3 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧… [33abf7] | `risk_upper` | `covered-proved` | 1 / 151 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ r_4 ≤ (1 +… [6b1295] | `risk_upper` | `covered-proved` | 2 / 161 | 0 / 0 | 0 |
| `ctx_training_dynamics` | \|1 - r_1 * (OpenTheory.MLPComparison.… [de021b] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∃ i, v_Tensor_1.getScalar i = true [220d8d] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < r ∧ 0 < r_1 ∧ r * ↑(OpenTheory.Rid… [9ca173] | `risk_upper` | `covered-proved` | 1 / 159 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\|… [657466] | `risk_upper` | `covered-proved` | 1 / 143 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (h : Fin k) (i : Fin k_1), ‖f_3 h i… [16b6fb] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (z : γ), ∀ h ∈ v_Finset, v_Continuou… [90f634] | `risk_upper` | `covered-proved` | 1 / 142 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 [1172ae] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_Tw… [4ad0dc] | `risk_upper` | `covered-proved` | 1 / 141 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r [b701bb] | `sample_complexity` | `covered-proved` | 1 / 0 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 [6320ec] | `sample_complexity` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r [aa0aa7] | `sample_complexity` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
| `ctx_training_dynamics` | ⊤ (empty assumptions) [6f2813] | `sample_complexity` | `inherited-disproved` | 0 / 0 | 0 / 1 | 0 |
| `ctx_training_dynamics` | 0 < k ∧ 0 < k_1 ∧ 1 < r [db51f0] | `sample_complexity` | `covered-disproved` | 0 / 0 | 1 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [be6dde] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b :… [fb28aa] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ ‖v_Parameters_1‖ ≤ 2 * r ∧ 0… [fd5102] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ t < k_1, (OpenTheory.DeepResidualSca… [72a8d9] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [612dec] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | LipschitzWith c f [a2174a] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(Open… [61a215] | `stability_robustness` | `covered-proved` | 1 / 5 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (a b : ℝ), \|v_ResidualBranc… [b2a108] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ∀ (a b : ℝ), \|v_TwoLayerNet.act.σ a -… [91d838] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_2 ∧ (OpenTheory.Attention.rowWei… [a41842] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheo… [debd98] | `stability_robustness` | `covered-proved` | 1 / 6 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [60a15b] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | OpenTheory.Generative.ICLLinearAttenti… [952fa0] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧… [7305ef] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r ∧ ∀ (p₁ p₂ y : α), \|ℓ p₁ y - ℓ… [587e52] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
| `ctx_training_dynamics` | ⊤ (empty assumptions) [6f2813] | `stability_robustness` | `covered-mixed` | 4 / 0 | 1 / 0 | 0 |
| `ctx_training_dynamics` | 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin =… [b688fe] | `stability_robustness` | `covered-proved` | 1 / 4 | 0 / 0 | 0 |
