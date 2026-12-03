# OpenTheory Frontier Compression & `[L_R, U_R]` Sharp-Rate Brackets

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

## Substantive Frontier Summary (Audit Toggle: OFF)

- **Frontiers Source:** `lean-graph` · **Brackets Source:** `lean-graph`
- **Top-Down Frontiers:** 661 targets (`true_ceiling`=662, collapsed `inherited_true`=4677, `false_floor`=76, `open_frontier`=11)
- **`[L_R, U_R]` Sharp Brackets:** 53 cells (`sealed`=22, `open-gap`=9, `upper-only`=13, `lower-only`=3, `open`=6)
- **Collapsed Audit Items (`tier1-logical` & vacuity checks):** 10 *(see `audit-view.md` for full Audit Toggle view)*

## Nested Region × Mechanical Lean Target Observable Matrix

| Context | Nested Region | Mechanical Observable | Inherited Ceiling | `[L_R, U_R]` Sharp Bracket | Open Frontier | Bridge |
|---|---|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.CoupledStabilityAndRobustness.quadLogitsVec` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `StatLean.StatisticalLearning.empRisk` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [4ae63c] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [4ae63c] | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetSymProj` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [4ae63c] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [cdd0a2] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [cdd0a2] | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetSymProj` | direct (1); inherited (1 from a04ae63c) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [cdd0a2] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [37967b] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [37967b] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [37967b] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ q ≤ p ∧ 2 ≤ q | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1); inherited (1 from c7f84bbd) | — | — | `white-box-checkable` (white-box) |
| `ctx_coupled_stability_robustness` | ↳ q ≤ p ∧ 2 ≤ q | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `white-box-checkable` (white-box) |
| `ctx_coupled_stability_robustness` | ↳ r * (1 + r_1) < 1 ∧ Real.log 2 / (r * (1 + r_1… [83d342] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ r * (1 + r_1) < 1 ∧ Real.log 2 / (r * (1 + r_1… [83d342] | `OpenTheory.Generative.ModArithDynamics.fourierSymProj` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ r * (1 + r_1) < 1 ∧ Real.log 2 / (r * (1 + r_1… [83d342] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [fecba1] | `OpenTheory.Generative.CoupledStabilityAndRobustness.quadLogitsVec` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [fecba1] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [fecba1] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : α_5), Measurable fun (p : (Fin n → α ×… [56657f] | `OpenTheory.Assumptions.Setting.empRisk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : α_5), Measurable fun (p : (Fin n → α ×… [56657f] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : α_5), Measurable fun (p : (Fin n → α ×… [56657f] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ 2 ≤ p | `OpenTheory.Generative.CoupledStabilityAndRobustness.fourier_circuit_robustness_bracket_task1` | `none` | `open-gap` (L=1, U=2) | — | `white-box-checkable` (white-box) |
| `ctx_coupled_stability_robustness` | ↳ 2 ≤ p | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1); inherited (1 from c7f84bbd) | — | — | `white-box-checkable` (white-box) |
| `ctx_coupled_stability_robustness` | ↳ 2 ≤ p | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `white-box-checkable` (white-box) |
| `ctx_coupled_stability_robustness` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [c66601] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (2 from c7f84bbd, e2179812) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [c66601] | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [c66601] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : α_5), OpenTheory.Generative.CoupledStab… [eb6910] | `OpenTheory.Assumptions.Setting.empRisk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : α_5), OpenTheory.Generative.CoupledStab… [eb6910] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : α_5), OpenTheory.Generative.CoupledStab… [eb6910] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (c : β) (j : γ), OpenTheory.Generative.ModAr… [864886] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (c : β) (j : γ), OpenTheory.Generative.ModAr… [864886] | `OpenTheory.Generative.ModArithPredictiveDynamics.empRidgeLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (c : β) (j : γ), OpenTheory.Generative.ModAr… [864886] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [aaf7a6] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [aaf7a6] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [aaf7a6] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [4d6a8a] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `provably-untestable` (queries) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [4d6a8a] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `provably-untestable` (queries) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (k : Fin k_1), r * f k ≤ 1 / 2 ∧ ∀ (k : Fin… [4d6a8a] | `deriv` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsFiniteMeasure P | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsFiniteMeasure P | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsFiniteMeasure P | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin k), ∑ c : ZMod p, (f i).2 c ^ 2 ≤ 1… [83819c] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin k), ∑ c : ZMod p, (f i).2 c ^ 2 ≤ 1… [83819c] | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin k), ∑ c : ZMod p, (f i).2 c ^ 2 ≤ 1… [83819c] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [345434] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [345434] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [345434] | `OpenTheory.Generative.ModArithPredictiveDynamics.wd_three_regime_phase_diagram` | `none` | **sealed** `Exact 3-regime signal-margin window on …` (L=1, U=2) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [345434] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [85cbbc] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [85cbbc] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | inherited (1 from c9345434) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [85cbbc] | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [85cbbc] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [572212] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [572212] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1); inherited (1 from c9345434) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [572212] | `OpenTheory.Generative.ModArithPredictiveDynamics.lr_phase_diagram` | `none` | **sealed** `Exact 0-gap boundary eta_crit = 2 / (al…` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [572212] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [cc72a1] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [cc72a1] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1); inherited (2 from ba572212, c9345434) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [cc72a1] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [97c31f] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [97c31f] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | inherited (2 from ba572212, c9345434) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [97c31f] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [090737] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [090737] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1); inherited (2 from ba572212, c9345434) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [090737] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [af6902] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [af6902] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | inherited (1 from c9345434) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [af6902] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [7d8b45] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [7d8b45] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1); inherited (1 from c9345434) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [7d8b45] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (y : ZMod q) (j : Fin (2 * p)), OpenTheory.G… [de147d] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (y : ZMod q) (j : Fin (2 * p)), OpenTheory.G… [de147d] | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (y : ZMod q) (j : Fin (2 * p)), OpenTheory.G… [de147d] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [727ee7] | `OpenTheory.Assumptions.Task.Deterministic` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [727ee7] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [727ee7] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsProbabilityMeasure μ | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b0c962] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b0c962] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b0c962] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b0c962] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [51bdf7] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [51bdf7] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [51bdf7] | `StatLean.StatisticalLearning.empRisk` | direct (1); inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [3976b2] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | `none` | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [3976b2] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [3976b2] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [3976b2] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [3976b2] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [291ce4] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [291ce4] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [291ce4] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [291ce4] | `StatLean.StatisticalLearning.risk` | inherited (1 from 833976b2) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [f24ffb] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | `none` | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [f24ffb] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [f24ffb] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [f24ffb] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [f24ffb] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [228846] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [228846] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [228846] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [228846] | `StatLean.StatisticalLearning.risk` | inherited (1 from 99f24ffb) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [bfc1ce] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [bfc1ce] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [bfc1ce] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [bfc1ce] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [caa007] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [caa007] | `OpenTheory.Probability.tvDist` | direct (1); inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [caa007] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b3520c] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b3520c] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b3520c] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [b3520c] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [b84be4] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [b84be4] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Ope… [b84be4] | `StatLean.StatisticalLearning.empRisk` | direct (1); inherited (2 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8ef807] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8ef807] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8ef807] | `StatLean.StatisticalLearning.empRisk` | direct (1); inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [0c3706] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [0c3706] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [0c3706] | `StatLean.StatisticalLearning.empRisk` | inherited (3 from b18ef807, c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [810a98] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [810a98] | `OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_wasserstein1_n_independent_transfer` | `none` | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [810a98] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [810a98] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower` | `open-frontier` | `open` | 1 open (Open Frontier 8 (Rung 4B): sharp matching…) | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [810a98] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β), LipschitzWith c (ℓ θ) ∧ ∀ (θ : β) (… [810a98] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [e739e2] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [e739e2] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [e739e2] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ Inf… [e739e2] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [a2d9bc] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [a2d9bc] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [a2d9bc] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ (Op… [a2d9bc] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : α), 0 ≤ f x ∧ f x ≤ r ∧ MeasureTheory.I… [f15f6c] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : α), 0 ≤ f x ∧ f x ≤ r ∧ MeasureTheory.I… [f15f6c] | `OpenTheory.Probability.tvDist` | direct (1); inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : α), 0 ≤ f x ∧ f x ≤ r ∧ MeasureTheory.I… [f15f6c] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [ce6586] | `OpenTheory.Assumptions.Task.Deterministic` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [ce6586] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [ce6586] | `OpenTheory.Probability.tvDist` | inherited (1 from 10c736ad) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : α), 0 ≤ f θ ∧ f θ ≤ r_1 ∧ ∀ (E : Set α)… [ce6586] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ ∀ (… [b9d6bf] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ ∀ (… [b9d6bf] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : β) (z : α), 0 ≤ ℓ θ z ∧ ℓ θ z ≤ r ∧ ∀ (… [b9d6bf] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [3f8388] | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [3f8388] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [3f8388] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin k), ∑ c : β, (f i).2 c ^ 2 ≤ r_2 ^… [5f6fe0] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin k), ∑ c : β, (f i).2 c ^ 2 ≤ r_2 ^… [5f6fe0] | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin k), ∑ c : β, (f i).2 c ^ 2 ≤ r_2 ^… [5f6fe0] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from c7f84bbd) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `Continuous` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `Insert.insert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Arch.numParams` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `Continuous` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `Insert.insert` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassRate` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | `none` | **sealed** `Exponential depth separation: O(D) para…` (L=3, U=2) | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `OpenTheory.Grammar.Arch.numParams` | direct (1); inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ k_1 + 1 ≤ 2 ^ (k - 2) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [94334a] | `Continuous` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [94334a] | `Insert.insert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [94334a] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [94334a] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [94334a] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [94334a] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ i ∈ v_Finset, OpenTheory.Generative.DepthSep… [94334a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `Continuous` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `Insert.insert` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ k | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [2b1d19] | `Continuous` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [2b1d19] | `Insert.insert` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [2b1d19] | `OpenTheory.Generative.CostVector.params` | inherited (1 from d661a59d) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [2b1d19] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [2b1d19] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [2b1d19] | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [2b1d19] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ ↳ OpenTheory.Generative.DepthSeparationAndHierar… [2b1d19] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | `Continuous` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | `Insert.insert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | `OpenTheory.Generative.CostVector.params` | inherited (2 from bd92ae67, d661a59d) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 1 ≤ k | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `Continuous` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `Insert.insert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `OpenTheory.Generative.CostVector.params` | inherited (2 from bd92ae67, d661a59d) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec` | `none` | **sealed** `Doubly-exponential parameter separation…` (L=3, U=4) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | inherited (2 from 0f7b30fd) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ v_HierTreeSpec.IsSignTree ∧ r_1 ≤ 1 ∧ 0 < r ∧… [0ebdc9] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [1ff70d] | `Continuous` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [1ff70d] | `Insert.insert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [1ff70d] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [1ff70d] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [1ff70d] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [1ff70d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ ℓ < k_1, 0 ≤ f_3 ℓ ∧ ∀ ℓ < k_1, f_3 ℓ ≤ r_1… [1ff70d] | `OpenTheory.l2Norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [d3f2dd] | `Continuous` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [d3f2dd] | `Insert.insert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [d3f2dd] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [d3f2dd] | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [d3f2dd] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [d3f2dd] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ (ℓ : ℕ) (u v w : f ℓ), g ℓ u w ≤ g ℓ u v + g… [d3f2dd] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | `Continuous` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | `Insert.insert` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ k ∧ (k_2 + 1) ^ (k_1 + 1) ≤ 2 ^ (k - 2) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `white-box-checkable` (white-box) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [b719fc] | `Continuous` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [b719fc] | `Insert.insert` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [b719fc] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [b719fc] | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [b719fc] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [b719fc] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [b719fc] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `provably-untestable` (queries) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `Continuous` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `Insert.insert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ v_HierTreeSpec.IsSignTree | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [c2e721] | `Continuous` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [c2e721] | `Insert.insert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [c2e721] | `OpenTheory.Generative.CostVector.params` | inherited (1 from bd92ae67) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [c2e721] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [c2e721] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [c2e721] | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [c2e721] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ OpenTheory.Generat… [c2e721] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f95225] | `Continuous` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f95225] | `Insert.insert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f95225] | `OpenTheory.Generative.CostVector.params` | inherited (1 from bd92ae67) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f95225] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | direct (1); inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f95225] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f95225] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ 8 * (2 ^ k) ^ 2 *… [f95225] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8cbb4f] | `Continuous` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8cbb4f] | `Insert.insert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8cbb4f] | `OpenTheory.Generative.CostVector.params` | inherited (1 from bd92ae67) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8cbb4f] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8cbb4f] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8cbb4f] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8cbb4f] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ v_HierTreeSpec.IsSignTree ∧ ∀ (h : ℕ) (hh : h… [8cbb4f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 3835c671) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `Nat.factorial` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRFailureProb` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [65d88c] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [65d88c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [65d88c] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [6286a6] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [6286a6] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [6286a6] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [081609] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [081609] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from d26286a6) | — | — | `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [081609] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑q * ↑q * Real.log (↑q… [b6c86e] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑q * ↑q * Real.log (↑q… [b6c86e] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑q * ↑q * Real.log (↑q… [b6c86e] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [283e2b] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [283e2b] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [283e2b] | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [283e2b] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [283e2b] | `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_sample_separation` | `none` | `open-gap` (L=2, U=2) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [e9dade] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [e9dade] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [e9dade] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [7ab95c] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [7ab95c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [7ab95c] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [7ab95c] | `StatLean.StatisticalLearning.risk` | inherited (1 from a0e9dade) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [fa886d] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [fa886d] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [fa886d] | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [fa886d] | `StatLean.StatisticalLearning.risk` | inherited (1 from a0e9dade) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [42782d] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [42782d] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [42782d] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRFailureProb` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(g p) ≤ ↑p / 24 *… [476493] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(g p) ≤ ↑p / 24 *… [476493] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(g p) ≤ ↑p / 24 *… [476493] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1ScaleContext` | `none` | **sealed** `Theta(p log p) asymptotic Filter.Tendst…` (L=1, U=1) | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(g p) ≤ ↑p / 24 *… [476493] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRFailureProb` | inherited (1 from 3e42782d) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(g p) ≤ ↑p / 24 *… [476493] | `OpenTheory.Generative.ScaleContext.limitFilter` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ 4 ≤ p | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ 4 ≤ p | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ 4 ≤ p | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ 2 ≤ q | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ 2 ≤ q | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ 2 ≤ q | `OpenTheory.Generative.ModArithArchitectures.foldModMatrix` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ ∃ f_1 ∈ OpenTheory.Assumptions.Instances.Folde… [ee158a] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ ∃ f_1 ∈ OpenTheory.Assumptions.Instances.Folde… [ee158a] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ ∃ f_1 ∈ OpenTheory.Assumptions.Instances.Folde… [ee158a] | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ ∃ f_1 ∈ OpenTheory.Assumptions.Instances.Relab… [6532ac] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ ∃ f_1 ∈ OpenTheory.Assumptions.Instances.Relab… [6532ac] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ ∃ f_1 ∈ OpenTheory.Assumptions.Instances.Relab… [6532ac] | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ ∃ f_1 ∈ OpenTheory.Assumptions.Instances.Relab… [6532ac] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1_online_adversarial_mistake_bound` | `none` | `open-gap` (L=1, U=1) | — | `white-box-checkable` (white-box) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [e2902e] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [e2902e] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | direct (1); inherited (2 from c9ead436) | — | — | `provably-untestable` (samples) |
| `ctx_expanded_assumptions` | ↳ MeasurableSingletonClass α ∧ OpenTheory.Genera… [f76d1f] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ MeasurableSingletonClass α ∧ OpenTheory.Genera… [f76d1f] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ MeasurableSingletonClass α ∧ OpenTheory.Genera… [f76d1f] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(f p) ≤ ↑p / 24 *… [1a6fa1] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(f p) ≤ ↑p / 24 *… [1a6fa1] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(f p) ≤ ↑p / 24 *… [1a6fa1] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRMinimaxErr` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [f5ee1b] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [f5ee1b] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [f5ee1b] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : StatLean.StatisticalLearning.Sample ((Z… [db8e27] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : StatLean.StatisticalLearning.Sample ((Z… [db8e27] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : StatLean.StatisticalLearning.Sample ((Z… [db8e27] | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : StatLean.StatisticalLearning.Sample ((Z… [db8e27] | `OpenTheory.Generative.Task2TightAndNoise.task1_symLabelNoise_erm_pac_bound` | `none` | `open-gap` (L=2, U=2) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : StatLean.StatisticalLearning.Sample ((Z… [db8e27] | `StatLean.StatisticalLearning.risk` | inherited (1 from 5ff5ee1b) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [18da5f] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [18da5f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [18da5f] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [18da5f] | `StatLean.StatisticalLearning.risk` | inherited (1 from 5ff5ee1b) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ f ≠ OpenTheory.Assumptions.Instances.Relabelle… [f472fd] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ f ≠ OpenTheory.Assumptions.Instances.Relabelle… [f472fd] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ f ≠ OpenTheory.Assumptions.Instances.Relabelle… [f472fd] | `StatLean.StatisticalLearning.bestRisk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ f ≠ OpenTheory.Assumptions.Instances.Relabelle… [f472fd] | `StatLean.StatisticalLearning.risk` | inherited (1 from 5ff5ee1b) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ f ≠ OpenTheory.Assumptions.Instances.Relabelle… [834c3e] | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ f ≠ OpenTheory.Assumptions.Instances.Relabelle… [834c3e] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ f ≠ OpenTheory.Assumptions.Instances.Relabelle… [834c3e] | `StatLean.StatisticalLearning.bestRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ f ≠ OpenTheory.Assumptions.Instances.Relabelle… [834c3e] | `StatLean.StatisticalLearning.risk` | inherited (1 from 5ff5ee1b) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 2 ≤ k ∧ 0 < r ∧ r ≤ 1 | `Nat.factorial` | inherited (1 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 2 ≤ k ∧ 0 < r ∧ r ≤ 1 | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from c9ead436) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 2 ≤ k ∧ 0 < r ∧ r ≤ 1 | `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_unbounded_ratio` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `HasDerivAt` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Nat.decLe` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Junta` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.TwoLayerNet.forward` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [4e239f] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1); inherited (1 from f64e239f) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [68654a] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `OpenTheory.Generative.SparseParityFeatureLearning.rawOneStepW1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∈ v_Finset, r_1 ≤ \|OpenTheory.Generative.… [efdbce] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `OpenTheory.TwoLayerNet.W₁` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [c86a0c] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | direct (1); inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.Generative.ContinuousFeatureLearning.mup_one_step_continuous_alignment_prob` | `none` | **sealed** `O(d / (n * eps)) continuous w*-blind μP…` (L=3, U=3) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD` | `open-frontier` | `open` | 1 open (Open Frontier 7 (Rung 2B): unrestricted j…) | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.TwoLayerNet.W₁` | inherited (1 from cdc86a0c) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin k), MeasureTheory.Integrable (fun (… [135701] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `OpenTheory.FeatureStep.preactivation` | direct (1); inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `OpenTheory.TwoLayerNet.W₁` | inherited (1 from cdc86a0c) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv v_ActivationFunction.σ 0 = r ∧ v_Activat… [90edbf] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ v_MvPolynomial.totalDegree < v_Finset.card | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1); inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin k_1), (OpenTheory.Generative.Sparse… [2a9b44] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ v_Finset_1, (g u).totalDegree < v_Finset.card | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [91ddf6] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix ∧ 0 < n ∧… [6fcf7e] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity` | `open-frontier` | `open` | 1 open (Open Frontier 6 (Rung 2A): unrestricted j…) | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | `none` | **sealed** `Exponential separation: poly(k, log d) …` (L=3, U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [e17f18] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [3a8c01] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `OpenTheory.Generative.SparseParityFeatureLearning.learnedW1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin k → ZMod 2), \|OpenTheory.Generativ… [8220ad] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [95c7a1] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin n), ∫ (x : Fin n → ℝ), x j ∂S = 0 ∧… [add6d6] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [957dfc] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `OpenTheory.FeatureStep.preactivation` | direct (1); inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ \|v_TwoLayerNet.W₂ 0 v_Fin\| ≤ (OpenTheory.NTK… [a31a88] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `Nat.choose` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ k_2 ≤ k | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `Nat.choose` | direct (1); inherited (1 from ba4a87b4) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ ↳ k_2 ≤ k ∧ 1 ≤ k_2 | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `HasDerivAt` | inherited (3 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `Nat.decLe` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.Generative.ContinuousFeatureLearnin… [5b1d49] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from a3aea0bc) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `Dvd.dvd` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `Finset.filter` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `Nat.Prime` | direct (5) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.CostVector.params` | `none` | **sealed** `Exact factor-p parameter savings (p*q v…` (L=2, U=3) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | direct (4) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.WellPosedSetting` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 88ba81b8) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ¬q ∣ p ∧ 2 ≤ q ∧ q < p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 5 ≤ k | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 5 ≤ k | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 5 ≤ k | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 5 ≤ k | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 5 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 5 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 5 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 5 ≤ k | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 17 ≤ k | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 17 ≤ k | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 17 ≤ k | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 17 ≤ k | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 17 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 17 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 17 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 17 ≤ k | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | `OpenTheory.Generative.ModArithDynamics.fourierTask2Readout` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [486727] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `TorchLean.Tensor.getScalar` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | `OpenTheory.Generative.ModArithDynamics.foldedGDTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [8c7636] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ q < p | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ q < p | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Assumptions.Task.IsAddHom` | `false-floor` | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (2) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | direct (1) | **sealed** `Exact \|Stab\| = 2 < p - 1, \|H_{p,q}\|…` (L=1, U=2) | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.FoldedModAdd.folded_iid_uniform_bound` | `none` | `open-gap` (L=2, U=1) | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 07367525) | `open-gap` (L=3, U=1) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da7710] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [e77403] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | `false-floor` | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [f3aa39] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [33b5b9] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `Nat.factorial` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [6cd5d1] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p), ENNReal.ofReal r ≤ f… [23ebd3] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ ↑k ≤ ↑p / 8 * Real.log… [a020cf] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound` | `none` | `lower-only` (L=5) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p ∧ 17 ≤… [246190] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Specs.Generative.ModArithMaster.Task2PredictiveCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [871f9b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung1DiscreteGroupCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | direct (1); inherited (1 from 07367525) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.GuardedContaminated` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_sharp_theta_q_div_psq_bracket` | `none` | **sealed** `Theta(q / p^2) exact same-observable ex…` (L=1, U=1) | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 5 ≤ p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 07367525, 47e044bc) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Generative.GuardedContaminated` | direct (1); inherited (1 from 47e044bc) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [e67909] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 07367525, 47e044bc) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Generative.GuardedContaminated` | direct (1); inherited (1 from 47e044bc) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ e ≤ 1 ∧ 5 ≤ p ∧ ENNReal.ofReal (… [d416b2] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 07367525, 47e044bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 47e044bc) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound` | `none` | `lower-only` (L=3) | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) ∧ 5 ≤ p… [f8e7cb] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `Nat.descFactorial` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 07367525, 47e044bc) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | inherited (1 from 1cf8e7cb) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 47e044bc) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fec30e] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 07367525, 47e044bc) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 47e044bc) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.SelectionBiase… [8a5945] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `provably-untestable` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [c64105] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ Nat.Prime p ∧ 0 < r ∧ Nat.Prime q ∧ q < p ∧ r… [5dec68] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 07367525) | `open-gap` (L=3, U=1) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [c73f70] | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task2_DeepNonlinearCompositionalGrokking` | `open-frontier` | `open` | 1 open (Open Frontier 2: unrestricted arbitrary-d…) | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [ecd874] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 336e72ba) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedPermEquiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 07367525) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s_1 ∈ OpenTheory.Assumptions.Instances.FoldedM… [bf8a09] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ Nat.Prime q | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ Nat.Prime q | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ Nat.Prime q | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ Nat.Prime q | `OpenTheory.Assumptions.Task.IsAddHom` | `false-floor` | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ Nat.Prime q | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ Nat.Prime q | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ Nat.Prime q | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ Nat.Prime q | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ Nat.Prime q | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < r ∧ 48 * ↑p *… [53667c] | `Set.Ioo` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ ↑n ≤ ↑p * ↑p / (16 * ↑q) * Real.… [64b911] | `OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_Task2_TightWorExactRecoveryUpper` | `open-frontier` | `open` | 1 open (Open Frontier 5: matching O((p² / q) log(…) | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [629173] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 22796579) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ ↳ 1 ≤ q ∧ 2 ≤ p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | direct (1); inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | `Dvd.dvd` | direct (1); inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ Nat.Prime k ∧ Nat.Prime k_1 ∧ k_1 < k | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ k ≤ p * p ∧ 1 ≤ k | `Dvd.dvd` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ k ≤ p * p ∧ 1 ≤ k | `Finset.filter` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ k ≤ p * p ∧ 1 ≤ k | `Nat.Prime` | inherited (5 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ k ≤ p * p ∧ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ k ≤ p * p ∧ 1 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ k ≤ p * p ∧ 1 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ k ≤ p * p ∧ 1 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_folded_modadd` | ↳ k ≤ p * p ∧ 1 ≤ k | `OpenTheory.Generative.WellPosedSetting` | direct (1); inherited (1 from 7c1d02ff) | — | — | `white-box-checkable` (white-box) |
| `ctx_full` | ↳ CostLeYZ(g, B₂) | `pred:CostLeXZ` | `false-floor` | — | — | `white-box-checkable` (white-box) |
| `ctx_full` | ↳ ↳ CostLeYZ(g, B₂) ∧ CostLeXY(f, B₁) | `pred:CostLeXZ` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_full` | ↳ ProbLeX(E₂, δ₂) | `pred:ProbLeX` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ProbLeX(E₁, δ₁) ∧ ProbLeX(E₂, δ₂) | `pred:ProbLeX` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ContinuousXZ(compXYZ(g, f)) | `pred:MeasurableXZ` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `pred:ContinuousXZ` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `pred:MeasurableXZ` | inherited (1 from b73595e4) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:ContinuousXY` | inherited (1 from 73adb929) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:ContinuousXZ` | inherited (1 from 3a1a06ee) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:LipschitzXZ` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:MeasurableXY` | inherited (1 from a6404188) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:MeasurableXZ` | inherited (1 from b73595e4) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ContinuousYZ(g) ∧ ContinuousXY(f) | `pred:ContinuousXZ` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ContinuousYZ(g) ∧ ContinuousXY(f) | `pred:MeasurableXY` | inherited (1 from a6404188) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ContinuousYZ(g) ∧ ContinuousXY(f) | `pred:MeasurableXZ` | inherited (1 from b73595e4) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ MeasurableXY(f) | `pred:ContinuousXY` | `open-frontier` | `open` | 1 open (ContinuousXY(f)) | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ContinuousXY(f) | `pred:LipschitzXY` | `false-floor` | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ContinuousXY(f) | `pred:MeasurableXY` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:ContinuousXY` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:CostLeXY` | `open-frontier` | `open` | 1 open (CostLeXY(f, B₁)) | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:LipschitzXZ` | `false-floor` | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:MeasurableXY` | inherited (1 from a6404188) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ CostLeXY(f, B₁) | `pred:CostLeXZ` | `false-floor` | — | — | `white-box-checkable` (white-box) |
| `ctx_full` | ↳ LipschitzYZ(L₂, g) | `pred:LipschitzXZ` | `false-floor` | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ProbLeX(E₁, δ₁) | `pred:ProbLeX` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [b797e7] | `OpenTheory.Generative.GenerativeModelingTheory.discreteExpectedLogLik` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [b797e7] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [b797e7] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [b797e7] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x_1 : α) (z : β), 0 < OpenTheory.Generative… [b797e7] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [79257f] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [79257f] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [79257f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [79257f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [79257f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [da6e95] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [da6e95] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [da6e95] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [da6e95] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel (ctx.decoder… [da6e95] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [f6458b] | `InformationTheory.klDiv` | direct (1); inherited (1 from e3da6e95) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [f6458b] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [f6458b] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [f6458b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [f6458b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (a : ZMod 2), 0 ≤ f a ∧ ∀ (a : ZMod 2), f a… [b73f00] | `InformationTheory.klDiv` | direct (1); inherited (1 from e3da6e95) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (a : ZMod 2), 0 ≤ f a ∧ ∀ (a : ZMod 2), f a… [b73f00] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (a : ZMod 2), 0 ≤ f a ∧ ∀ (a : ZMod 2), f a… [b73f00] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (a : ZMod 2), 0 ≤ f a ∧ ∀ (a : ZMod 2), f a… [b73f00] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (a : ZMod 2), 0 ≤ f a ∧ ∀ (a : ZMod 2), f a… [b73f00] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [618b20] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [618b20] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [618b20] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [618b20] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [618b20] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ OpenTheory.… [1e50e2] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ OpenTheory.… [1e50e2] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ OpenTheory.… [1e50e2] | `OpenTheory.Probability.wasserstein1` | direct (1); inherited (1 from 07618b20) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ OpenTheory.… [1e50e2] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ OpenTheory.… [1e50e2] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ OpenThe… [ca9482] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ OpenThe… [ca9482] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ OpenThe… [ca9482] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ OpenThe… [ca9482] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ OpenThe… [ca9482] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [1c0874] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | direct (1); inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [1c0874] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [1c0874] | `OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk` | `none` | **sealed** `Exact factor-K worst-vs-average ratio (…` (L=1, U=2) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [1c0874] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [1c0874] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.toMeas.dataLaw (ct… [9ac8c1] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.toMeas.dataLaw (ct… [9ac8c1] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.toMeas.dataLaw (ct… [9ac8c1] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.toMeas.dataLaw (ct… [9ac8c1] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.toMeas.dataLaw (ct… [9ac8c1] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [da3b25] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [206095] | `InformationTheory.klDiv` | inherited (1 from f5da3b25) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [206095] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [206095] | `OpenTheory.Generative.GenerativeModelingTheory.reverseChain_tvDist_le_sqrt_sum` | `none` | `upper-only` (U=4) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [206095] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [206095] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [206095] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ctx.toMetric.toMeas.dataLaw = OpenTheory.Gener… [206095] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [64789e] | `InformationTheory.klDiv` | inherited (1 from f5da3b25) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [64789e] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [64789e] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [64789e] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [64789e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [64789e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [81c28c] | `InformationTheory.klDiv` | inherited (1 from f5da3b25) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [81c28c] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [81c28c] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [81c28c] | `OpenTheory.Probability.wasserstein1` | direct (1); inherited (1 from 7764789e) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [81c28c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ LipschitzWi… [81c28c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx.toMeas.… [c53b78] | `InformationTheory.klDiv` | inherited (1 from f5da3b25) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx.toMeas.… [c53b78] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx.toMeas.… [c53b78] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx.toMeas.… [c53b78] | `OpenTheory.Probability.wasserstein1` | direct (1); inherited (2 from 7764789e, a281c28c) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx.toMeas.… [c53b78] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ∀ (z : α), edist (f z) (g z) ≤ e ∧ ctx.toMeas.… [c53b78] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [ddcd86] | `InformationTheory.klDiv` | inherited (1 from f5da3b25) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [ddcd86] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [ddcd86] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [ddcd86] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [ddcd86] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith c f ∧ MeasureTheory.IsProbabilit… [ddcd86] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < k, InformationTheory.klDiv ((OpenTheory.… [2b67f2] | `InformationTheory.klDiv` | direct (1); inherited (1 from f5da3b25) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < k, InformationTheory.klDiv ((OpenTheory.… [2b67f2] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < k, InformationTheory.klDiv ((OpenTheory.… [2b67f2] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < k, InformationTheory.klDiv ((OpenTheory.… [2b67f2] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < k, InformationTheory.klDiv ((OpenTheory.… [2b67f2] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ 2 ≤ k | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_generative_dro` | ↳ 2 ≤ k | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `white-box-checkable` (white-box) |
| `ctx_generative_dro` | ↳ 2 ≤ k | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `white-box-checkable` (white-box) |
| `ctx_generative_dro` | ↳ 2 ≤ k | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `white-box-checkable` (white-box) |
| `ctx_generative_dro` | ↳ 2 ≤ k | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `white-box-checkable` (white-box) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [96201d] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [96201d] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [96201d] | `OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [96201d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ v_Finset, ∀ (z : β × γ), OpenTheory.Gene… [96201d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [bd8ff1] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [bd8ff1] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [bd8ff1] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [bd8ff1] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [bd8ff1] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [c594ca] | `InformationTheory.klDiv` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [c594ca] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [c594ca] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [c594ca] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [c594ca] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [fd7059] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [fd7059] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [fd7059] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [fd7059] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ (ctx.marginalGen x).compProd κ = OpenTheory.Ge… [fd7059] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ Measure… [6f8573] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ Measure… [6f8573] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ Measure… [6f8573] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ Measure… [6f8573] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ProbabilityTheory.IsMarkovKernel κ_1 ∧ Measure… [6f8573] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from 7427a339) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ_1 | `OpenTheory.Probability.tvDist` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [31c981] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 853c3b97) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [31c981] | `OpenTheory.Probability.IsCoupling` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsProbabilityMeasure μ_1 ∧ Measu… [31c981] | `OpenTheory.Probability.tvDist` | direct (1) | `open-gap` (L=2, U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ∀ (θ : β), r ≤ g θ + f_2 θ ∧ MeasureTheory.IsP… [47a716] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 853c3b97) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ∀ (θ : β), r ≤ g θ + f_2 θ ∧ MeasureTheory.IsP… [47a716] | `OpenTheory.Probability.IsCoupling` | inherited (1 from cc31c981) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ∀ (θ : β), r ≤ g θ + f_2 θ ∧ MeasureTheory.IsP… [47a716] | `OpenTheory.Probability.tvDist` | direct (1); inherited (1 from cc31c981) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [6a01f4] | `InformationTheory.klDiv` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [6a01f4] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 853c3b97) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [6a01f4] | `OpenTheory.Probability.IsCoupling` | inherited (1 from cc31c981) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [6a01f4] | `OpenTheory.Probability.tvDist` | inherited (2 from 4647a716, cc31c981) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ LipschitzWith c f ∧ OpenTheory.Probability.was… [77dec2] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 853c3b97) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ LipschitzWith c f ∧ OpenTheory.Probability.was… [77dec2] | `OpenTheory.Probability.IsCoupling` | inherited (1 from cc31c981) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ LipschitzWith c f ∧ OpenTheory.Probability.was… [77dec2] | `OpenTheory.Probability.tvDist` | inherited (1 from cc31c981) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ LipschitzWith c f ∧ OpenTheory.Probability.was… [77dec2] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun (ω :… [4c4f19] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 853c3b97) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun (ω :… [4c4f19] | `OpenTheory.Probability.IsCoupling` | inherited (1 from cc31c981) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ∀ (θ : β), r ≤ f θ + g θ ∧ Measurable fun (ω :… [4c4f19] | `OpenTheory.Probability.tvDist` | direct (1); inherited (1 from cc31c981) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [277ce2] | `InformationTheory.klDiv` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [277ce2] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 853c3b97) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [277ce2] | `OpenTheory.Probability.IsCoupling` | inherited (1 from cc31c981) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | ↳ ↳ ↳ InformationTheory.klDiv μ μ_1 ≠ ⊤ ∧ ∀ (θ : β),… [277ce2] | `OpenTheory.Probability.tvDist` | inherited (2 from 084c4f19, cc31c981) | — | — | `provably-untestable` (samples) |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s_1.population ∧… [78fea2] | `MeasureTheory.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [b5116d] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [b5116d] | `MeasureTheory.tvDist` | inherited (1 from ed78fea2) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [a25d14] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s_1.population ∧… [a25d14] | `MeasureTheory.tvDist` | inherited (1 from ed78fea2) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | `MeasureTheory.IsFiniteMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Probability.tvDist` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [566124] | `InformationTheory.klDiv` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f… [566124] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 853c3b97) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Exact.Net.eval` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Generative.PairedContext.left` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Generative.SaddleContext.maximinVal` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Arch.numParams` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | direct (5) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `OpenTheory.Sound` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `Optim.Step.parameters` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ⊤ (empty assumptions) | `TorchLean.Tensor.getScalar` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `Measurable` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure μ | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `Measurable` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : Fin k_3), (g i).bias = 0 ∧ v_LinearSpec… [c3205b] | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_1 = 0 | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ v_Tensor_3 = 0 ∧ v_Tensor_1 = 0 | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `Measurable` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `ProbabilityTheory.IsMarkovKernel` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ StandardBorelSpace (α × β) ∧ MeasurableSinglet… [5ca9c0] | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `Measurable` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [3677c7] | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `Measurable` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : α), ProbabilityTheory.IsMarkovKernel (c… [1063b8] | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `Measurable` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `Measurable` | inherited (2 from aca9a041, fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `MeasureTheory.IsProbabilityMeasure` | direct (1); inherited (1 from eab0abb9) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from eab0abb9) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [106d9e] | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomo… [7f3cb8] | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `Optim.Step.parameters` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_AdamWState.optimizerState.weightDecay = 0 | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Generative.seqRollout_canonical` | `none` | `upper-only` (U=8) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `MeasureTheory.IsProbabilityMeasure` | direct (1); inherited (1 from eab0abb9) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from eab0abb9) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated P Q e S | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `Measurable` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | direct (2); inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffin… [115565] | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `Measurable` | direct (1); inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `Measurable` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `OpenTheory.Exact.InBox` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify v_Net v_Rules v_Pa… [885c77] | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `white-box-checkable` (white-box) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ v_Tensor_3 = 0 | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `Measurable` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Assumptions.Sampling.IID` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Exact.Net.eval` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Generative.PairedContext.left` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `OpenTheory.Sound` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `Optim.Step.parameters` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure P | `TorchLean.Tensor.getScalar` | inherited (1 from fc9a880c) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `Continuous` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `Nat.Prime` | direct (5) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `NeZero` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.GroupLaw` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.GuardedContaminated` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | direct (1) | **sealed** `Theta(p) hidden width / model dim / SSM…` (L=2, U=3) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.RelabelledModAddNeural.logits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [abf55d] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 8cb81f37) | **sealed** `Theta(p log p)` (L=2, U=2) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [fd85a1] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.GuardedSelectionBiased (… [a93b48] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [55acf5] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (2 from 8cb81f37, ef55acf5) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | direct (1); inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [aa7c27] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_4 ^ 2 < 1 / 2 ∧ r_5 <… [a737bc] | `OpenTheory.Specs.Generative.ModArithMaster.Task1PredictiveCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.RelabelledModAddNeural.adamWTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [6b5d2d] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Generative.ModArithDynamics.TwoLayerFactorState.a` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 0 < v_TwoLayerFactorState.a x ∧ v_TwoLayerFact… [eabee9] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin k, ℓ c j * ℓ_1 (… [0ffa57] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Generative.ModArithDynamics.TwoLayerFactorState.a` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), v_TwoLayerFactorState.a k = v_T… [390992] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Generative.ModArithDynamics.fourierTask1Readout` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [4ba65f] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [da2118] | `OpenTheory.Generative.RelabelledModAddSampling.iidDatasetLaw` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 8cb81f37) | **sealed** `Theta(p log p)` (L=2, U=1) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π 0 → OpenTheory.Assumptio… [3ee176] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [6f8dbb] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | direct (1); inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Generative.ModArithDynamics.quadL2NormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≠ 0 ∧ 2 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 4c306711, 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 8cb81f37) | **sealed** `Theta(p log p)` (L=4, U=1) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p ∧ 0 < r ∧ 8 * ↑p * Real.log (4 * ↑p / r)… [d83764] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 4c306711, 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (2 from 61d83764, 8cb81f37) | **sealed** `Theta(p log p)` (L=2, U=3) | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 4c306711, 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [300ad2] | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_DeepNonlinearAdamWGrokking` | `open-frontier` | `open` | 1 open (Open Frontier 1: unrestricted arbitrary-d…) | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (3 from 61d83764, 75300ad2) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [1440d3] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 4c306711, 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [59ceba] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 4c306711, 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 8cb81f37) | **sealed** `Theta(1 / p) breakdown threshold` (L=1, U=1) | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [a87b5f] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 4c306711, 8cb81f37) | — | — | `provably-untestable` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | direct (1) | **sealed** `Theta(log(1 / a_0) / eta)` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ r ≤ 1 / 2 ∧ r_3 < 1 / 2 ∧ 2 ≤ p ∧ r_1 < r_2 ∧… [17604a] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 4c306711, 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 8cb81f37) | **sealed** `Theta((p / c) log p) with c = 0 blind-s…` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [754427] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 4c306711, 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Generative.ModArithDynamics.VecAdamState.params` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [3f625f] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Generative.ModArithDynamics.VecAdamState.params` | direct (1); inherited (1 from a73f625f) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ↳ v_VecAdamState.v2 x = 0 ∧ v_VecAdamState.m1 x… [b70369] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `provably-untestable` (queries) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [58eba6] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ k | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.depthLTransformerLogits` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ k_1 ∧ 1 ≤ k | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 081257c4) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithArchitectures.deepReLULogits` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithArchitectures.depthLTransformerLogits` | inherited (1 from 38122c0e) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ k ∧ 2 * p ≤ k_1 | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 081257c4) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ k | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 081257c4) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ k | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 081257c4) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ k | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 081257c4) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `Continuous` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `NeZero` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime k | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 081257c4) | — | — | `white-box-checkable` (white-box) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Generative.ModArithDynamics.spectralGrad` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [bee63b] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 081257c4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.ModArithDynamics.spectralGrad` | inherited (1 from 54bee63b) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetSymProj` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [a00104] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 081257c4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.ModArithDynamics.spectralGrad` | inherited (1 from 54bee63b) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.ModArithDynamics.spectralMomentumTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetSymProj` | inherited (1 from ada00104) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (x : ZMod p × ZMod p) (y : α), ℓ x y = OpenT… [449366] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 081257c4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Generative.GuardedContaminated` | direct (1); inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ e ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ e ∧ 4 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Generative.ModArithDynamics.spectralMomentumTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (y : β), ℓ_1 (ℓ_3 y) = ℓ_3 y ∧ ∀ (x : α) (y… [f221e9] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | direct (1); inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [1ee794] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `Continuous` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `Nat.Prime` | inherited (5 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `NeZero` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 17 ≤ p ∧ ↑k ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 8cb81f37) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `HasDerivAt` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ScaleContext.limitFilter` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.InContextRetrieval.iclRowWeights` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 0 ≤ r_1 | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 0 ≤ r_1 | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * OpenTheory.Generative.ICLLinearAttention… [896a6e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ r_1 * (r + 2 * v_BoundedPromptSpace.R_Φ ^ 2) ≤… [3e5336] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | `OpenTheory.Generative.SequenceArchSeparation.causalRecurrentPred` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [7f8ec8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↑v_Fin < ↑v_Fin_1 | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↑v_Fin < ↑v_Fin_1 | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↑v_Fin < ↑v_Fin_1 | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↑v_Fin < ↑v_Fin_1 | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↑v_Fin < ↑v_Fin_1 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↑v_Fin < ↑v_Fin_1 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↑v_Fin < ↑v_Fin_1 | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↑v_Fin < ↑v_Fin_1 | `OpenTheory.InContextRetrieval.iclRowWeights` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↑v_Fin < ↑v_Fin_1 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ v_ICLRegime.κ₄ = 3 | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ v_ICLRegime.κ₄ = 3 | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ v_ICLRegime.κ₄ = 3 | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | direct (1); inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ v_ICLRegime.κ₄ = 3 | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ v_ICLRegime.κ₄ = 3 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ v_ICLRegime.κ₄ = 3 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ v_ICLRegime.κ₄ = 3 | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ v_ICLRegime.κ₄ = 3 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `provably-untestable` (queries) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `provably-untestable` (queries) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `provably-untestable` (queries) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLScaleBase.σ₂` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | **sealed** `Exact Bayes-optimal ICL MSE d*(d + kapp…` (L=2, U=4) | — | `provably-untestable` (queries) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `provably-untestable` (queries) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `provably-untestable` (queries) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `provably-untestable` (queries) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑v_ICLScaleBase.d… [9edf8b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `provably-untestable` (queries) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [a10c38] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4d84c6] | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4d84c6] | `OpenTheory.Generative.CostVector.params` | direct (1); inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4d84c6] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4d84c6] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4d84c6] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4d84c6] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4d84c6] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4d84c6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < r ∧ 1 ≤ k_2 | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < r ∧ 1 ≤ k_2 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `OpenTheory.Generative.SequenceArchSeparation.attnLogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn` | `none` | **sealed** `Unbounded separation as context length …` (L=5, U=4) | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ r ∧ 1 ≤ k_1 ∧ 0 < 1 - 2 * (2 * ↑k_1 * Real… [0faff5] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * r * v_ICLRegime.cEff ≤ 1 ∧ 0 < r | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ k | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ 2 ≤ k | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ 2 ≤ k | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ 2 ≤ k | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ 2 ≤ k | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ 2 ≤ k | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ 2 ≤ k | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ 2 ≤ k | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ 2 ≤ k | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `white-box-checkable` (white-box) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | inherited (1 from c038e46f) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [828bfc] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `HasDerivAt` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | inherited (1 from c038e46f) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [8c4437] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 7a061960) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `Finite` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.Bounded01` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Accepts` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Generative.BridgePropagation.NatCostBudget.toCostVector` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.LocalToGlobal` | direct (7) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.linearityCheck` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `Rat.cast` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [36d2b2] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [36d2b2] | `OpenTheory.Bridge.Generative.BridgePropagation.NatCostBudget.toCostVector` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [36d2b2] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ∀ (x : α), x + x = 0 | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (x : α), x + x = 0 | `OpenTheory.Bridge.LocalToGlobal` | direct (1); inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (x : α), x + x = 0 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (x : α), x + x = 0 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.LocalToGlobal` | inherited (8 from 378acdf3, 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [69ab5a] | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [69ab5a] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [69ab5a] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ E ≤ e ∧ MeasureTheory.IsProbabilityMeasure μ… [5eeefd] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ E ≤ e ∧ MeasureTheory.IsProbabilityMeasure μ… [5eeefd] | `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ E ≤ e ∧ MeasureTheory.IsProbabilityMeasure μ… [5eeefd] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (k : Fin k), ENNReal.ofReal (f_2 k + r) ≤ e_… [fb830e] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (2 from 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ∀ (k : Fin k), ENNReal.ofReal (f_2 k + r) ≤ e_… [fb830e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [e5aae2] | `OpenTheory.Assumptions.Holds` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [e5aae2] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ e ≤ e_1 ∧ OpenTheory.Assumptions.Holds (OpenTh… [e5aae2] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ Real.log (1 / r_1) / (8 * r ^ 2) ≤ ↑n ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.Bridge.Accepts` | direct (1); inherited (2 from 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Real.log (1 / r_1) / (8 * r ^ 2) ≤ ↑n ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ decide (Fintype.card α ≤ k) = true | `Finite` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ decide (Fintype.card α ≤ k) = true | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ decide (Fintype.card α ≤ k) = true | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [4e04b0] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [4e04b0] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [4e04b0] | `StatLean.StatisticalLearning.risk` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ ρ ∈ E_1, MeasureTheory.IsProbabilityMeasure… [b3e03c] | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ ρ ∈ E_1, MeasureTheory.IsProbabilityMeasure… [b3e03c] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ ρ ∈ E_1, MeasureTheory.IsProbabilityMeasure… [b3e03c] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ v_Prop → E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1… [785e6e] | `MeasureTheory.Measure.prod` | direct (1) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ v_Prop → E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1… [785e6e] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ v_Prop → E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1… [785e6e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ e ≤ e_1 | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ e ≤ e_1 | `OpenTheory.Bridge.LocalToGlobal` | direct (1); inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ℓ x ∈ v_Finset ∧ ∀ (z : α × β), ℓ x z = 0 ∨ ℓ… [478aeb] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ℓ x ∈ v_Finset ∧ ∀ (z : α × β), ℓ x z = 0 ∨ ℓ… [478aeb] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ℓ x ∈ v_Finset ∧ ∀ (z : α × β), ℓ x z = 0 ∨ ℓ… [478aeb] | `StatLean.StatisticalLearning.empRisk` | direct (1) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsFiniteMeasure P | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsFiniteMeasure P | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsFiniteMeasure P | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [4eb330] | `OpenTheory.Assumptions.Architecture.DepthLE` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [4eb330] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [4eb330] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ p | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ p | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ p | `OpenTheory.Bridge.linearityCheck` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ p | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [322900] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [322900] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [322900] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ Nonempty (ZMod p) ∧ NeZero p ∧ Meas… [0fc51b] | `MeasureTheory.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ Nonempty (ZMod p) ∧ NeZero p ∧ Meas… [0fc51b] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ Nonempty (ZMod p) ∧ NeZero p ∧ Meas… [0fc51b] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [52e6a5] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [52e6a5] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [52e6a5] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ OpenTheory.A… [590346] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ OpenTheory.A… [590346] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ OpenTheory.A… [590346] | `OpenTheory.Probability.IsCoupling` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [29a1ce] | `OpenTheory.Assumptions.Architecture.DepthLE` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [29a1ce] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [29a1ce] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [e6a41e] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (2 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [e6a41e] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee` | `none` | **sealed** `O(1) n-independent stability ceiling b …` (L=2, U=3) | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [e6a41e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ q < p | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ q < p | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from a458e54b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ q < p | `OpenTheory.Bridge.LocalToGlobal` | direct (1); inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ r_1 ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (1 from daddbe08) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ r_1 ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from a458e54b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ r_1 ∧ q < p | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ r_1 ∧ q < p | `OpenTheory.Bridge.LocalToGlobal` | inherited (8 from 648fae9b, daddbe08) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ q ≤ p ∧ 2 ≤ q | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ q ≤ p ∧ 2 ≤ q | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ q ≤ p ∧ 2 ≤ q | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [61cc5a] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [61cc5a] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [61cc5a] | `Rat.cast` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [9e9961] | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [9e9961] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [9e9961] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ∃ (f_1 : α → β) (g_1 : α → β), Measurable f_1… [6de0b8] | `OpenTheory.Assumptions.Sampling.labelled` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∃ (f_1 : α → β) (g_1 : α → β), Measurable f_1… [6de0b8] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∃ (f_1 : α → β) (g_1 : α → β), Measurable f_1… [6de0b8] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p… [4f3330] | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p… [4f3330] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ decide (∀ (p : α × β), 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p… [4f3330] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ μ E ≤ e ∧ MeasureTheory.IsFiniteMeasure μ ∧ EN… [42ae0a] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ E ≤ e ∧ MeasureTheory.IsFiniteMeasure μ ∧ EN… [42ae0a] | `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ E ≤ e ∧ MeasureTheory.IsFiniteMeasure μ ∧ EN… [42ae0a] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [864426] | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | direct (3) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [864426] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (d : Fin n → α × β), A d ≤ 1 ∧ ∀ ρ ∈ E, Meas… [864426] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ 0 < k | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 0 < k | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 0 < k | `OpenTheory.Bridge.Sampling.Accepts` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ v_EmpiricalDatasetLocalizationCert.loss x ∈ v_… [c1f71e] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ v_EmpiricalDatasetLocalizationCert.loss x ∈ v_… [c1f71e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ v_EmpiricalDatasetLocalizationCert.loss x ∈ v_… [c1f71e] | `OpenTheory.Bridge.Sampling.Accepts` | inherited (1 from 4879f1f7) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ v_EmpiricalDatasetLocalizationCert.loss x ∈ v_… [c1f71e] | `StatLean.StatisticalLearning.empRisk` | direct (1) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [b3b424] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [b3b424] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [b3b424] | `OpenTheory.Bridge.Sampling.Accepts` | direct (1); inherited (1 from 4879f1f7) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ v_Finset, Measurable t ∧ ∀ t ∈ v_Finset,… [b3b424] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [ecacd7] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [ecacd7] | `OpenTheory.Bridge.Generative.FoldedModTester.foldedSettingDataLaws` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A… [ecacd7] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ MeasureTheor… [af85b5] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ MeasureTheor… [af85b5] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ NeZero p ∧ k ≤ p * p ∧ MeasureTheor… [af85b5] | `OpenTheory.Probability.IsCoupling` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [ba6eb7] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [ba6eb7] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [ba6eb7] | `Rat.cast` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ u = true → v_Prop ∧ u_1 = true → v_Prop_1 ∧ (u… [ce5edd] | `Bool.and` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ u = true → v_Prop ∧ u_1 = true → v_Prop_1 ∧ (u… [ce5edd] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ u = true → v_Prop ∧ u_1 = true → v_Prop_1 ∧ (u… [ce5edd] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (3); inherited (2 from 648fae9b) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 0 ≤ r_1 | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 0 ≤ r_1 | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal` | `open-frontier` | `open` | 1 open (Open Frontier 3: dimension-independent O(…) | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [6237c2] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [6237c2] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ (OpenTheory.Probability.tvDist P Q).toReal ≤ r… [6237c2] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [9fc9df] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [9fc9df] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [9fc9df] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [a49add] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [a49add] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [a49add] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (2); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ r + r_1 ≤ 1 / 6 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [ff68b6] | `OpenTheory.Bridge.Accepts` | direct (2); inherited (7 from 2fbf8b64, 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s.model = OpenTheory.Bridge.Demo.pairLinear ∧… [ff68b6] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (S : Fin n → α) (i : Fin n) (z' : α), \|A S… [594686] | `Function.update` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (S : Fin n → α) (i : Fin n) (z' : α), \|A S… [594686] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (S : Fin n → α) (i : Fin n) (z' : α), \|A S… [594686] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (W W' : β → γ → ℝ) (z : α × β), \|ℓ_2 W z -… [ef404e] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (W W' : β → γ → ℝ) (z : α × β), \|ℓ_2 W z -… [ef404e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (W W' : β → γ → ℝ) (z : α × β), \|ℓ_2 W z -… [ef404e] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [41ea6c] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [41ea6c] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [41ea6c] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Assumptions.Holds` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [d7168d] | `OpenTheory.Assumptions.Holds` | inherited (2 from ad6c6f0e) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [d7168d] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [d7168d] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8e586a] | `OpenTheory.Assumptions.Holds` | inherited (2 from ad6c6f0e) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8e586a] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (6 from 2fbf8b64, 38d7168d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8e586a] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Assumptions.Holds` | direct (2); inherited (2 from ad6c6f0e) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, Measurable g ∧ e ≠ ⊤ ∧ 0 ≤ r_1 | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [3976a4] | `OpenTheory.Assumptions.Holds` | inherited (2 from ad6c6f0e) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [3976a4] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ E, OpenTheory.Assumptions.Architecture.R… [3976a4] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [7303a5] | `OpenTheory.Assumptions.Holds` | inherited (2 from ad6c6f0e) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [7303a5] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [7303a5] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [7303a5] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Near e (OpenTheory.… [bb6e17] | `OpenTheory.Assumptions.Holds` | inherited (2 from ad6c6f0e) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Near e (OpenTheory.… [bb6e17] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Near e (OpenTheory.… [bb6e17] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Near e (OpenTheory.… [bb6e17] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ v_Finsetᶜ.Nonempty ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ v_Finsetᶜ.Nonempty ∧ 0 ≤ r_1 | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal μ_1 μ f E e ∧… [bc289f] | `OpenTheory.Bridge.Accepts` | direct (2); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal μ_1 μ f E e ∧… [bc289f] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [e27a24] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [e27a24] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 < r_2 ∧ 0 < r ∧ 0 < r_3 ∧ 0 ≤ r_1 | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [b49f8c] | `OpenTheory.Bridge.Accepts` | direct (2); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ r_1 ∧ Measurable f ∧ MeasureTheory.IsProba… [b49f8c] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [b7a292] | `OpenTheory.Bridge.Accepts` | inherited (6 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [b7a292] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [b7a292] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ r_1 ∧ MeasureTheory.IsProbabilityMeasure S… [7ede8f] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ r_1 ∧ MeasureTheory.IsProbabilityMeasure S… [7ede8f] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [177412] | `OpenTheory.Bridge.Accepts` | inherited (5 from 2fbf8b64, 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [177412] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [177412] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.NullSingletonClass μ ∧ OpenTheor… [31118a] | `Continuous` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.NullSingletonClass μ ∧ OpenTheor… [31118a] | `LipschitzWith` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.NullSingletonClass μ ∧ OpenTheor… [31118a] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.NullSingletonClass μ ∧ OpenTheor… [31118a] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ Nonempty (ZMod p) ∧ NeZero p ∧ Meas… [b21b3f] | `MeasureTheory.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ Nonempty (ZMod p) ∧ NeZero p ∧ Meas… [b21b3f] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ NeZero q ∧ Nonempty (ZMod p) ∧ NeZero p ∧ Meas… [b21b3f] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1 ∧ Measur… [65d432] | `MeasureTheory.Measure.prod` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1 ∧ Measur… [65d432] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ E_2 ⊆ E ×ˢ Set.univ ∪ Set.univ ×ˢ E_1 ∧ Measur… [65d432] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [a6788b] | `OpenTheory.Assumptions.distToSet` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [a6788b] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [a6788b] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ r_4 < (r_5 - r) / (r_1 + r_2 / r_3) ∧ 0 < r_4… [15a821] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ r_4 < (r_5 - r) / (r_1 + r_2 / r_3) ∧ 0 < r_4… [15a821] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ r_4 < (r_5 - r) / (r_1 + r_2 / r_3) ∧ 0 < r_4… [15a821] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ {ω₁ : α_5 \| f ω₁ ∧ s ∉ OpenTheory.Assumptio… [be894d] | `Inter.inter` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ {ω₁ : α_5 \| f ω₁ ∧ s ∉ OpenTheory.Assumptio… [be894d] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ {ω₁ : α_5 \| f ω₁ ∧ s ∉ OpenTheory.Assumptio… [be894d] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ E ⊆ E_1 | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e ∧ E ⊆ E_1 | `OpenTheory.Bridge.LocalToGlobal` | direct (1); inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [de3b48] | `OpenTheory.Assumptions.Task.Junta` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [de3b48] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta v_Finset f ∧… [de3b48] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | `OpenTheory.Assumptions.dataLaw` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ f =ᵐ[μ] g ∧ Measurable f ∧ Measurable g | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (i : Fin k_1), v_TwoLayerNet.W₂ 0 i = ↑(f i)… [adfaa4] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ∀ (i : Fin k_1), v_TwoLayerNet.W₂ 0 i = ↑(f i)… [adfaa4] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ∀ (i : Fin k_1), v_TwoLayerNet.W₂ 0 i = ↑(f i)… [adfaa4] | `Rat.cast` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ∀ (f_1 : α → β) (hf : Measurable f_1), f f_1 →… [4aa50c] | `OpenTheory.Assumptions.dataLaw` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (f_1 : α → β) (hf : Measurable f_1), f f_1 →… [4aa50c] | `OpenTheory.Bridge.Accepts` | inherited (2 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (f_1 : α → β) (hf : Measurable f_1), f f_1 →… [4aa50c] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 648fae9b) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.Bounded01` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.Nonneg` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.NativeSequentDisproved` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Pillars.Identifiable` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Pillars.Universal` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.rademacherAvg` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9f3d9e] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9f3d9e] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9f3d9e] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6c7528] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 659f3d9e) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6c7528] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from fbe8a1d6) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6c7528] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6c7528] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6c7528] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6c7528] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 659f3d9e) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from fbe8a1d6) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from dea4f4e9) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | `OpenTheory.Sound` | inherited (1 from 4790ac1a) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f068fc] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass s.model | `OpenTheory.Assumptions.Architecture.CountableClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass s.model | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass s.model | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), Measurable (s.pointLoss θ) ∧ Open… [a235ce] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from fbe8a1d6) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), Measurable (s.pointLoss θ) ∧ Open… [a235ce] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), Measurable (s.pointLoss θ) ∧ Open… [a235ce] | `OpenTheory.Assumptions.Setting.risk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), Measurable (s.pointLoss θ) ∧ Open… [a235ce] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), Measurable (s.pointLoss θ) ∧ Open… [a235ce] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [cae4a0] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [cae4a0] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from fbe8a1d6) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [cae4a0] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [cae4a0] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `open-gap` (L=1, U=3) | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [cae4a0] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [cae4a0] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from c20a6b3f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from fbe8a1d6) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from dea4f4e9) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `OpenTheory.Assumptions.Setting.bayesRisk` | inherited (1 from 517947e1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `OpenTheory.Sound` | inherited (1 from 4790ac1a) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f1f07f] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from fbe8a1d6) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from dea4f4e9) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [7b3b91] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from fbe8a1d6) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from dea4f4e9) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | `OpenTheory.BinomialTail.occamEvent` | inherited (1 from 868fd57d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | `OpenTheory.Sound` | inherited (1 from 4790ac1a) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9bc912] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [c07525] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [c07525] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from fbe8a1d6) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [c07525] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [c07525] | `OpenTheory.PACBayes.badEvent` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [c07525] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : α_3), 0 < f θ ∧ OpenTheory.Assumptions.… [c07525] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [15fa25] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [15fa25] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from fbe8a1d6) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [15fa25] | `OpenTheory.Assumptions.Setting.risk` | `false-floor` | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [15fa25] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [15fa25] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass f | `OpenTheory.Assumptions.Architecture.CountableClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass f | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass f | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [7a62d8] | `MeasureTheory.Integrable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [7a62d8] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [7a62d8] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [7a62d8] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9fb811] | `MeasureTheory.Integrable` | inherited (1 from 117a62d8) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9fb811] | `OpenTheory.PACBayes.badEvent` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9fb811] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9fb811] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9fb811] | `StatLean.StatisticalLearning.empRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [9fb811] | `StatLean.StatisticalLearning.risk` | inherited (1 from 117a62d8) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ \|OpenTheory.rademacherAvg g (fun (i : Fin k)… [caee69] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ \|OpenTheory.rademacherAvg g (fun (i : Fin k)… [caee69] | `OpenTheory.rademacherAvg` | direct (1); inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : OpenTheory.QuantizedMLP.Code 118 4) (z… [3a21b3] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : OpenTheory.QuantizedMLP.Code 118 4) (z… [3a21b3] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : OpenTheory.QuantizedMLP.Code 118 4) (z… [3a21b3] | `StatLean.StatisticalLearning.empRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (θ : α), 0 ≤ f θ ∧ ∑ θ : α, f θ = 1 | `OpenTheory.PACBayes.IsDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (θ : α), 0 ≤ f θ ∧ ∑ θ : α, f θ = 1 | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (θ : α), 0 ≤ f θ ∧ ∑ θ : α, f θ = 1 | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [1c2046] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [1c2046] | `OpenTheory.Sound` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : β), ℓ x z = 0 ∨ ℓ x z = 1 ∧ MeasureTheo… [1c2046] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 s.loss | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 s.loss | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 s.loss | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9c5ef2] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9c5ef2] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9c5ef2] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9c5ef2] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [9c5ef2] | `entropyIntegralTrunc` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Setting.bayesRisk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from dea4f4e9) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | `OpenTheory.Sound` | inherited (1 from 4790ac1a) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8fd57d] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [d1d612] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from dea4f4e9) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [d1d612] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [d1d612] | `OpenTheory.Assumptions.taskDist` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [d1d612] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ s ∈ v_Region ∧ OpenTheory.Assumptions.Sampling… [d1d612] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [7947e1] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from dea4f4e9) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [7947e1] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [7947e1] | `OpenTheory.Assumptions.Setting.bayesRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [7947e1] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [7947e1] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6ac93f] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6ac93f] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6ac93f] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6ac93f] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [6ac93f] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [62fada] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [62fada] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from a379ba8d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [62fada] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [62fada] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [62fada] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ h ∈ v_Finset, Measurable (supervisedLossClas… [80e482] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ h ∈ v_Finset, Measurable (supervisedLossClas… [80e482] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ h ∈ v_Finset, Measurable (supervisedLossClas… [80e482] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), v_Dataset.empiricalRisk (ℓ x) ℓ_1 ≤… [56c1fa] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), v_Dataset.empiricalRisk (ℓ x) ℓ_1 ≤… [56c1fa] | `OpenTheory.Population.risk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), v_Dataset.empiricalRisk (ℓ x) ℓ_1 ≤… [56c1fa] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [61971e] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [61971e] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [61971e] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : α × β), 0 ≤ s.pointLoss x z | `OpenTheory.Generative.ennRisk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : α × β), 0 ≤ s.pointLoss x z | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : α × β), 0 ≤ s.pointLoss x z | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ MeasureTh… [54b44c] | `OpenTheory.Generative.ennRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ MeasureTh… [54b44c] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : α × β), 0 ≤ s.pointLoss x z ∧ MeasureTh… [54b44c] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 ℓ | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 ℓ | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 ℓ | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne ℓ | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne ℓ | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from 9ae5d6fc) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne ℓ | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne ℓ | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [ece4a1] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [ece4a1] | `OpenTheory.Population.risk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : β), \|v_Dataset.empiricalRisk (ℓ h) ℓ_1… [ece4a1] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `OpenTheory.Assumptions.Setting.bayesRisk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0a6b3f] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0a6b3f] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [0a6b3f] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [91804f] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [270244] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 0e91804f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [270244] | `OpenTheory.BinomialTail.count` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [270244] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [270244] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ v_Finset.Nonempty ∧ 2 ≤ k ∧ 0 < r | `Set.iUnion` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a94879] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a94879] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a94879] | `OpenTheory.Sound` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [a94879] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ s ∈ {s : OpenTheory.Assumptions.Setting α β γ… [f27c80] | `OpenTheory.Assumptions.Setting.task` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ s ∈ {s : OpenTheory.Assumptions.Setting α β γ… [f27c80] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ s ∈ {s : OpenTheory.Assumptions.Setting α β γ… [f27c80] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i v ∧ ∀ (… [698cb5] | `OpenTheory.PACBayes.kl` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i v ∧ ∀ (… [698cb5] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin k) (v : Fin k_1), 0 < ℓ_1 i v ∧ ∀ (… [698cb5] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ r | `OpenTheory.DesignSampling.seedFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ r | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ r | `OpenTheory.Sound` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ r | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂ 0 k_3\|… [0468d0] | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂ 0 k_3\|… [0468d0] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂ 0 k_3\|… [0468d0] | `OpenTheory.Sound` | inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (k_3 : Fin k_1), \|v_TwoLayerNet.W₂ 0 k_3\|… [0468d0] | `OpenTheory.rademacherAvg` | direct (1); inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [1c4c37] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [1c4c37] | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [1c4c37] | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [1c4c37] | `OpenTheory.Sound` | inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : β), Measurable (ℓ h) ∧ ∀ (h : β) (z : α… [1c4c37] | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.Sound` | direct (1); inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.Sound` | direct (1); inherited (2 from 4790ac1a, ca7188dc) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.Sound` | direct (1); inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 4790ac1a) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.Sound` | direct (1); inherited (2 from 4790ac1a, b4aa05f5) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ k_2 ≤ k_1 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.Integrable (s.pointLoss x) s.law | `OpenTheory.Generative.ennRisk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.Integrable (s.pointLoss x) s.law | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ MeasureTheory.Integrable (s.pointLoss x) s.law | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.IsDist f ∧ ∀ (h : α), 0 < g h | `OpenTheory.PACBayes.expect` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.IsDist f ∧ ∀ (h : α), 0 < g h | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.IsDist f ∧ ∀ (h : α), 0 < g h | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 < k | `OpenTheory.Pillars.Identifiable` | direct (3) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_iid` | ↳ 0 < k | `OpenTheory.Pillars.Universal` | inherited (1 from 69927a29) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_iid` | ↳ 0 < k | `OpenTheory.rademacherAvg` | inherited (1 from 69927a29) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_wellposed` | ⊤ (empty assumptions) | `Continuous` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Uniform μ | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ Measurable f | `AEMeasurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ Continuous f | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ Continuous f | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ LipschitzWith c f | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ LipschitzWith c f | `Continuous` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ LipschitzWith c f | `Measurable` | inherited (1 from bdb8e529) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86c4ef] | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86c4ef] | `Continuous` | inherited (1 from d2967c05) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86c4ef] | `Measurable` | inherited (1 from bdb8e529) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86c4ef] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86d0f5] | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86d0f5] | `Continuous` | inherited (1 from d2967c05) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86d0f5] | `Measurable` | inherited (1 from bdb8e529) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86d0f5] | `OpenTheory.Assumptions.Task.ViaNoise` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [86d0f5] | `OpenTheory.Probability.tvDist` | inherited (1 from 9486c4ef) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [e9fa86] | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [e9fa86] | `Continuous` | inherited (1 from d2967c05) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [e9fa86] | `Measurable` | inherited (1 from bdb8e529) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [e9fa86] | `OpenTheory.Probability.tvDist` | inherited (1 from 9486c4ef) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ B… [e9fa86] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [85d90e] | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [85d90e] | `Continuous` | inherited (1 from d2967c05) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [85d90e] | `Measurable` | inherited (1 from bdb8e529) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [85d90e] | `MeasureTheory.Measure.bind` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [85d90e] | `OpenTheory.Probability.tvDist` | inherited (1 from 9486c4ef) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ᵐ (x : Fin n → α) ∂S, ∀ (i : Fin n), f (x i)… [85d90e] | `OpenTheory.Probability.wasserstein1` | inherited (1 from 36e9fa86) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ M… [597ac0] | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ M… [597ac0] | `Continuous` | inherited (1 from d2967c05) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ M… [597ac0] | `Measurable` | inherited (1 from bdb8e529) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ M… [597ac0] | `OpenTheory.Probability.tvDist` | direct (1); inherited (1 from 9486c4ef) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpensMeasurableSpace α ∧ LipschitzWith c f ∧ M… [597ac0] | `OpenTheory.Probability.wasserstein1` | inherited (1 from 36e9fa86) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ OpensMe… [bd8558] | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ OpensMe… [bd8558] | `Continuous` | inherited (1 from d2967c05) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ OpensMe… [bd8558] | `Measurable` | inherited (1 from bdb8e529) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ OpensMe… [bd8558] | `OpenTheory.Assumptions.Sampling.labelled` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ OpensMe… [bd8558] | `OpenTheory.Probability.tvDist` | inherited (1 from 9486c4ef) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ ∀ (i : Fin n), f (f_2 i) = g (f_2 i) ∧ OpensMe… [bd8558] | `OpenTheory.Probability.wasserstein1` | inherited (1 from 36e9fa86) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [b7960c] | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [b7960c] | `Measurable` | inherited (1 from bdb8e529) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [b7960c] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [6ce238] | `AEMeasurable` | inherited (1 from 70aa9cd7) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [6ce238] | `Continuous` | inherited (1 from d2967c05) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [6ce238] | `Measurable` | inherited (1 from bdb8e529) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [6ce238] | `OpenTheory.Probability.tvDist` | inherited (2 from 35597ac0, 9486c4ef) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [6ce238] | `OpenTheory.Probability.wasserstein1` | inherited (1 from 36e9fa86) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [6ce238] | `StatLean.StatisticalLearning.risk` | direct (1); inherited (1 from 29b7960c) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ProbabilityTheory.IsMarkovKernel s.task | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Probability… [07b971] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from b95c7aae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Probability… [07b971] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `MeasureTheory.IsFiniteMeasure` | inherited (2 from 6f0e960d, b95c7aae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `MeasureTheory.IsProbabilityMeasure` | direct (1); inherited (1 from 8b07b971) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [8bf012] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from b95c7aae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [8bf012] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 8b07b971) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [8bf012] | `OpenTheory.Assumptions.Population.Probability` | inherited (1 from baec8c30) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [8bf012] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from 662d0bae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [dd6178] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from b95c7aae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [dd6178] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 8b07b971) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [dd6178] | `OpenTheory.Assumptions.Population.Probability` | inherited (1 from baec8c30) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [dd6178] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from 662d0bae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Task.Deterministic s.task f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [c23a23] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [c23a23] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from 662d0bae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s_1.l… [734a3a] | `OpenTheory.Assumptions.Setting.risk` | inherited (1 from 1dc23a23) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s_1.l… [734a3a] | `OpenTheory.Assumptions.taskDist` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s_1.l… [734a3a] | `OpenTheory.Pillars.minimaxExcess` | `none` | `lower-only` (L=1) | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s_1.l… [734a3a] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from 662d0bae) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [ba7d05] | `OpenTheory.Assumptions.Setting.risk` | direct (1); inherited (1 from 1dc23a23) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [ba7d05] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from 662d0bae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f | `AEMeasurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Task.Deterministic κ f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.Integrable f μ | `MeasureTheory.AEStronglyMeasurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Holds v_Region f | `OpenTheory.Assumptions.Holds` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Holds v_Region f ∧ Open… [715454] | `OpenTheory.Assumptions.Holds` | direct (1); inherited (2 from 1a516970, 8c8fbb39) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ ↳ OpenTheory.Assumptions.Holds v_Region f ∧ ∀ (s… [6a4455] | `OpenTheory.Assumptions.Holds` | direct (1); inherited (3 from 1a516970, 7a715454) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Holds v_Region g | `OpenTheory.Assumptions.Holds` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ MeasureTheory.IsProbabilityMeasure s.sampling | `MeasureTheory.IsFiniteMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ s ∈ v_Region ∧ ∀ A ∈ E, MeasureTheory.IsProbab… [50ca95] | `OpenTheory.Pillars.minimaxExcess` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Probability… [5c7aae] | `MeasureTheory.IsFiniteMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Probability… [5c7aae] | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.population | `MeasureTheory.IsFiniteMeasure` | inherited (1 from b95c7aae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.population | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `AnalyticOnNhd` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ tsupport g ⊆ ↑v_Opens ∧ Continuous g ∧ Analyti… [6956c8] | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `provably-untestable` (queries) |
| `ctx_singular_slt` | ↳ tsupport g ⊆ ↑v_Opens ∧ Continuous g ∧ Analyti… [6956c8] | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_singular_slt` | ↳ 0 < r | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ 0 < r | `ProbabilityTheory.stdGaussian` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ 1 < k ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 1 < k_2… [6af165] | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ 1 < k ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 1 < k_2… [6af165] | `OpenTheory.HilbertSchmidt.hs` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ 1 < k ∧ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 1 < k_2… [6af165] | `ProbabilityTheory.stdGaussian` | inherited (1 from 3edc55ac) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_1 ∧ r_1 ≤… [0f2d5d] | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ 0 < r_1 ∧ r_1 ≤… [0f2d5d] | `ProbabilityTheory.stdGaussian` | direct (1); inherited (1 from 3edc55ac) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ OpenTheory.Trunc… [6f7067] | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ k_2 ≤ k ∧ 0 < r ∧ k_2 ≤ k_1 ∧ OpenTheory.Trunc… [6f7067] | `ProbabilityTheory.stdGaussian` | direct (1); inherited (1 from 3edc55ac) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `Equiv.swap` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.CostVector.flops` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_SoftmaxTransformer_JointAttentionGD` | `open-frontier` | `open` | 1 open (Open Frontier 4: joint weight-decayed GD …) | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.CostVector.flops` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.CostVector.params` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < r | `OpenTheory.Generative.ModArithSOTAArchs.swiGLULogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.CostVector.flops` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.CostVector.params` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Generative.ModArithSOTAArchs.swiGLULogits` | inherited (1 from 4d18feba) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ Nat.Prime p ∧ 17 ≤ p ∧ r_5 ≤ 1 / (6 * ↑p) ∧ r_… [94ca65] | `OpenTheory.Specs.Generative.ModArithExpandedMaster.ExpandedModArithPredictiveCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.CostVector.flops` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.CostVector.params` | direct (2); inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.sota_twelve_arch_comparison` | `none` | `upper-only` (U=2) | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.CostVector.flops` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.CostVector.params` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | direct (1); inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.CostVector.flops` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.CostVector.params` | direct (1); inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Specs.Generative.ModArithExpandedMaster.SOTATwelveArchCert` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.CostVector.flops` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.CostVector.params` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.resL2Norm` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetStateAt` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ 1 ≤ k | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from dfff2ea3) | — | — | `white-box-checkable` (white-box) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.CostVector.flops` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.CostVector.params` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithSOTAArchs.resL2Norm` | inherited (1 from fe2581ed) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetStateAt` | inherited (1 from fe2581ed) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < r * (1 + r_1) ∧ Real.log 2 / (r * (1 + r_1… [810e2f] | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from dfff2ea3) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `HSMul.hSMul` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.ConvolutionalGeneralization.convForward` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.FeatureStep.inputEnergy` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MuPScaling.width_pos` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.preconditionedStep` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.TwoLayerNet.forward` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.empiricalApproxError` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.l2Norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.archComplexity` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.archComplexity` | direct (1) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 1 < r | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [3325e1] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [3325e1] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [3325e1] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [3325e1] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [3325e1] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [3325e1] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [3325e1] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [3325e1] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∑ w : α, g w * f_2 w ^ 2 = r_7 ^ 2 ∧ ∑ w : α,… [f7a26e] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∑ w : α, g w * f_2 w ^ 2 = r_7 ^ 2 ∧ ∑ w : α,… [f7a26e] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∑ w : α, g w * f_2 w ^ 2 = r_7 ^ 2 ∧ ∑ w : α,… [f7a26e] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∑ w : α, g w * f_2 w ^ 2 = r_7 ^ 2 ∧ ∑ w : α,… [f7a26e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∑ w : α, g w * f_2 w ^ 2 = r_7 ^ 2 ∧ ∑ w : α,… [f7a26e] | `OpenTheory.TwoLayerNet.forward` | direct (1); inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∑ w : α, g w * f_2 w ^ 2 = r_7 ^ 2 ∧ ∑ w : α,… [f7a26e] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∑ w : α, g w * f_2 w ^ 2 = r_7 ^ 2 ∧ ∑ w : α,… [f7a26e] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [04e46a] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [04e46a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [04e46a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [04e46a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [04e46a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [04e46a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [04e46a] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [04e46a] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [73c50c] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [73c50c] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [73c50c] | `OpenTheory.FeatureStep.outputResidual` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [73c50c] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [73c50c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [73c50c] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [73c50c] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [73c50c] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [91ee68] | `HSMul.hSMul` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [91ee68] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [91ee68] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [91ee68] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [91ee68] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [91ee68] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [91ee68] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≠ 0 ∧ f (x - OpenTheory.LocalSharpnessDescen… [91ee68] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | `OpenTheory.PreconditionedDescent.coordProgress` | `none` | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖v_Parameters‖ ^ 2 / r < OpenTheory.Preconditi… [5ed2cd] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [2d4f8e] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [2d4f8e] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [2d4f8e] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [2d4f8e] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [2d4f8e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [2d4f8e] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [2d4f8e] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [2d4f8e] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [357ce0] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [357ce0] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [357ce0] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [357ce0] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [357ce0] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [357ce0] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [357ce0] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLayerNet.act.… [357ce0] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.archComplexity` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ 1 < r | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ 1 < r | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ 1 < r | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ 1 < r | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ 1 < r | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ 1 < r | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ 1 < r | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_2 ∧ 0 < r ∧ r < r_1 | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | `OpenTheory.JointPLConvergence.feature_learning_contraction_rate_strict_improvement` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | `OpenTheory.LocalSharpnessDescent.stepProgress` | inherited (1 from 411bac5b) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k ∧ r_1 ^ 2 / ↑k ≤ r_2 ∧ 0 < r_2 ∧ 0 < r ∧… [0a4246] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [6a443e] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [6a443e] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [6a443e] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [6a443e] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [6a443e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [6a443e] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [6a443e] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ v_Population.risk f_5 ≤ (v… [6a443e] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | `Norm.norm` | direct (2) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [13287a] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [ccc86c] | `Norm.norm` | direct (1); inherited (2 from 4213287a) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [ccc86c] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [ccc86c] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [ccc86c] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [ccc86c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [ccc86c] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [ccc86c] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 < r ∧ MeasureTheory.IsProbabilityM… [ccc86c] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun (z : O… [4c80a9] | `Norm.norm` | direct (1); inherited (2 from 4213287a) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun (z : O… [4c80a9] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun (z : O… [4c80a9] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun (z : O… [4c80a9] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun (z : O… [4c80a9] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun (z : O… [4c80a9] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun (z : O… [4c80a9] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ MeasureTheory.Integrable (fun (z : O… [4c80a9] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ v_Tensor_1.getScalar v_Fin = true ∧ ∀ (j : Fin… [e70f18] | `TorchLean.Tensor.getScalar` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_1 ∧ v_Tensor_1.getScalar v_Fin = true ∧… [d23f66] | `TorchLean.Tensor.getScalar` | inherited (1 from 0fe70f18) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d631c5] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d631c5] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d631c5] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d631c5] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d631c5] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d631c5] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d631c5] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_2 ∧ 0 ≤ r_… [d631c5] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | `OpenTheory.MLPTrajectory.linearizedForward` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [7f06d0] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | `OpenTheory.MLPComparison.linearPrediction` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from 8e7f06d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\| ≤ 1 ∧ 0… [1255ea] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.MLPComparison.linearPrediction` | inherited (1 from 451255ea) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from 8e7f06d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r_1 * r_2\… [08a9a5] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable g v_Population.law ∧… [026d5b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable g v_Population.law ∧… [026d5b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable g v_Population.law ∧… [026d5b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable g v_Population.law ∧… [026d5b] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable g v_Population.law ∧… [026d5b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable g v_Population.law ∧… [026d5b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable g v_Population.law ∧… [026d5b] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable g v_Population.law ∧… [026d5b] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [3964cb] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [3964cb] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [3964cb] | `OpenTheory.MLPComparison.linearPrediction` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [3964cb] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [3964cb] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [3964cb] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [3964cb] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r_1 ∧ 0 ≤ r_4 ∧ ∀ t ≤… [3964cb] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [dd0b89] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [dd0b89] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [dd0b89] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [dd0b89] | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [dd0b89] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [dd0b89] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [dd0b89] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin k), 0 ≤ g t ∧ f (OpenTheory.Precond… [dd0b89] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [eb1070] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [eb1070] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [eb1070] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [eb1070] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [eb1070] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [eb1070] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r_1 ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f t).act.… [eb1070] | `OpenTheory.l2Norm` | direct (1); inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [0e2e5d] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [0e2e5d] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [0e2e5d] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [0e2e5d] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [0e2e5d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [0e2e5d] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [0e2e5d] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (z : β) (t : Fin k), LipschitzWith (f_4 t) (… [0e2e5d] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ r | `OpenTheory.subGaussianOpTail` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [6137fd] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1); inherited (1 from 556137fd) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [6f1370] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [d97143] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [d97143] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [d97143] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [d97143] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [d97143] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1); inherited (2 from 516f1370, 556137fd) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [d97143] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [d97143] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [d97143] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : Fin k_2) (i… [e5ef16] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | `Norm.norm` | direct (1); inherited (1 from 7ee5ef16) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [635c63] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [b4c708] | `Norm.norm` | direct (1); inherited (2 from 7ee5ef16, f6635c63) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [b4c708] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [b4c708] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [b4c708] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [b4c708] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [b4c708] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [b4c708] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (r : F… [b4c708] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [2c91fd] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [2c91fd] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [2c91fd] | `OpenTheory.InContextRetrieval.scoreTrajectory` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [2c91fd] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [2c91fd] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [2c91fd] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [2c91fd] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ ∀… [2c91fd] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ 0 < r_1 | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `Norm.norm` | inherited (1 from a065556d) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ OpenTheory.frobeni… [df97ae] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `Norm.norm` | inherited (1 from a065556d) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ Real.exp (2 * v_Sp… [342eb2] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `IsCompact` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `Norm.norm` | inherited (1 from a065556d) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 < r_1 ∧ ∀ h ∈ E, ∀ g ∈ E, ∀ (z : β),… [015719] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `Norm.norm` | inherited (1 from a065556d) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ 0 < v_MuPScaling.l… [c43ff6] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [8efc9a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [8efc9a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [8efc9a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [8efc9a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [8efc9a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [8efc9a] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [8efc9a] | `OpenTheory.frobeniusSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ OpenTheory.frobeniusSq v_Matrix ≠ 0 ∧… [8efc9a] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | `Norm.norm` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [6d79a6] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [2c4aca] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [2c4aca] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [2c4aca] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [2c4aca] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [2c4aca] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [2c4aca] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [2c4aca] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 ≤… [2c4aca] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [53094a] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [53094a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [53094a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [53094a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [53094a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [53094a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [53094a] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 ≤ r_4… [53094a] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [35009f] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [30efbf] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [30efbf] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [30efbf] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [30efbf] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [30efbf] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [30efbf] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [30efbf] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [30efbf] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [92e5b6] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [92e5b6] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [92e5b6] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [92e5b6] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [92e5b6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [92e5b6] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [92e5b6] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_2 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r_1 * ‖OpenTheory.… [92e5b6] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [5c96e9] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [5c96e9] | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [5c96e9] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [5c96e9] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [5c96e9] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [5c96e9] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [5c96e9] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ (r_1 * (r + r_2) + r * (r_1 + r_2))… [5c96e9] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [868010] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [868010] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [868010] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [868010] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [868010] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [868010] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [868010] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_6 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2… [868010] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [ae0e02] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [ae0e02] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [ae0e02] | `OpenTheory.MLPTrajectory.linearizedForward` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [ae0e02] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [ae0e02] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [ae0e02] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [ae0e02] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (a b : ℝ), \|deriv v_TwoLayerNet.act… [ae0e02] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ r ≤ r_1 | `OpenTheory.subGaussianOpTail` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [1b71bb] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [1b71bb] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [1b71bb] | `OpenTheory.InContextRetrieval.bilinearScore` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [1b71bb] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [1b71bb] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [1b71bb] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [1b71bb] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ v_Fin_1 ≠ v_Fin ∧ 0 ≤ r ∧ g v_Fin_1 = true ∧ 0… [1b71bb] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [37c8d6] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [37c8d6] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [37c8d6] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [37c8d6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [37c8d6] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [37c8d6] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ r * √(OpenTheory.f… [37c8d6] | `OpenTheory.l2Norm` | direct (2); inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [e47d43] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [e47d43] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [e47d43] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [e47d43] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [e47d43] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [e47d43] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [e47d43] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 < r_4 ∧ 0 < r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r… [e47d43] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r ∧ ∀ (t : Fin k), 0 ≤ g t ∧ ∀ (t : Fin k), 0 ≤ f t | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | inherited (1 from 90b150bf) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | `OpenTheory.TransformerGeneralization.transformerStackLip` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 ≤ r ∧ 0 ≤ r_1 ∧ ∀ (t : Fin k), 0 ≤ g… [e8d217] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [61dcc2] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [61dcc2] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [61dcc2] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [61dcc2] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [61dcc2] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [61dcc2] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, ∀ (a b : ℝ), \|(f… [61dcc2] | `OpenTheory.l2Norm` | direct (1); inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [895636] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [895636] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [895636] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [895636] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [895636] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [895636] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_1 ∧ 0 ≤ r ∧ ∀ t < k_1, (OpenTheory.DeepR… [895636] | `OpenTheory.l2Norm` | direct (1); inherited (2 from 653c01d0, d261dcc2) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [19d24a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [19d24a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [19d24a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [19d24a] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [19d24a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [19d24a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [19d24a] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_3 ∧ 0 ≤ r ∧ ∀ᵐ (z : β) ∂v_Population.law… [19d24a] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [2ec0df] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [2ec0df] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [2ec0df] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [2ec0df] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [2ec0df] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [2ec0df] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [2ec0df] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 ≤ r ∧ 0 ≤ r_2 ∧ 0 < r_8… [2ec0df] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [67a8f8] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [015b5c] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [015b5c] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [015b5c] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [015b5c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [015b5c] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1); inherited (1 from 5567a8f8) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [015b5c] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [015b5c] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_2 ∧ 0 ≤ r ∧ 0 < r_3 ∧ 0 ≤ r_1 ∧ 1 ≤ n ∧… [015b5c] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [5fa967] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [5fa967] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [5fa967] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [5fa967] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [5fa967] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [5fa967] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [5fa967] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ 0 ≤ r_1 ∧ r_1 ≤ \|deriv v_TwoLayerNe… [5fa967] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ deriv v_TwoLayerNet.act.σ… [c2387e] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ deriv v_TwoLayerNet.act.σ… [c2387e] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ deriv v_TwoLayerNet.act.σ… [c2387e] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ deriv v_TwoLayerNet.act.σ… [c2387e] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ deriv v_TwoLayerNet.act.σ… [c2387e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ deriv v_TwoLayerNet.act.σ… [c2387e] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ deriv v_TwoLayerNet.act.σ… [c2387e] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ deriv v_TwoLayerNet.act.σ… [c2387e] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [b63c4a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [b63c4a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [b63c4a] | `OpenTheory.MLPContractive.nonlinearRate` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [b63c4a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [b63c4a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [b63c4a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [b63c4a] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r * r_1 ≤ 1 ∧ 0 < k_1 ∧ 0 < r ∧ ↑k * √↑k * r_2… [b63c4a] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [4ec38a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [4ec38a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [4ec38a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [4ec38a] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [4ec38a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [4ec38a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [4ec38a] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ f_4 v_Fin ∧ ∀ᵐ (z : γ) ∂v_Population.law,… [4ec38a] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [67043b] | `HSMul.hSMul` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [67043b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [67043b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [67043b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [67043b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [67043b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [67043b] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (x - r • y) ≤ f x - r * ‖y‖ ^ 2 + r_1 / 2 *… [67043b] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [d7863d] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [d7863d] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [d7863d] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [d7863d] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [d7863d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [d7863d] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [d7863d] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [d7863d] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [fa7127] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [fa7127] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [fa7127] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [fa7127] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [fa7127] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [fa7127] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [fa7127] | `OpenTheory.frobeniusSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.IsOrthoProjector v_Matrix_2 ∧ OpenT… [fa7127] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.Ridge.objective` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r_1 | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r ∧ 0 < r_1 | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2… [bb7276] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.MLPContractive.uniformBatchGap` | `none` | `upper-only` (U=5) | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization` | `open-frontier` | `open` | 1 open (Open Frontier 9 (Core MLP): non-contracti…) | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [778dfa] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `Norm.norm` | direct (1); inherited (1 from 40778dfa) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [0e056b] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.BallCover.coverAxis` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 ∧ 0 < r ∧ 0 < r_1 | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `Norm.norm` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5d039d] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `Norm.norm` | direct (1); inherited (1 from ad5d039d) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [841b4b] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < k_1 ∧ 0 < r_5 ∧ 0 < r ∧ 0 < r_3… [197d68] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\| ≤ 1 ∧ 0 <… [d977ae] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `Norm.norm` | direct (1); inherited (1 from d0d977ae) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < k_2 ∧ 0 ≤ r_5 ∧ 0 ≤ r_3 ∧ \|1 - r * r_1\|… [fa815e] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.SpectralGap.bulk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.SpectralGap.leading` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r ∧ 0 ≤ r_2 ∧ 0 < r_1 ∧ (1 + r * v_Spectra… [c733cf] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1); inherited (1 from ac1ebeda) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < k_2 ∧ 0 < r ∧ 0 < r_1 ∧ r_1 * ↑(OpenTheory… [b500c7] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse` | `none` | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from ac1ebeda) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_2 * r_5 ^ 2 ≤ r_3 * r_4 ^ 2 ∧ 0 < r ∧ r_4 ≠… [dd386b] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_5 ∧ 0 < ↑k - 1 ∧ 0 < r_1 ∧ ↑k_1 * r_3 *… [457476] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | `OpenTheory.Population.risk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [9c3cd4] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c3086a] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | `OpenTheory.Population.risk` | direct (1); inherited (1 from 74c3086a) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ g ∈ v_Finset, g ∈ E ∧ ∀ h… [c50a9c] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | `OpenTheory.PreconditionedDescent.preconditionedStep` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [34610f] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ r_1 ≤ 1 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (OpenTheory.P… [471f54] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | `OpenTheory.LocalSharpnessDescent.pl_trajectory_geometric_convergence` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ r_1 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℕ), f (g (t + 1))… [2b1c12] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < r_1 ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ… [f23e0f] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | `OpenTheory.EmpiricalRisk` | direct (1) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | `OpenTheory.Ridge.objective` | inherited (1 from 97f7ab50) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ r_2 ∧ 0 < r_1 ∧ ∀ (t : ℝ), v_DescentPath.d… [ca20cd] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `provably-untestable` (queries) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | `OpenTheory.ConvolutionalGeneralization.archComplexity` | `false-floor` | — | — | `white-box-checkable` (white-box) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `white-box-checkable` (white-box) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `white-box-checkable` (white-box) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `white-box-checkable` (white-box) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `white-box-checkable` (white-box) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `white-box-checkable` (white-box) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `white-box-checkable` (white-box) |
| `ctx_training_dynamics` | ↳ 0 < k ∧ 0 < k_1 ∧ k_1 < k_2 | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `white-box-checkable` (white-box) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [92eed7] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [92eed7] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [92eed7] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [92eed7] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [92eed7] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [92eed7] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [92eed7] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|deriv v_TwoLay… [92eed7] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [cf7388] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [cf7388] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [cf7388] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [cf7388] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [cf7388] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [cf7388] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [cf7388] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_1 ∧ \|v_TwoLayerNet.… [cf7388] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≤ r_1 | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≤ r_1 | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≤ r_1 | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≤ r_1 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≤ r_1 | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≤ r_1 | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≤ r_1 | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ r ≤ r_1 | `OpenTheory.subGaussianOpTail` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ LipschitzWith 1 f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [c9e431] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ LipschitzWith 1 f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [c9e431] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ LipschitzWith 1 f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [c9e431] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ LipschitzWith 1 f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [c9e431] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ LipschitzWith 1 f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [c9e431] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ LipschitzWith 1 f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [c9e431] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ LipschitzWith 1 f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [c9e431] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ LipschitzWith 1 f ∧ ∀ (i : Fin k_1), ‖f_3 v_Fi… [c9e431] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h… [adaa96] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h… [adaa96] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h… [adaa96] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h… [adaa96] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h… [adaa96] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h… [adaa96] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h… [adaa96] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < r ∧ 1 ≤ n ∧ ∀ h ∈ v_Finset, ∀ (z : α), ℓ h… [adaa96] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [59ef99] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [59ef99] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [59ef99] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [59ef99] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [59ef99] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [59ef99] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [59ef99] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑k ∧ 0 < ↑k_1 ∧ 0 ≤ r_2 ∧ 0 ≤ r_1 ∧ ∀ (i :… [59ef99] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : α… [0ec3a0] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : α… [0ec3a0] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : α… [0ec3a0] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : α… [0ec3a0] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : α… [0ec3a0] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : α… [0ec3a0] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : α… [0ec3a0] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : α… [0ec3a0] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ deriv v_TwoLayerNet.act.σ (OpenTheor… [232395] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ deriv v_TwoLayerNet.act.σ (OpenTheor… [232395] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ deriv v_TwoLayerNet.act.σ (OpenTheor… [232395] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ deriv v_TwoLayerNet.act.σ (OpenTheor… [232395] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ deriv v_TwoLayerNet.act.σ (OpenTheor… [232395] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ deriv v_TwoLayerNet.act.σ (OpenTheor… [232395] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ deriv v_TwoLayerNet.act.σ (OpenTheor… [232395] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_1 ∧ deriv v_TwoLayerNet.act.σ (OpenTheor… [232395] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [3a368b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [3a368b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [3a368b] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [3a368b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [3a368b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [3a368b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [3a368b] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < k_2 ∧ 0 ≤ r_3 ∧ 0 < r ∧ 0 ≤ r_2 ∧ 0 ≤ r_1… [3a368b] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [98c2aa] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [98c2aa] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [98c2aa] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [98c2aa] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [98c2aa] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [98c2aa] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [98c2aa] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ h ∈ v_Finsetᶜ, 0 ≤ f_4 h ∧ MeasureTheory.AES… [98c2aa] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [2f8bff] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [2f8bff] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [2f8bff] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [2f8bff] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [2f8bff] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [2f8bff] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [2f8bff] | `OpenTheory.empiricalApproxError` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ f (OpenTheory.PreconditionedDescent.preconditi… [2f8bff] | `OpenTheory.l2Norm` | inherited (1 from 653c01d0) | — | — | `bridge-open` (samples) |

## Top-Down Frontier Compression Summary

| Context | Mechanical Observable | Target Claim | True Ceiling | Inherited (Collapsed) | False Floor | Open Frontier |
|---|---|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | `OpenTheory.Assumptions.Setting.empRisk` | \|∫ (ω : α_5), ∫ (S : Fin n → α × β), ctx.setting.risk (c… | `3beb6910` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Assumptions.Setting.empRisk` | \|∫ (ω : α_5), ∫ (S : Fin n → α × β), ctx.setting.risk (c… | `0a56657f` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Assumptions.Task.Deterministic` | ∫ (θ : α), f θ ∂μ ≤ r * ∫ (θ : α), f θ ∂μ_1 | `22727ee7`, `09ce6586` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `8e37967b` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `80b9d6bf` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `19aaf7a6` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.quadLogitsVec` | (∀ (c : ZMod p), c ≠ OpenTheory.Assumptions.Instances.Rel… | `abfecba1` | 0 | `c7f84bbd` | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | 1 / 2 < OpenTheory.Generative.CoupledStabilityAndRobustne… | `4a3f8388` | 0 | `c7f84bbd` | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | (∀ (δ_a δ_b : ZMod p → ℝ), OpenTheory.Generative.CoupledS… | `e2179812` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | OpenTheory.Generative.CoupledStabilityAndRobustness.stric… | `c7f84bbd` | 46 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | (∀ (δ_a δ_b : ZMod p → ℝ), OpenTheory.Generative.CoupledS… | `12553969` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | (∀ (x : ZMod p × ZMod p), (∑ i : Fin (2 * p), OpenTheory.… | `2bc66601` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.fourierSymProj` | 1 / 2 < 1 / (1 + r_1) ∧ (∀ (W₀ : ZMod p → Fin (2 * p) → ℝ… | `7d83d342` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | (∀ (η : ℝ), 0 < η → η < 2 / (r + r_1) → \|1 - η * (r + r_… | `ba572212` | 3 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | Filter.Tendsto (fun (t : ℕ) ↦ \|ℓ_1 (OpenTheory.Generativ… | `bd090737` | 0 | `a397c31f` | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | Filter.Tendsto (fun (t : ℕ) ↦ \|ℓ_1 (OpenTheory.Generativ… | `5fcc72a1` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | (∀ (η : ℝ) (W₀ : β → γ → ℝ) (t : ℕ) (y : β) (j : γ), Open… | `c9345434` | 7 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | Filter.Tendsto (fun (t : ℕ) ↦ \|OpenTheory.Generative.Mod… | `d87d8b45` | 0 | `bbaf6902` | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.empRidgeLoss` | (∀ (t : ℕ), OpenTheory.Generative.ModArithPredictiveDynam… | `c4864886` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | r / (r + r_2) < r_1 ∧ (OpenTheory.Generative.ModArithPred… | `de85cbbc` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | (∀ (t : ℕ), (OpenTheory.Generative.ModArithPredictiveDyna… | `7cde147d` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | √(OpenTheory.Generative.ModArithPredictiveDynamics.frobNo… | `fc5f6fe0` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | (∀ (t : ℕ), (OpenTheory.Generative.ModArithPredictiveDyna… | `5c83819c` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetSymProj` | (∀ (η : ℝ) (W₀ : α → Fin k × Fin (2 * p) → ℝ) (t : ℕ) (y … | `a04ae63c` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetSymProj` | (∀ (η : ℝ), 0 < η → η < 2 / (1 + r) → \|1 - η * (1 + r)\|… | `72cdd0a2` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (OpenTheory.Assumptions.dat… | `dfcaa007` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Probability.tvDist` | \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\| ≤ r * (OpenTh… | `e1f15f6c` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (OpenTheory.Assumptions.dat… | `10c736ad` | 17 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower` | Open Frontier 8 (Rung 4B): sharp matching continuous-spac… | — | 0 | — | 1 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample ℝ 20), StatL… | `c7f84bbd` | 46 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample (Fin 8 → ℝ) … | `c7f84bbd` | 46 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample α n), ∫ (θ :… | `ebb84be4` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample α n), StatLe… | `b18ef807` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample α n), ∫ (θ :… | `0151bdf7` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `833976b2` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), ∫ (θ … | `05a2d9bc` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk P (fun (g : α → β → ℝ) … | `6ad4bb58` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `99f24ffb` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), ∫ (θ … | `41b0c962` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `59e739e2` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `afb3520c` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `54810a98` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `b3bfc1ce` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `deriv` | (∀ (t : ℝ), deriv (fun (s : ℝ) ↦ (g s).transpose * g s - … | `a64d6a8a` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `Continuous` | Continuous ((OpenTheory.Generative.DepthSeparationAndHier… | `3835c671` | 14 | — | 0 |
| `ctx_depth_hierarchy` | `Insert.insert` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `3835c671` | 14 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hierTr… | `bd92ae67` | 5 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoo… | `d661a59d` | 3 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `f1f95225` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | Fintype.card (OpenTheory.Generative.DepthSeparationAndHie… | `3835c671` | 14 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HasBreakpoints` | OpenTheory.Generative.DepthSeparationAndHierarchy.HasBrea… | `9094334a` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `188cbb4f` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `2b0ebdc9` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | g k (OpenTheory.Generative.DepthSeparationAndHierarchy.co… | `3ed3f2dd` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | 2 ^ (k - 1) - (v_Finset.card + 1) ≤ OpenTheory.Generative… | `50b719fc` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | 2 ^ (k - 1) - (k_2 + 1) ^ (k_1 + 1) ≤ OpenTheory.Generati… | `06fcb808` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassRate` | 1 / 4 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy… | `f65b77ed` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | OpenTheory.Generative.DepthSeparationAndHierarchy.evalArc… | `3835c671` | 14 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `0cc2e721` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | 1 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy.hyp… | `0f7b30fd` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | 1 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy.hyp… | `0f7b30fd` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | 1 / 4 - ↑v_Finset.card / 2 ^ (k + 1) ≤ ∫ (x : ℝ) in Set.I… | `2f2b1d19` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (OpenTheory.Generative.… | `f65b77ed` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (OpenTheory.Generative.… | `3835c671` | 14 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4D… | `3835c671` | 14 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun (i : Fin k) ↦ OpenTheory.DeepResid… | `7d1ff70d` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `Nat.factorial` | k.factorial ≤ Fintype.card (AddAut (Fin k → ZMod 2)) | `c9ead436` | 23 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod q \| ∃ f ∈ OpenTh… | `9965d88c` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | (OpenTheory.Generative.FoldedModAdd.foldedWithoutReplacem… | `d9283e2b` | 0 | `c2b6c86e` | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | ENNReal.ofReal (1 / 4) ≤ max ((StatLean.StatisticalLearni… | `517ab95c` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∃ f ∈ OpenTh… | `d26286a6` | 1 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∃ f ∈ OpenTh… | `72081609` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | ENNReal.ofReal (1 / 4) ≤ max ((StatLean.StatisticalLearni… | `ad18da5f` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | ENNReal.ofReal ↑(p - 3) ≤ (OpenTheory.Generative.Expanded… | `b884bcb4` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithArchitectures.foldModHeadC… | `d9283e2b` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | ¬∃ (S : MeasureTheory.Measure (Fin 4 → (ZMod 5 × ZMod 5) … | — | 0 | `c9ead436` | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | Nat.card ↑(OpenTheory.Generative.ExpandedAssumptionsTheor… | `c9ead436` | 23 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | Nat.card ↑(OpenTheory.Generative.ExpandedAssumptionsTheor… | `c9ead436` | 23 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | S {d : Fin n → (α × α) × α \| ∃ f ∈ OpenTheory.Generative… | `4de2902e` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | 2 ^ OpenTheory.Generative.ExpandedAssumptionsTheory.onlin… | `1a6532ac` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | 2 ^ OpenTheory.Generative.ExpandedAssumptionsTheory.onlin… | `02ee158a` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRFailureProb` | Filter.Tendsto (fun (p : ℕ) ↦ OpenTheory.Generative.Expan… | `3e42782d` | 1 | `c9ead436` | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRMinimaxErr` | (∀ᶠ (p : ℕ) in Filter.atTop, ENNReal.ofReal (1 / 4) ≤ Ope… | `0a1a6fa1` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_unbounded_ratio` | ∀ᶠ (p : ℕ) in Filter.atTop, r_1 * (↑k * ↑k * Real.log (↑k… | `ef32f441` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Assum… | `a9db8e27` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Assum… | `defa886d` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ModArithArchitectures.foldModMatrix` | OpenTheory.Generative.ModArithArchitectures.foldModMatrix… | `2e42ef91` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ScaleContext.limitFilter` | Filter.Tendsto (OpenTheory.Generative.ExpandedAssumptions… | `e1476493` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (MeasureTheory.Measure.map … | `34f76d1f` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `StatLean.StatisticalLearning.bestRisk` | 0 < StatLean.StatisticalLearning.risk (OpenTheory.Assumpt… | `44834c3e` | 0 | `c9f472fd` | 0 |
| `ctx_expanded_assumptions` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk (OpenTheory.Assumptions… | `5ff5ee1b` | 4 | — | 0 |
| `ctx_expanded_assumptions` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk (OpenTheory.Assumptions… | `a0e9dade` | 2 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun (t : ℝ) ↦ OpenTheory.Generative.Continuou… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun (t : ℝ) ↦ OpenTheory.Generative.SparsePar… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun (t : ℝ) ↦ OpenTheory.Generative.SparsePar… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `Nat.choose` | ∃ (S : Finset (Fin k)), S.card = k_2 ∧ 1 - ↑k_1 / ↑(k.cho… | `ba4a87b4` | 1 | — | 0 |
| `ctx_feature_learning` | `Nat.choose` | ∃ (s : Fin k_2 ↪ Fin k), f ⟨k_2 - 1, ⋯⟩ ^ 2 * (1 - ↑k_1 /… | `f6a9e5b2` | 0 | — | 0 |
| `ctx_feature_learning` | `Nat.decLe` | (∑ r : Fin k_1, if 1 ≤ ↑r then f r ^ 2 else 0) ≤ OpenTheo… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `Norm.norm` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `573a8c01` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta v_Finset (OpenTheory.As… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE r_1 … | `88957dfc` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Genera… | `e6a31a88` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.Generati… | `0f90edbf` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | Filter.Tendsto (fun (m : ℕ) ↦ r / √↑m) Filter.atTop (nhds… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | (StatLean.StatisticalLearning.sampleLaw P n) {S : StatLea… | `66135701` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | (StatLean.StatisticalLearning.sampleLaw OpenTheory.Genera… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | ∫ (x : Fin n → ℝ), (f (OpenTheory.Generative.ContinuousFe… | `525b1d49` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | ∫ (x : Fin n → ℝ), (r_1 * OpenTheory.Generative.Continuou… | `9495c7a1` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | ∫ (x : Fin n → ℝ), (r + OpenTheory.Generative.ContinuousF… | `cbadd6d6` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | (StatLean.StatisticalLearning.sampleLaw P n) {S : StatLea… | `0e68654a` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | ∫ (S : StatLean.StatisticalLearning.Sample ((Fin k → ℝ) ×… | `f64e239f` | 1 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | (1 - ↑k / ↑n ≤ 1 / ↑n * ∑ j : Fin n, OpenTheory.Generativ… | `9c6fcf7e` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity` | Open Frontier 6 (Rung 2A): unrestricted joint random-init… | — | 0 | — | 1 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | ∃ (S : Finset (Fin k)), S.card = k_2 ∧ ∀ (t : Fin k_1), \… | `122a9b44` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.learnedW1` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `ab8220ad` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | OpenTheory.Generative.SparseParityFeatureLearning.popMSE … | `e5bf4f53` | 0 | `a3aea0bc` | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | 1 ≤ OpenTheory.Generative.SparseParityFeatureLearning.pop… | `34a75cfd` | 0 | `a3aea0bc` | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.rawOneStepW1` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `c7efdbce` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | 99 / 100 ≤ (StatLean.StatisticalLearning.sampleLaw (OpenT… | `b691ddf6` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | 1 - r_3 ≤ (StatLean.StatisticalLearning.sampleLaw (OpenTh… | `6ae17f18` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | OpenTheory.Generative.SparseParityFeatureLearning.walshCh… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD` | Open Frontier 7 (Rung 2B): unrestricted joint multi-step … | — | 0 | — | 1 |
| `ctx_feature_learning` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2F… | `a3aea0bc` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.TwoLayerNet.W₁` | (OpenTheory.Generative.ContinuousFeatureLearning.afterBat… | `cdc86a0c` | 2 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.TwoLayerNet.forward` | (OpenTheory.Generative.SparseParityFeatureLearning.traine… | `a3aea0bc` | 21 | — | 0 |
| `ctx_folded_modadd` | `Dvd.dvd` | 3 < 6 ∧ 3 ∣ 6 ∧ (∀ (a b : ZMod 6), OpenTheory.Assumptions… | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `Dvd.dvd` | ¬k_1 ∣ k | `8fa3b8c9` | 0 | — | 0 |
| `ctx_folded_modadd` | `Finset.filter` | {pair : ZMod q × ZMod p \| OpenTheory.Generative.ModArith… | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | ∃ (π_in : Equiv.Perm (ZMod 17)) (π_out : Equiv.Perm (ZMod… | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | Nat.Prime 3 ∧ Nat.Prime 5 ∧ ¬5 < 3 ∧ Function.Injective (… | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | ∃ (Q : MeasureTheory.Measure ((ZMod 17 × ZMod 17) × ZMod … | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `Nat.descFactorial` | ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (1 / 2 * (↑((p * … | `29fec30e` | 0 | — | 0 |
| `ctx_folded_modadd` | `Nat.factorial` | ↑(p * p) < 1 / r * Real.log (↑(p.factorial * q.factorial … | `486cd5d1` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | (∀ (s : ZMod p), OpenTheory.Assumptions.Instances.FoldedM… | `88ba81b8` | 1 | `7c1d02ff` | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | ENNReal.ofReal (1 / 2) ≤ S {d : Fin n → (ZMod p × ZMod p)… | `30da7710` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | ENNReal.ofReal (1 / 2) ≤ (OpenTheory.Generative.FoldedMod… | `82246190` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod q \| ∃ h ∈ OpenTh… | `5923ebd3` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod q \| ∃ h ∈ OpenTh… | `f1c73f70` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod q \| ∃ h ∈ OpenTh… | `3eecd874` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | (OpenTheory.Generative.FoldedModAdd.foldedIidDatasetLaw p… | `07367525` | 20 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | Nat.card ↑(OpenTheory.Assumptions.Instances.FoldedModular… | `07367525` | 20 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | (OpenTheory.Generative.FoldedModAdd.foldedIidDatasetLaw p… | `f7e77403` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | ∃ (a : ZMod p) (b₁ : ZMod p) (b₂ : ZMod p), b₁ ≠ b₂ ∧ Ope… | `336e72ba` | 22 | `7c1d02ff` | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedPermEquiv` | OpenTheory.Assumptions.Instances.FoldedModularAddition.fo… | `7bbf8a09` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | Fintype.card ↥(OpenTheory.Assumptions.Instances.FoldedMod… | `47e044bc` | 5 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | Fintype.card ↥(OpenTheory.Assumptions.Instances.FoldedMod… | `07367525` | 20 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | ENNReal.ofReal (1 / 4) ≤ ⨆ (π_in : Equiv.Perm (ZMod p)), … | `5264b911` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | ENNReal.ofReal (1 / 2) ≤ max (S {d : Fin n → (ZMod p × ZM… | `4f8a5945` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (1 / 2 * (1 - 4 *… | `1cf8e7cb` | 1 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | ∃ (n : ℕ), 8 * ↑p * Real.log (4 * ↑p / r) ≤ ↑n ∧ ↑n ≤ ↑p … | `ef5dec68` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Task.IsAddHom` | ¬OpenTheory.Assumptions.Task.IsAddHom (OpenTheory.Assumpt… | `07367525` | 20 | `336e72ba`, `bc92f999` | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithArchitectures.foldModHeadC… | `618eede6` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | ENNReal.ofReal (↑q / (2 * (↑p * ↑p))) ≤ ⨆ (π_in : Equiv.P… | `41a020cf` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | ∫ (d : Fin n → (ZMod p × ZMod p) × ZMod q), OpenTheory.Ge… | `8a33b5b9` | 0 | `9cf3aa39` | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | ENNReal.ofReal (↑q / (2 * (↑p * ↑p))) ≤ ⨆ (π_in : Equiv.P… | `13c64105` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.GuardedContaminated` | (∃ (n : ℕ), 1 ≤ n ∧ ∀ (π_in : Equiv.Perm (ZMod p)) (π_out… | `47e044bc` | 5 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.GuardedContaminated` | ∃ (Q₁ : MeasureTheory.Measure ((ZMod p × ZMod p) × ZMod q… | `b1d416b2` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.GuardedContaminated` | ∃ (Q₁ : MeasureTheory.Measure ((ZMod p × ZMod p) × ZMod q… | `4ce67909` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `83d47779` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithDynamics.foldedGDTrajectory` | OpenTheory.Generative.ModArithDynamics.foldedGDTrajectory… | `d18c7636` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq… | `22796579` | 1 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | (∀ (x : ZMod p × ZMod p), ∑ i : Fin (2 * p), (OpenTheory.… | `1b629173` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierTask2Readout` | ∑ y : ZMod q, ∑ j : Fin (2 * p), (OpenTheory.Generative.M… | `1d486727` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | ↑p * (↑p - 1) / 2 ≤ ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMo… | `b6b8fc88` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Assump… | `7c1d02ff` | 38 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Assump… | `a82a8f72` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_Task2_TightWorExactRecoveryUpper` | Open Frontier 5: matching O((p² / q) log(p / (q δ))) With… | — | 0 | — | 1 |
| `ctx_folded_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task2_DeepNonlinearCompositionalGrokking` | Open Frontier 2: unrestricted arbitrary-depth random-init… | — | 0 | — | 1 |
| `ctx_folded_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.Task2PredictiveCert` | OpenTheory.Specs.Generative.ModArithMaster.Task2Predictiv… | `6a871f9b` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung1DiscreteGroupCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung1D… | `6a871f9b` | 0 | — | 0 |
| `ctx_folded_modadd` | `Set.Ioo` | ∃ ε ∈ Set.Ioo 0 (ENNReal.ofReal (1 / (36 * ↑p))), (∀ (Q :… | `4753667c` | 0 | — | 0 |
| `ctx_folded_modadd` | `TorchLean.Tensor.getScalar` | (∀ (a b : ZMod p) (y : ZMod q), ((OpenTheory.Generative.M… | `3b71417e` | 0 | — | 0 |
| `ctx_full` | `pred:ContinuousXY` | ContinuousXY(f) | `73adb929` | 1 | — | 1 |
| `ctx_full` | `pred:ContinuousXZ` | ContinuousXZ(compXYZ(g, f)) | `3a1a06ee`, `eb29b8ca` | 1 | — | 0 |
| `ctx_full` | `pred:CostLeXY` | CostLeXY(f, B₁) | — | 0 | — | 1 |
| `ctx_full` | `pred:CostLeXZ` | CostLeXZ(compXYZ(g, f), natAdd(B₂, B₁)) | `f008a1d1` | 0 | `cc0f4b18`, `9247e638` | 0 |
| `ctx_full` | `pred:LipschitzXY` | LipschitzXY(L₁, f) | — | 0 | `a6404188` | 0 |
| `ctx_full` | `pred:LipschitzXZ` | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `bb09e92f` | 0 | `73adb929`, `8b6ac5ac` | 0 |
| `ctx_full` | `pred:MeasurableXY` | MeasurableXY(f) | `a6404188` | 3 | — | 0 |
| `ctx_full` | `pred:MeasurableXZ` | MeasurableXZ(compXYZ(g, f)) | `b73595e4` | 3 | — | 0 |
| `ctx_full` | `pred:ProbLeX` | ProbLeX(unionX(E₁, E₂), ennrealAdd(δ₁, δ₂)) | `fbe9c2c8` | 0 | `789d36dc`, `3a7fd217` | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `2b2b67f2` | 0 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv ctx.dataLaw (ctx.marginalGen x) ≤… | `00c594ca` | 0 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `09f6458b`, `c1fd7059` | 0 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `f5da3b25` | 6 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv ctx.dataLaw (ctx.marginalGen x) ≤… | `e3da6e95` | 2 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (μ.bind ⇑κ) (μ_1.bind ⇑κ_1) ≤ Inf… | `53ca9482`, `5c6f8573` | 0 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `21b73f00` | 0 | — | 0 |
| `ctx_generative_dro` | `MeasureTheory.IsProbabilityMeasure` | (∀ (g : Fin k), MeasureTheory.IsProbabilityMeasure ((Open… | `94317883` | 0 | `7427a339` | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.discreteExpectedLogLik` | OpenTheory.Generative.GenerativeModelingTheory.discreteEx… | `f8b797e7` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | ENNReal.ofReal (1 - r_1) ≤ (OpenTheory.Generative.Generat… | `dd1c0874` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | (∀ (w : α → ℝ), OpenTheory.Generative.GenerativeModelingT… | `7427a339` | 23 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | OpenTheory.Generative.GenerativeModelingTheory.uniformAvg… | `7427a339` | 23 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk` | (OpenTheory.Generative.GenerativeModelingTheory.multiGrou… | `0296201d` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist ctx.toMetric.toMeas.dataLa… | `7c206095` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist ctx.dataLaw (ctx.genLaw x)… | `3dbd8ff1` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 ctx.toMeas.dataLaw (c… | `b29ac8c1` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 ctx.toMeas.dataLaw (c… | `c4c53b78` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `a281c28c` | 1 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `721e50e2` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `7764789e`, `81ddcd86` | 2 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `07618b20` | 1 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPr… | `a179257f` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPr… | `7427a339` | 23 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5G… | `7427a339` | 23 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | ENNReal.ofReal (r / 2) * (1 - ENNReal.ofReal √((Informati… | `dd277ce2` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | ENNReal.ofReal (r / 2) * (1 - ENNReal.ofReal √((Informati… | `5a6a01f4` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (MeasureTheory.Measure.map f s.po… | `4ca25d14` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (MeasureTheory.Measure.map f μ) (… | `33566124` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (s.population.bind ⇑κ) (s_1.popul… | `0cb5116d` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (μ.bind ⇑κ) (μ_1.bind ⇑κ) ≤ Infor… | `33566124` | 0 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure μ | `853c3b97` | 7 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | MeasureTheory.tvDist s.population s_1.population = ∫ (x :… | `ed78fea2` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.IsCoupling` | ∃ (γ : MeasureTheory.Measure (α × α)), OpenTheory.Probabi… | `cc31c981` | 5 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (r / 2) * (1 - OpenTheory.Probability.tvDi… | `4647a716` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (2 * (OpenTheory.Probability.tvDist μ μ_1)… | `cc31c981` | 5 | `293cd1cb`, `853c3b97` | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (r / 2) * (1 - OpenTheory.Probability.tvDi… | `084c4f19` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | \|∫ (x : α), f x ∂μ - ∫ (x : α), f x ∂μ_1\| ≤ ↑c * (OpenT… | `ac77dec2` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (F : ↑unitInterval → Fin n → α × β), Measurable F ∧ Mea… | `a85ca9c0` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f : ↑unitInterval → α), Measurable f ∧ MeasureTheory.M… | `e487dfb6` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_pop : α → ↑unitInterval → β) (g_task : α → β → ↑unit… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (z_map : ↑unitInterval → β) (dec_map : γ → β → ↑unitInt… | `e1db0466` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_init : ↑unitInterval → α) (f_pol : ℕ → α → ↑unitInte… | `ba17e3a0` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (g : α → ↑unitInterval → β), Measurable (Function.uncur… | `aca9a041` | 1 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_pop : α → ↑unitInterval → β) (g_task : α → β → ↑unit… | `f31063b8` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_pop : ↑unitInterval → α) (g_task : α → ↑unitInterval… | `633677c7` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_data : ↑unitInterval → α) (f_gen : β → ↑unitInterval… | `8806b8cb` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | ∃ (prompt : MeasureTheory.Measure (Fin n → α)) (κ : OpenT… | `eab0abb9` | 2 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | ∃ (prompt : MeasureTheory.Measure (Fin n → α × β)) (κ : O… | `a85ca9c0` | 0 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure S | `09106d9e`, `56d0e1a5` | 0 | `aca9a041` | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID P S ↔ S = OpenTheory.… | `9c9af3f6` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | ∃ (S : MeasureTheory.Measure (Fin 3 → Bool × Bool)), Fint… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.InBox` | (∃ (x : TorchLean.Tensor ℝ [k]), OpenTheory.Exact.InBox v… | `8a885c77` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.Net.eval` | (OpenTheory.Exact.reluMLP k [k_1] k_2).eval ((v_LinearPar… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.PairedContext.left` | (OpenTheory.Generative.PairedContext.ofSettingWithAlgorit… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.SaddleContext.maximinVal` | ctx.maximinVal ≤ ctx.minimaxVal | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (NN.GraphSpec.Models.ml… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine (f ∘ g) | `e4115565` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine (Spec.lin… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine Activatio… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine fun (x : … | `e4115565` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `afc3205b` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `6795e818` | 0 | `dbde0f0c`, `9a9c0cee` | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous (f … | `a77f3cb8` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous Act… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Sound` | OpenTheory.Sound (MeasureTheory.Measure.dirac ()) (fun (x… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `Optim.Step.parameters` | (OpenTheory.Generative.sgdStep f k x v_SGDState).paramete… | `fc9a880c` | 20 | — | 0 |
| `ctx_l3_contexts` | `Optim.Step.parameters` | (OpenTheory.Generative.adamWStep f k x v_AdamWState).para… | `474d856e` | 0 | `fc9a880c` | 0 |
| `ctx_l3_contexts` | `ProbabilityTheory.IsMarkovKernel` | ∃ (κ : OpenTheory.Assumptions.Canonical.Chain (α × β) n),… | `a85ca9c0` | 0 | — | 0 |
| `ctx_l3_contexts` | `ProbabilityTheory.IsMarkovKernel` | ∃ (κ : OpenTheory.Assumptions.Canonical.Chain α n), (∀ (i… | `eab0abb9` | 2 | — | 0 |
| `ctx_l3_contexts` | `ProbabilityTheory.IsMarkovKernel` | ∃ (κ : OpenTheory.Assumptions.Canonical.Chain (α × β) n) … | `a85ca9c0` | 0 | — | 0 |
| `ctx_l3_contexts` | `TorchLean.Tensor.getScalar` | (OpenTheory.Torch.legacyForward v_TwoLayerNet (OpenTheory… | `fc9a880c` | 20 | — | 0 |
| `ctx_relabelled_modadd` | `Continuous` | Continuous v_DeepReLUMLP.evalTensor ∧ OpenTheory.Grammar.… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 17)) (n : ℕ) (S : MeasureTheory.M… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 5)) (n : ℕ) (sel : (ZMod 5 × ZMod… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 5)) (n : ℕ) (Q : MeasureTheory.Me… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 7)) (n : ℕ) (ε : ENNReal) (Q₁ : M… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 67)) (S : MeasureTheory.Measure (… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `NeZero` | ∃ (π : Equiv.Perm (ZMod (2 * 3 ^ 14))) (S : MeasureTheory… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | 1 ≤ ↑(Nat.card ↑(OpenTheory.Assumptions.Instances.Relabel… | `be2bce75` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∃ f ∈ OpenTh… | `ea754427` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | ENNReal.ofReal (1 / 2) ≤ S {d : Fin n → (ZMod p × ZMod p)… | `c1fd85a1` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | (OpenTheory.Generative.RelabelledModAddSampling.iidDatase… | `61d83764` | 2 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | ENNReal.ofReal (1 / 2) ≤ (OpenTheory.Generative.Relabelle… | `cf707c85` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∃ f ∈ OpenTh… | `75300ad2` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∃ f ∈ OpenTh… | `22a87b5f` | 0 | `9059ceba` | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | Nat.card ↑(OpenTheory.Assumptions.Instances.RelabelledMod… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | ∃ (π₁ : Equiv.Perm (ZMod p)) (π₂ : Equiv.Perm (ZMod p)), … | `419925f9` | 0 | `8cb81f37` | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | ENNReal.ofReal (1 / 2) ≤ max (S {d : Fin n → (ZMod p × ZM… | `51a93b48` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | ¬3 ≤ 2 ∧ (¬∃ (U : ZMod 3 → Fin 2 → ℝ) (h : ZMod 3 × ZMod … | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| A d ≠ OpenTh… | `5f1440d3` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | OpenTheory.Assumptions.Instances.RelabelledModularAdditio… | `1b3ee176` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | p ≤ k | `ef55acf5`, `000ffa57`, `f26f8dbb` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Task.GroupLaw` | OpenTheory.Assumptions.Task.GroupLaw (OpenTheory.Assumpti… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | ENNReal.ofReal (↑(p - 4) / (2 * (↑p * ↑p))) ≤ ⨆ (π : Equi… | `ad58eba6` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | S {d : Fin n → α × β \| ∃ h ∈ v_Finset, (∀ (i : Fin n), h… | `67abf55d` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | ENNReal.ofReal (↑(p - 4) / (2 * (↑p * ↑p))) ≤ ⨆ (π : Equi… | `77d77774` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.GuardedContaminated` | ∃ (Q₁ : MeasureTheory.Measure ((ZMod 7 × ZMod 7) × ZMod 7… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.GuardedContaminated` | ∃ (Q₁ : MeasureTheory.Measure ((ZMod p × ZMod p) × ZMod p… | `edb3c99e` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | p ≤ k ∧ p ≤ k_1 * k_3 | `381ee794` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | OpenTheory.Generative.ModArithArchitectures.attnLogits (O… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.deepReLULogits` | OpenTheory.Generative.ModArithArchitectures.deepReLULogit… | `bf29cd1d` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.depthLTransformerLogits` | OpenTheory.Generative.ModArithArchitectures.depthLTransfo… | `38122c0e` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits … | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | ¬(¬3 ≤ 2 ∧ (¬∃ (U : ZMod 3 → Fin 2 → ℝ) (h : ZMod 3 × ZMo… | — | 0 | `8cb81f37` | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | OpenTheory.Generative.ModArithArchitectures.quadLogits (O… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | p ≤ k ∧ p ≤ k_1 ∧ p ≤ k_2 * k_4 ∧ p ≤ k_6 | `a3aa7c27` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | OpenTheory.Generative.ModArithArchitectures.selectiveSSML… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.TwoLayerFactorState.a` | (∀ (t : ℕ), ↑t < Real.log (√(f x / 2) / v_TwoLayerFactorS… | `6feabee9` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.TwoLayerFactorState.a` | (∀ (t : ℕ), ↑t < Real.log (√(1 / 2) / r_2) / r → ∀ (k : F… | `fc390992` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.VecAdamState.params` | (OpenTheory.Generative.ModArithDynamics.vecAdamTrajectory… | `a73f625f` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.VecAdamState.params` | (∀ (t : ℕ), (OpenTheory.Generative.ModArithDynamics.vecAd… | `57b70369` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | (∀ (x : ZMod p × ZMod p), (∑ i : Fin (2 * p), OpenTheory.… | `c717604a` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierTask1Readout` | ∑ c : ZMod p, ∑ j : Fin (2 * p), (OpenTheory.Generative.M… | `354ba65f` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierTask1Readout` | ∑ c : ZMod p, ∑ j : Fin (2 * p), (OpenTheory.Generative.M… | `354ba65f` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierTask1Readout` | ∑ c : ZMod p, ∑ j : Fin (2 * p), (OpenTheory.Generative.M… | `354ba65f` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.quadL2NormSq` | OpenTheory.Generative.ModArithDynamics.quadL2NormSq (Open… | `64639b14` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.spectralGrad` | OpenTheory.Generative.ModArithDynamics.spectralGrad (Open… | `54bee63b` | 2 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.spectralMomentumTrajectory` | ∃ (C : α → Fin k × Fin (2 * p) → ℝ), (∀ (y : α) (j : Fin … | `ef449366` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.spectralMomentumTrajectory` | ∃ (C : β → γ → ℝ), (∀ (y : β) (j : γ), 0 ≤ C y j) ∧ ∀ (t … | `c2f221e9` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetSymProj` | (∀ (y : α) (j : Fin k × Fin (2 * p)), OpenTheory.Generati… | `ada00104` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | ∃ (π : Equiv.Perm (ZMod 5)) (u : ZMod 5) (v : ZMod 5) (n … | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.adamWTrajectory` | OpenTheory.Generative.RelabelledModAddNeural.adamWTraject… | `e06b5d2d` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory` | OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory… | `e06b5d2d` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory` | OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory… | `e06b5d2d` | 0 | `8cb81f37` | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.logits` | OpenTheory.Generative.RelabelledModAddNeural.logits Real.… | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | ↑p * (↑p - 1) ≤ ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,… | `4c306711` | 8 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | (∀ (π : Equiv.Perm (ZMod 3)) (a b : ZMod 3), a ≠ b → ∑ i … | `8cb81f37` | 43 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddSampling.iidDatasetLaw` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∀ (i : Fin n… | `b6da2118` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_DeepNonlinearAdamWGrokking` | Open Frontier 1: unrestricted arbitrary-depth (L ≥ 2, m ≥… | — | 0 | — | 1 |
| `ctx_relabelled_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.Task1PredictiveCert` | OpenTheory.Specs.Generative.ModArithMaster.Task1Predictiv… | `6fa737bc` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | OpenTheory.Specs.Generative.ModArithMaster.task1Predicted… | `081257c4` | 9 | — | 0 |
| `ctx_sequence_icl` | `HasDerivAt` | HasDerivAt (fun (s : ℝ) ↦ OpenTheory.Generative.ICLLinear… | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `HasDerivAt` | HasDerivAt (fun (s : ℝ) ↦ OpenTheory.Generative.ICLLinear… | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `Norm.norm` | ‖OpenTheory.Generative.SequenceArchSeparation.attnLogits … | `934ed0ac` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.SequenceArchSeparation.twoLayerAtt… | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.SequenceArchSeparation.twoLayerAtt… | `874d84c6` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `46d565fd` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | v_ICLRegime.WStar = (↑v_ICLRegime.N / (↑v_ICLRegime.N + ↑… | `5ac8a1e6` | 0 | `7a061960` | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | OpenTheory.Generative.ICLLinearAttentionGD.witnessRegime4… | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLScaleBase.σ₂` | Filter.Tendsto (fun (N : ℕ) ↦ if hN : 1 ≤ N then ↑N * (v_… | `ee9edf8b` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq (Op… | `a9896a6e` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq (v_… | `bcad2443` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE v_Is… | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE v_Is… | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred … | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred (r… | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ScaleContext.limitFilter` | Filter.Tendsto (OpenTheory.Generative.SequenceArchSeparat… | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | (∀ (M : ℕ) [inst : NeZero M] (p : OpenTheory.Generative.S… | `5ba10c38` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | (∀ (M : ℕ), 1 ≤ M → ∀ (vals : Fin M → Fin k) (q : Fin M),… | `c038e46f` | 2 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.attnLogits` | (∀ (c : Fin k), c ≠ OpenTheory.Generative.SequenceArchSep… | `7f0faff5` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.causalRecurrentPred` | k ^ k_1 ≤ Fintype.card α ∧ (1 ≤ k → ↑k_1 * Real.log ↑k ≤ … | `7e7f8ec8` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | k_1 * (k - 1) ≤ k_2 | `218c4437` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | k_1 ≤ k_2 | `98828bfc` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.InContextRetrieval.iclRowWeights` | OpenTheory.InContextRetrieval.iclRowWeights (OpenTheory.G… | `0341b3a6` | 0 | `7a061960` | 0 |
| `ctx_sequence_icl` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3S… | `7a061960` | 15 | — | 0 |
| `ctx_sequence_icl` | `StatLean.StatisticalLearning.risk` | ∫ (S : StatLean.StatisticalLearning.Sample α n), StatLean… | `f23e5336` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Bool.and` | v_Prop ∧ v_Prop_1 | `f2ce5edd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Continuous` | ∃ (g : ℝ → ℝ) (hg : Measurable g), ¬Continuous g ∧ ∀ (n :… | `5c31118a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Finite` | Fintype.card α ≤ k ∧ Finite α ∧ Countable α | `175af545` | 0 | `648fae9b` | 0 |
| `ctx_setting_bridge_near` | `Function.update` | (StatLean.StatisticalLearning.sampleLaw μ n) {S : StatLea… | `34594686` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Inter.inter` | (μ.prod μ_1) {p : α_5 × α_6 \| f p.1 ∧ g p.2 ∧ s ∉ OpenTh… | `bcbe894d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `LipschitzWith` | ∃ (g : ℝ → ℝ) (hg : Measurable g), (∀ (L' : NNReal), ¬Lip… | `5c31118a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.Measure.prod` | (μ.prod μ_1) E_2 ≤ e + e_1 | `fe785e6e`, `6e65d432` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.tvDist` | MeasureTheory.tvDist (OpenTheory.Assumptions.Instances.Fo… | `ae0fc51b`, `4bb21b3f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | OpenTheory.Assumptions.Architecture.ArchitectureIs v_Arch… | `6669ab5a`, `0f9e9961` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.DepthLE` | OpenTheory.Assumptions.Architecture.DepthLE k_1 (v_Arch.s… | `0a29a1ce` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.DepthLE` | OpenTheory.Assumptions.Architecture.DepthLE k v_Arch f ∧ … | `914eb330` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `177b4bcd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `ad6c6f0e` | 6 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `39e5aae2` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `177b4bcd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `ad6c6f0e` | 6 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | f ∈ OpenTheory.Assumptions.Instances.FoldedModularAdditio… | `daddbe08` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | (∃ (a : ZMod p) (b₁ : ZMod p) (b₂ : ZMod p), b₁ ≠ b₂ ∧ Op… | `a458e54b` | 2 | `648fae9b` | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | `3b4f3330` | 0 | `648fae9b` | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | ∫⁻ (d : Fin n → α × β), A d ∂S ≤ e | `02b3e03c`, `26864426` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.labelled` | ∃ (g_1 : α → β) (hg : Measurable g_1), ¬g g_1 ∧ ∫⁻ (d : F… | `ce6de0b8` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | ∫ (S : Fin n → α × β), s.risk (A S) ∂s.sampling ≤ r_2 + (… | `857303a5` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {S : Fin n → α × β \| r + 2 * r_1 < s.risk (A … | `c152e6a5` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk x ≤ r + r_1 * e.toReal | `d6bb6e17` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta v_Finset_1 f | `84de3b48` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.dataLaw` | StatLean.StatisticalLearning.sampleLaw (OpenTheory.Assump… | `a0474206` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.dataLaw` | ∃ (g : α → β) (hg : Measurable g), ¬f g ∧ ∫⁻ (d : StatLea… | `ef4aa50c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet (ProbabilityTheory.unifo… | `eca6788b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `2fbf8b64` | 26 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `648fae9b` | 75 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ_1 n) {qs : Stat… | `91fb830e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n_1) {qs : Stat… | `38d7168d` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `96ff68b6` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Bridg… | `e1b49f8c` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs : StatLe… | `03bc289f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `ab8d840b` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw μ n_1).prod s.sa… | `a9e6a41e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | have η := (3 - √5) / 2 * (r + r_1); have gap := 2 * √(Rea… | `96ff68b6` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `6370e83a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (OpenTheory.Bridge.Demo.groupLawQueryLaw p k) {qs : (Fin … | `bf6fe97e` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw μ n) {qs : StatLe… | `03bc289f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `5a436e52` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `2fbf8b64` | 26 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `2fbf8b64` | 26 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw μ n_1).prod s.sa… | `1e8e586a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `fef75769` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw μ n_1).prod s.sa… | `f53976a4` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `648fae9b` | 75 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `bf6fe97e` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `66e27a24` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (S.prod (Probabil… | `a57ede8f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.BridgePropagation.NatCostBudget.toCostVector` | v_NatCostBudget.toCostVector ≤ v_NatCostBudget_1.toCostVe… | `fc36d2b2` | 0 | `648fae9b` | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | Filter.Tendsto (fun (n : ℕ) ↦ r * (↑n + 1) * r_3 / ((r + … | `e7de5ec7` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation` | r + (r_1 + r_2 / r_3) * r_4 < r_5 ∧ (∀ (n : ℕ), r_2 / (r_… | `7015a821` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.FoldedModTester.foldedSettingDataLaws` | ∫⁻ (d : Fin n → (ZMod p × ZMod p) × ZMod q), A d ∂S ≤ e | `2decacd7` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` | μ_1 E ≤ e + e_1 | `785eeefd`, `7742ae0a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `648fae9b` | 75 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `648fae9b` | 75 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E e_1 | `b876d583` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal μ (OpenTheory.Bridge.Inva… | `648fae9b` | 75 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `378acdf3` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `648fae9b` | 75 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal S (S.prod (ProbabilityThe… | `648fae9b` | 75 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `daddbe08` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal μ μ_1 f E_1 e | `1f621025` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `648fae9b` | 75 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `648fae9b` | 75 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Sampling.Accepts` | (OpenTheory.Bridge.Sampling.twoSampleLaw v_EmpiricalDatas… | `4879f1f7` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Sampling.Accepts` | (OpenTheory.Bridge.Sampling.twoSampleLaw μ μ_1 k) {x : (F… | `e7b3b424` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.linearityCheck` | ¬OpenTheory.Bridge.linearityCheck (OpenTheory.Assumptions… | `64ccaa82` | 0 | `648fae9b` | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | (∀ (δ_a δ_b : ZMod p → ℝ), OpenTheory.Generative.CoupledS… | `f527e4bd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | (∀ (δ_a δ_b : ZMod p → ℝ), OpenTheory.Generative.CoupledS… | `64ccaa82` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Probability.IsCoupling` | ∃ (γ : MeasureTheory.Measure (((ZMod p × ZMod p) × ZMod q… | `12590346`, `8eaf85b5` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal` | Open Frontier 3: dimension-independent O(1) (c = 64) Loca… | — | 0 | — | 1 |
| `ctx_setting_bridge_near` | `Rat.cast` | (WithLp.toLp 2 fun (i : Fin k) ↦ ↑(f i)) ∈ OpenTheory.Tra… | `8261cc5a` | 0 | `648fae9b` | 0 |
| `ctx_setting_bridge_near` | `Rat.cast` | 0 < ↑v_Rat ∧ (∀ (i : Fin k), 0 < ↑(f i)) ∧ ∀ (i : Fin k),… | `9bba6eb7` | 0 | `648fae9b` | 0 |
| `ctx_setting_bridge_near` | `Rat.cast` | 0 < ↑v_Rat ∧ 0 < ↑v_Rat_1 ∧ OpenTheory.MLPContractive.non… | `75adfaa4` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.empRisk` | ((StatLean.StatisticalLearning.sampleLaw P 397).prod (Ope… | `ae478aeb` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.empRisk` | ((StatLean.StatisticalLearning.sampleLaw v_EmpiricalDatas… | `12c1f71e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `8f9fc9df` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (α × β) n),… | `d06237c2` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | 1 - 4 * ↑v_Finset.card * ENNReal.ofReal (Real.exp (-2 * ↑… | `e7b3b424` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | (StatLean.StatisticalLearning.sampleLaw μ n) {S : StatLea… | `d0322900` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), ∫ (θ … | `17177412` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (α × β) n),… | `3db7a292` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample ((ZMod p × … | `1d4e04b0` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample α n), StatL… | `1d41ea6c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample ((ZMod p × … | `1d4e04b0` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (α × β) n),… | `14ef404e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk P (fun (g : α → β → ℝ) … | `aa7b375c` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | (StatLean.StatisticalLearning.sampleLaw μ n) {S : StatLea… | `b2a49add` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (ℓ x) μ | `117a62d8` | 1 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.sampling | `659f3d9e`, `0e91804f`, `c20a6b3f` | 13 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.CountableClass` | OpenTheory.Assumptions.Architecture.CountableClass f | `517a0f55` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.CountableClass` | OpenTheory.Assumptions.Architecture.CountableClass s.model | `fbe8a1d6` | 9 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 ℓ | `171f0b82` | 0 | `69927a29` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | ¬∃ (s : OpenTheory.Assumptions.Setting Bool Bool Bool Boo… | — | 0 | `69927a29` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | `dea4f4e9` | 7 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Nonneg` | OpenTheory.Assumptions.Objective.Nonneg s.loss | `a379ba8d` | 15 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Nonneg` | OpenTheory.Assumptions.Objective.Nonneg ℓ | `9ae5d6fc` | 1 | `69927a29` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.bayesRisk` | s.bayesRisk ≤ 0 | `517947e1` | 1 | `dea4f4e9`, `10dcabb9` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d : Fin n_1 → α × β \| 4 * A_1 d + 6 * √(2 * … | `066c7528` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d : Fin n → α × β \| 4 * A_1 d + 6 * √(2 * Re… | `af6ac93f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d : Fin n → α × β \| ∃ (θ : α_3), 2 * r + √(2… | `d962fada` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d : Fin n → α × β \| ∃ (θ : α_3), r < \|s.emp… | `ebcae4a0` | 0 | `40a235ce`, `5615fa25` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d : Fin n → α × β \| ∃ (θ : γ), r < \|s.empRi… | `647b3b91` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.task` | ⇑s.task =ᵐ[s.population] ⇑s_1.task | `02f27c80` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.taskDist` | ENNReal.ofReal ((OpenTheory.Assumptions.taskDist s.popula… | `23d1d612` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.binomCdf` | s.sampling {S : Fin n → α × β \| OpenTheory.BinomialTail.… | `f9a94879` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.count` | s.sampling {d : Fin n → α × β \| OpenTheory.BinomialTail.… | `f3270244` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | s.sampling (OpenTheory.BinomialTail.occamEvent s.pointLos… | `fcf1f07f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | (StatLean.StatisticalLearning.sampleLaw μ n) (OpenTheory.… | `c61c4c37` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | s.sampling (OpenTheory.BinomialTail.occamEvent s.pointLos… | `868fd57d` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | s.sampling (OpenTheory.BinomialTail.occamEvent s.pointLos… | `d5f068fc` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (OpenTheory.DesignSamp… | `4790ac1a` | 10 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.NativeSequentDisproved` | ¬OpenTheory.Generative.NativeSequentDisproved {s : OpenTh… | — | 0 | `69927a29` | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ennRisk` | OpenTheory.Generative.ennRisk s x = ENNReal.ofReal (s.ris… | `bb54b44c` | 0 | `254dfbbd`, `8587bbd4` | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist f | `8979785a` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.badEvent` | s.sampling (OpenTheory.PACBayes.badEvent s.pointLoss s.la… | `ecc07525` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.badEvent` | (StatLean.StatisticalLearning.sampleLaw μ n) (OpenTheory.… | `3e9fb811` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.expect` | OpenTheory.PACBayes.expect f f_2 ≤ OpenTheory.PACBayes.kl… | `b238214d` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.prodDist ℓ) (… | `28698cb5` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s : OpenTheory.Assumptio… | `7a98fc2b` | 0 | `69927a29` | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s : OpenTheory.Assumptio… | — | 0 | `69927a29` | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s : OpenTheory.Assumptio… | `7a98fc2b` | 0 | `69927a29` | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s : OpenTheory.Assumptio… | `7a98fc2b` | 0 | `69927a29` | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Universal` | OpenTheory.Pillars.Universal {s : OpenTheory.Assumptions.… | `69927a29` | 52 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | v_Population.risk (supervisedLossClass ℓ ℓ_1 x) - v_Popul… | `1f61971e` | 0 | `1056c1fa`, `e2ece4a1` | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `4e80e482` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw k_1 k_2) (fun (seed … | `4790ac1a` | 10 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (StatLean.StatisticalLearning.sampleLaw … | `f91c2046` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw k_1 k_3) (fun (s : F… | `b4aa05f5` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) (fu… | `ca7188dc` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (k_2 + k_3) k_4) (fu… | `e43fd706` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw k_1 k_3) (fun (s : F… | `d33b0880` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound s.sampling (fun (S : Fin k → α × β) (kp … | `f9a94879` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg ℓ f v_TwoLayerNet.forward\| ≤ … | `0d0468d0` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg ℓ f fun (x : Fin k → ℝ) ↦ Open… | `69927a29` | 52 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|(↑k)⁻¹ * ∑ i : Fin k, f_2 i * (f_3 (f i) - f_3 (g i))\|… | `c9caee69` | 0 | — | 0 |
| `ctx_setting_iid` | `Set.iUnion` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `8263c87b` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw μ n) {s : StatLea… | `3e9fb811` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `f43a21b3` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk μ ℓ x ∈ Set.Icc 0 1 | `117a62d8` | 1 | — | 0 |
| `ctx_setting_iid` | `entropyIntegralTrunc` | s.sampling {d : Fin n → α × β \| ∃ (θ : α_3), 2 * (4 * r … | `119c5ef2` | 0 | — | 0 |
| `ctx_setting_wellposed` | `AEMeasurable` | AEMeasurable f μ | `70aa9cd7`, `105ceea0` | 10 | — | 0 |
| `ctx_setting_wellposed` | `Continuous` | Continuous f | `d2967c05` | 7 | `2db5c741` | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable f | `bdb8e529` | 9 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.AEStronglyMeasurable` | MeasureTheory.AEStronglyMeasurable f μ | `ce986cd4` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure s.sampling | `6f0e960d` | 1 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure s.population | `b95c7aae` | 5 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.sampling | `481e3754` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.law | `8b07b971` | 3 | `1eee241a`, `b95c7aae` | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.Measure.bind` | S.bind (OpenTheory.Assumptions.Sampling.labelled (Probabi… | `c185d90e` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds v_Region fun (s : OpenTheory… | `7a715454` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (v_Region \ v_Region_1) f | `1a516970` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds v_Region g | `8b6a4455` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Regi… | `8c8fbb39` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability μ | `87ecb968` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability s.population | `481e3754`, `baec8c30` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Sampling.labelled` | OpenTheory.Assumptions.Sampling.labelled (ProbabilityTheo… | `dabd8558` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | s.risk x = (OpenTheory.Assumptions.taskDist s.population … | `24ba7d05` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | s.risk x ≤ s.excessRisk x | `1dc23a23` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Task.ViaNoise` | OpenTheory.Assumptions.Task.ViaNoise (fun (g : α → ↑unitI… | `f186d0f5` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.taskDist` | ENNReal.ofReal ((OpenTheory.Assumptions.taskDist s.popula… | `fd734a3a` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.minimaxExcess` | ENNReal.ofReal (r / 2) ≤ OpenTheory.Pillars.minimaxExcess… | `f650ca95` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (MeasureTheory.Measure.map … | `9486c4ef` | 6 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (OpenTheory.Assumptions.dat… | `35597ac0` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `36e9fa86` | 4 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel s.task | `481e3754`, `662d0bae` | 5 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel κ | `105ceea0` | 0 | — | 0 |
| `ctx_setting_wellposed` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (α × β) n),… | `a66ce238` | 0 | — | 0 |
| `ctx_setting_wellposed` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (α × β) n),… | `29b7960c` | 1 | — | 0 |
| `ctx_singular_slt` | `AnalyticOnNhd` | ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))… | `e2559e53` | 5 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | Filter.Tendsto (fun (n : ℕ) ↦ ∫⁻ (x : EuclideanSpace ℝ (F… | `c76af165` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.IsRLCT` | ∃ (lam : ℚ), 0 < lam ∧ OpenTheory.Singular.IsRLCT f g Mea… | `bc6956c8` | 0 | — | 0 |
| `ctx_singular_slt` | `ProbabilityTheory.stdGaussian` | ∃ (bad : ℕ → Set (EuclideanSpace ℝ (Fin k_1 × Fin k))), (… | `3edc55ac` | 3 | — | 0 |
| `ctx_singular_slt` | `ProbabilityTheory.stdGaussian` | ∃ (bad : ℕ → Set (EuclideanSpace ℝ (Fin k_1 × Fin k))), (… | `e00f2d5d` | 0 | — | 0 |
| `ctx_singular_slt` | `ProbabilityTheory.stdGaussian` | (∃ (bad : ℕ → Set (EuclideanSpace ℝ (Fin k_1 × Fin k))), … | `676f7067` | 0 | — | 0 |
| `ctx_sota_architectures` | `Equiv.swap` | ¬∃ (π : Equiv.Perm (ZMod 5)), π = Equiv.swap 0 1 ∧ π ≠ 1 … | — | 0 | `dfff2ea3` | 0 |
| `ctx_sota_architectures` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | (∀ (x : ZMod p × ZMod p) (c : ZMod p), (OpenTheory.Genera… | `21810e2f` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.flops` | (OpenTheory.Generative.ModArithSOTAArchs.sparseMoECost p … | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithSOTAArchs.circConvNetCost … | `1930b424` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithSOTAArchs.circConvNetCost … | `d60781ec` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithArchitectures.quadMLPCost … | `d60781ec` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.params` | 2 * (2 * p) = 4 * p ∧ (OpenTheory.Generative.ModArithSOTA… | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter… | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits v… | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits (… | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits… | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | ∃ (π : Equiv.Perm (ZMod p)), ∀ (θ : OpenTheory.Generative… | `1cdb65a8` | 0 | `dfff2ea3` | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | OpenTheory.Generative.ModArithSOTAArchs.dftC (OpenTheory.… | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.resL2Norm` | (∀ (θ : OpenTheory.Generative.ModArithSOTAArchs.ScaledRes… | `fe2581ed` | 1 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D r f … | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetStateAt` | ∑ t : Fin (4 * p), (OpenTheory.Generative.ModArithSOTAArc… | `fe2581ed` | 1 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | OpenTheory.Generative.ModArithSOTAArchs.smtLogits (OpenTh… | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | (∀ (j : Fin 2), 0 < OpenTheory.Generative.ModArithSOTAArc… | `dfff2ea3` | 7 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.swiGLULogits` | (∀ (c : ZMod p), OpenTheory.Generative.ModArithSOTAArchs.… | `4d18feba` | 1 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Specs.Generative.ModArithExpandedMaster.ExpandedModArithPredictiveCert` | OpenTheory.Specs.Generative.ModArithExpandedMaster.Expand… | `0f94ca65` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_SoftmaxTransformer_JointAttentionGD` | Open Frontier 4: joint weight-decayed GD across all 9 tra… | — | 0 | — | 1 |
| `ctx_sota_architectures` | `OpenTheory.Specs.Generative.ModArithExpandedMaster.SOTATwelveArchCert` | OpenTheory.Specs.Generative.ModArithExpandedMaster.SOTATw… | `1930b424` | 0 | — | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | f (x - r • y) ≤ f x - OpenTheory.LocalSharpnessDescent.st… | `0167043b` | 0 | `653c01d0` | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | f (x - OpenTheory.LocalSharpnessDescent.adaptiveStep r • … | `cc91ee68` | 0 | — | 0 |
| `ctx_training_dynamics` | `IsCompact` | ∃ (models : Finset α), (∀ g ∈ models, g ∈ E) ∧ ∀ h ∈ E, ∃… | `3a015719` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput v_Tensor v_Tensor_1 f - f… | `ebd23f66` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `0c04e46a` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPBatchTrajectory.batchShiftEnvelop… | `d0d977ae` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖v_ContinuousLinearMa… | `ebccc86c` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `40778dfa` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchBounds.output v_TwoLayerNet ℓ v_Matri… | `7ee5ef16` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖v_ContinuousLinearMa… | `4213287a` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖f z - v_ContinuousLi… | `4d4c80a9` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.AttentionAblation.postAttentionBlock (OpenThe… | `dbc9e431` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `eee47d43` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `c0841b4b` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `b70e056b` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_1), ‖(OpenTheory.KernelRi… | `4213287a` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design v_TwoLayerNe… | `ad5d039d` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.design (OpenTheory.MLPTrajecto… | `f6635c63` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `ecbb7276` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput v_TwoLayerNet … | `35fa815e` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory v… | `c82c4aca` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory v… | `4d53094a` | 0 | `e96d79a6` | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters k_2), ‖OpenTheory.MLPFixedD… | `1f2d4f8e` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖(ContinuousLinearMap.adjoint (OpenTheory.MLPFixedDesign.… | `5ab4c708` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ∃ (models : Finset (OpenTheory.Parameters k)), (∀ g ∈ mod… | `a065556d` | 4 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.BallCover.coverAxis` | (OpenTheory.BallCover.coverAxis r r_1 (k * k_1) + 1) ^ (k… | `a1c4ea86` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.archComplexity` | OpenTheory.ConvolutionalGeneralization.archComplexity (k … | `60975c8d` | 0 | `cb18e334`, `d879c8d6`, `a3c9cf73` | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convForward` | OpenTheory.ConvolutionalGeneralization.convForward v_Conv… | `653c01d0` | 105 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.EmpiricalRisk` | OpenTheory.EmpiricalRisk v_Sample (f r_2) ≤ r + Real.exp … | `aeca20cd` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureLearningAdvantage.biasSq` | r_1 < r_2 ∧ OpenTheory.FeatureLearningAdvantage.biasSq r_… | `8edd386b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE r_1 … | `125c96e9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.inputEnergy` | 0 ≤ OpenTheory.FeatureStep.inputEnergy f | `653c01d0` | 105 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.outputResidual` | \|OpenTheory.FeatureStep.outputResidual (OpenTheory.MLPTr… | `5073c50c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `e7c2387e` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `57232395` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `1a357ce0` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `15cf7388` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `5e92eed7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | r_1 ^ 3 ≤ \|OpenTheory.FeatureStep.preactivation (OpenThe… | `e05fa967` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.bilinearScore` | OpenTheory.InContextRetrieval.bilinearScore r (fun (l : F… | `971b71bb` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreTrajectory` | OpenTheory.InContextRetrieval.scoreTrajectory r f ℓ k_1 v… | `ec2c91fd` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.feature_learning_contraction_rate_strict_improvement` | 1 - r_1 ^ 2 / ↑k / r_2 < 1 - r ^ 2 / ↑k / r_2 ∧ (1 - r_1 … | `7e0a4246` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `00197d68` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have r_u := OpenTheory.MLPBatchTrajectory.batchOutput v_T… | `7392e5b6` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have u := OpenTheory.MLPBatchTrajectory.nonlinearBatchTra… | `3e30efbf` | 0 | `5b35009f` | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `62d631c5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have S_loc := OpenTheory.MLPLocalSharpness.mlpLocalSharpn… | `eb3a368b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.pl_trajectory_geometric_convergence` | f (g k) - r ≤ (1 - r_1 / r_2) ^ k * (f (g 0) - r) | `192b1c12` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `411bac5b` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.linearPrediction` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `173964cb` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.linearPrediction` | have D := ↑k_2 * (r_1 * r_5 * r_3 * r_4 * OpenTheory.Feat… | `451255ea` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearRate` | OpenTheory.MLPContractive.nonlinearRate k k_1 r r_1 r_2 r… | `15b63c4a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | have D := ↑k_2 * (r_1 * r_5 * r_3 * r_4 * OpenTheory.Feat… | `2d08a9a5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `69ae0e02` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | \|(OpenTheory.MLPTrajectory.atDisplacement v_TwoLayerNet … | `8e7f06d0` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MuPScaling.width_pos` | 0 < ↑k | `653c01d0` | 105 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | ¬∃ (leading : ℝ) (bulk : ℝ) (a₀ : ℝ), 0 ≤ bulk ∧ leading … | — | 0 | `653c01d0` | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun (z : γ) ↦ ‖OpenTheory.At… | `5a4ec38a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun (z : α) ↦ ‖OpenTheory.At… | `c00ec3a0` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun (z : γ) ↦ ‖OpenTheory.At… | `be98c2aa` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun (z : β) ↦ ‖OpenTheory.At… | `bc19d24a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun (z : β) ↦ ‖OpenTheory.At… | `a80e2e5d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | v_Population.IntegrableLoss f ∧ v_Population.risk f ≤ v_P… | `10026d5b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (v_Population.IntegrableLoss fun (z : β) ↦ ‖OpenTheory.At… | `676a443e` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `5bf23e0f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `f0c50a9c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | have rad := OpenTheory.MLPContractive.uniformNormEnvelope… | `bd2ec0df` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `11adaa96` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw v_Population.law … | `74c3086a` | 1 | `4b9c3cd4` | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (g k_1) - r ≤ (1 - r_1) ^ k_1 * (f (g 0) - r) | `a5471f54` | 0 | `bf34610f` | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (OpenTheory.PreconditionedDescent.preconditionedStep (O… | `002f8bff` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | f (OpenTheory.PreconditionedDescent.preconditionedStep g … | `30d7863d` | 0 | `653c01d0` | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress r v_Pa… | `8a5ed2cd` | 0 | `653c01d0` | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.signStep` | f (OpenTheory.PreconditionedDescent.signStep r v_Paramete… | `2cdd0b89` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.objective` | ∃ (w : OpenTheory.MLPEndpoint.TangentParameters k k_1), (… | `97f7ab50` | 27 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | v_ContinuousLinearMap (OpenTheory.RidgeRisk.ridgeSolution… | `ac1ebeda` | 12 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | ∃ (uStar : OpenTheory.Parameters (k_1 * k)), uStar = Open… | `57b500c7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNo… | `653c01d0` | 105 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization` | Open Frontier 9 (Core MLP): non-contractive arbitrary-dep… | — | 0 | — | 1 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.bulk` | 0 < ↑k ∧ 1 < (1 + r * v_SpectralGap.leading) / (1 + r * v… | `3cc733cf` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 1 - r_2 / r_1 * Real.exp (-2 * v_SpectralGap.gap * r) ≤ O… | `46df97ae` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 1 - r_2 / r_1 * Real.exp (-2 * v_SpikedModel.gap.gap * r)… | `f9342eb2` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 0 < 2 * v_MuPScaling.lr_W1 * v_SpectralGap.gap ∧ 1 - r_2 … | `0ac43ff6` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.leading` | 1 - r_2 / r_1 * ((1 + r * v_SpectralGap.bulk) / (1 + r * … | `3cc733cf` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `1c3325e1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep v_TwoLayerN… | `af59ef99` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | ∃ (models : Finset (OpenTheory.Parameters (k_1 * k))), (∀… | `556137fd` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.ConvolutionalGeneralization.convLoss… | `f4868010` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.TrajectoryGeneralization.paramLossLi… | `38d97143` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := r * OpenTheory.TransformerGeneralization.transf… | `9e015b5c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.TrajectoryGeneralization.paramLossLi… | `516f1370` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := r * OpenTheory.TransformerGeneralization.transf… | `5567a8f8` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | 2 * ((↑k - 1) * r_1 * Real.exp (-r_2 - ↑k_1 * r_3 * r_4))… | `cf457476` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | 0 ≤ OpenTheory.TransformerGeneralization.transformerLossL… | `90b150bf` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TransformerGeneralization.transformerStackLip` | OpenTheory.TransformerGeneralization.transformerStackLip … | `8de8d217` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | v_TwoLayerNet.forward f = ∑ k_2 : Fin k_1, v_TwoLayerNet.… | `653c01d0` | 105 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | ∃ (C : ℝ), \|v_TwoLayerNet.forward f - v_TwoLayerNet.forw… | `653c01d0` | 105 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | have S := \|v_TwoLayerNet.forward f - r\| + r_6; have R :… | `12f7a26e` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.empiricalApproxError` | OpenTheory.empiricalApproxError (OpenTheory.subspaceLiftN… | `653c01d0` | 105 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix - v_Matrix * v_Matrix_1)… | `2d8efc9a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (v_Matrix_1 - v_Matrix_1 * v_Matri… | `52fa7127` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm (OpenTheory.matVec v_Matrix f) ≤ √(Open… | `653c01d0` | 105 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun (i : Fin k) ↦ OpenTheory.residualS… | `3737c8d6` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun (i : Fin k) ↦ OpenTheory.DeepResid… | `33eb1070` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun (i : Fin k) ↦ OpenTheory.DeepResid… | `d261dcc2` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm (OpenTheory.DeepResidualScaling.deepRes… | `18895636` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | ∃ (lip : ℝ), 0 ≤ lip ∧ lip ≤ 1 + r_1 / √↑k_1 ∧ ∀ (x y : F… | `3737c8d6` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.subGaussianOpTail` | OpenTheory.subGaussianOpTail r ≤ OpenTheory.subGaussianOp… | `3f35b6bb` | 0 | `323b28c5`, `904a215d` | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (∀ (j : Fin k), j ≠ v_Fin → (OpenTheory.Attention.rowWeig… | `0fe70f18` | 1 | — | 0 |
