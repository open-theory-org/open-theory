# OpenTheory Frontier Compression & `[L_R, U_R]` Sharp-Rate Brackets

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

## Substantive Frontier Summary (Audit Toggle: OFF)

- **Frontiers Source:** `lean-graph` · **Brackets Source:** `lean-graph`
- **Top-Down Frontiers:** 614 targets (`true_ceiling`=605, collapsed `inherited_true`=4462, `false_floor`=35, `open_frontier`=11)
- **`[L_R, U_R]` Sharp Brackets:** 53 cells (`sealed`=22, `open-gap`=9, `upper-only`=13, `lower-only`=3, `open`=6)
- **Collapsed Audit Items (`tier1-logical` & vacuity checks):** 10 *(see `audit-view.md` for full Audit Toggle view)*

## Nested Region × Mechanical Lean Target Observable Matrix

| Context | Nested Region | Mechanical Observable | Inherited Ceiling | `[L_R, U_R]` Sharp Bracket | Open Frontier | Bridge |
|---|---|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.CoupledStabilityAndRobustness.quadLogitsVec` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ⊤ (empty assumptions) | `StatLean.StatisticalLearning.empRisk` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin n), ∑ c : ZMod p, (S i).2 c ^ 2 ≤ 1… [2c9845] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin n), ∑ c : ZMod p, (S i).2 c ^ 2 ≤ 1… [2c9845] | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin n), ∑ c : ZMod p, (S i).2 c ^ 2 ≤ 1… [2c9845] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : Ω), OpenTheory.Generative.CoupledStabil… [bc7d25] | `OpenTheory.Assumptions.Setting.empRisk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : Ω), OpenTheory.Generative.CoupledStabil… [bc7d25] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (ω : Ω), OpenTheory.Generative.CoupledStabil… [bc7d25] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (ω : Ω), OpenTheory.Generative.CoupledStabil… [25fe05] | `OpenTheory.Assumptions.Setting.empRisk` | inherited (1 from 70bc7d25) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (ω : Ω), OpenTheory.Generative.CoupledStabil… [25fe05] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (ω : Ω), OpenTheory.Generative.CoupledStabil… [25fe05] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `provably-untestable` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [6ca8e0] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [6ca8e0] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [6ca8e0] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsProbabilityMeasure Q | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ), LipschitzWith L_z (loss θ) ∧ ∀ (θ :… [99ed62] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ), LipschitzWith L_z (loss θ) ∧ ∀ (θ :… [99ed62] | `OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_wasserstein1_n_independent_transfer` | `none` | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ), LipschitzWith L_z (loss θ) ∧ ∀ (θ :… [99ed62] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ), LipschitzWith L_z (loss θ) ∧ ∀ (θ :… [99ed62] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower` | `open-frontier` | `open` | 1 open (Open Frontier 8 (Rung 4B): sharp matching…) | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ), LipschitzWith L_z (loss θ) ∧ ∀ (θ :… [99ed62] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ), LipschitzWith L_z (loss θ) ∧ ∀ (θ :… [99ed62] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [7373bd] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [7373bd] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [7373bd] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [7373bd] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [58f330] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | inherited (1 from c8b96b44) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [58f330] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [58f330] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [58f330] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [58f330] | `StatLean.StatisticalLearning.risk` | direct (1); inherited (1 from 617373bd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [739a5c] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | `none` | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [739a5c] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [739a5c] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [739a5c] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [739a5c] | `StatLean.StatisticalLearning.risk` | direct (1); inherited (1 from 617373bd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [c18796] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [c18796] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [c18796] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [c18796] | `StatLean.StatisticalLearning.risk` | inherited (2 from 617373bd, bd739a5c) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [72037c] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | `none` | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [72037c] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [72037c] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [72037c] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [72037c] | `StatLean.StatisticalLearning.risk` | direct (1); inherited (1 from 617373bd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [ccd451] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [ccd451] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [ccd451] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [ccd451] | `StatLean.StatisticalLearning.risk` | inherited (2 from 4e72037c, 617373bd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [70af5c] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [70af5c] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [70af5c] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [70af5c] | `StatLean.StatisticalLearning.risk` | direct (1); inherited (1 from 617373bd) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ InformationTheory.klDiv ρ ρ' ≠ ⊤ ∧ ∀ (θ : Θ) (… [b9bf41] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ InformationTheory.klDiv ρ ρ' ≠ ⊤ ∧ ∀ (θ : Θ) (… [b9bf41] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ InformationTheory.klDiv ρ ρ' ≠ ⊤ ∧ ∀ (θ : Θ) (… [b9bf41] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ InformationTheory.klDiv ρ ρ' ≠ ⊤ ∧ ∀ (θ : Θ) (… [b9bf41] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [84dc5f] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [84dc5f] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [84dc5f] | `StatLean.StatisticalLearning.empRisk` | direct (1); inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [280391] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [280391] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [280391] | `StatLean.StatisticalLearning.empRisk` | direct (1); inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [061c73] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [061c73] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [061c73] | `StatLean.StatisticalLearning.empRisk` | inherited (3 from 2582ffd0, e2280391) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [05e0ab] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | inherited (1 from c8b96b44) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [05e0ab] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [05e0ab] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [05e0ab] | `StatLean.StatisticalLearning.empRisk` | direct (1); inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.MeasureStabilityTransfer… [3dfc83] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.MeasureStabilityTransfer… [3dfc83] | `OpenTheory.Probability.tvDist` | inherited (1 from b07b9e52) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.MeasureStabilityTransfer… [3dfc83] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ OpenTheory.Generative.MeasureStabilityTransfer… [3dfc83] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [4c41f4] | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [4c41f4] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [4c41f4] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8e66a6] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8e66a6] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8e66a6] | `OpenTheory.Generative.ModArithPredictiveDynamics.wd_three_regime_phase_diagram` | `none` | **sealed** `Exact 3-regime signal-margin window on …` (L=1, U=2) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8e66a6] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [302332] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [302332] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | inherited (1 from 638e66a6) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [302332] | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [302332] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [d73c5e] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [d73c5e] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1); inherited (1 from 638e66a6) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [d73c5e] | `OpenTheory.Generative.ModArithPredictiveDynamics.lr_phase_diagram` | `none` | **sealed** `Exact 0-gap boundary eta_crit = 2 / (al…` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [d73c5e] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [6b205b] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [6b205b] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1); inherited (2 from 638e66a6, 8fd73c5e) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [6b205b] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [15f538] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [15f538] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | inherited (2 from 638e66a6, 8fd73c5e) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [15f538] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [bf303b] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [bf303b] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1); inherited (2 from 638e66a6, 8fd73c5e) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [bf303b] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [c8f7ba] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [c8f7ba] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | inherited (1 from 638e66a6) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [c8f7ba] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [3509a2] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [3509a2] | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | direct (1); inherited (1 from 638e66a6) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [3509a2] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsFiniteMeasure P | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsFiniteMeasure P | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ MeasureTheory.IsFiniteMeasure P | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (k : Fin r), 0 < st₀.a k ∧ ∀ (k : Fin r), st… [ba970a] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (k : Fin r), 0 < st₀.a k ∧ ∀ (k : Fin r), st… [ba970a] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (k : Fin r), 0 < st₀.a k ∧ ∀ (k : Fin r), st… [ba970a] | `deriv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [db2738] | `OpenTheory.Generative.CoupledStabilityAndRobustness.quadLogitsVec` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [db2738] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [db2738] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [fbb7c3] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [fbb7c3] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [fbb7c3] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin n), ∑ c : ZMod p, (S i).2 c ^ 2 ≤ 1… [4bcd97] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin n), ∑ c : ZMod p, (S i).2 c ^ 2 ≤ 1… [4bcd97] | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (i : Fin n), ∑ c : ZMod p, (S i).2 c ^ 2 ≤ 1… [4bcd97] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ 2 ≤ p | `OpenTheory.Generative.CoupledStabilityAndRobustness.fourier_circuit_robustness_bracket_task1` | `none` | `open-gap` (L=1, U=2) | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ 2 ≤ p | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1); inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ 2 ≤ p | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ q < p… [de48e7] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (2 from 2582ffd0, a20e8a1d) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ q < p… [de48e7] | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ q < p… [de48e7] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ 2 ≤ p ∧ H ≤ M | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1); inherited (2 from 2582ffd0, a20e8a1d) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ 2 ≤ p ∧ H ≤ M | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ β < 1 ∧ η * (1 + wd) < 1 ∧ 0 < ε ∧ Real.log 2… [ad2029] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ β < 1 ∧ η * (1 + wd) < 1 ∧ 0 < ε ∧ Real.log 2… [ad2029] | `OpenTheory.Generative.ModArithDynamics.fourierSymProj` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ β < 1 ∧ η * (1 + wd) < 1 ∧ 0 < ε ∧ Real.log 2… [ad2029] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [833c1b] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [833c1b] | `OpenTheory.Generative.ModArithPredictiveDynamics.empRidgeLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [833c1b] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [c859b7] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [c859b7] | `OpenTheory.Generative.ModArithPredictiveDynamics.empRidgeLoss` | inherited (1 from ed833c1b) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [c859b7] | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ↳ ∀ (c : Y) (j : J), OpenTheory.Generative.ModAr… [c859b7] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [b96b44] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [b96b44] | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | inherited (1 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_coupled_stability_robustness` | ↳ ∀ (θ : Θ) (z : Z), 0 ≤ loss θ z ∧ loss θ z ≤ B… [b96b44] | `StatLean.StatisticalLearning.empRisk` | inherited (2 from 2582ffd0) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `Continuous` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `Insert.insert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Grammar.Arch.numParams` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ n | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ n | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ n | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ n | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ n | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ n | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 1 ≤ n | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 1 ≤ n | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 1 ≤ n | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 1 ≤ n | `OpenTheory.Generative.CostVector.params` | inherited (2 from 7294ed4c, f9bc20d7) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 1 ≤ n | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 1 ≤ n | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 1 ≤ n | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 1 ≤ n | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 1 ≤ n | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `OpenTheory.Generative.CostVector.params` | inherited (2 from 7294ed4c, f9bc20d7) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec` | `none` | **sealed** `Doubly-exponential parameter separation…` (L=3, U=4) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | inherited (2 from ba4ae907) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ ↳ spec.IsSignTree ∧ 0 < ε ∧ 40 * ↑D * 2 ^ D * Re… [4d058e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ Continuous g ∧ OpenTheory.Generative.DepthSepa… [5ea1ea] | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ Continuous g ∧ OpenTheory.Generative.DepthSepa… [5ea1ea] | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ Continuous g ∧ OpenTheory.Generative.DepthSepa… [5ea1ea] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 7294ed4c) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ Continuous g ∧ OpenTheory.Generative.DepthSepa… [5ea1ea] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ Continuous g ∧ OpenTheory.Generative.DepthSepa… [5ea1ea] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ Continuous g ∧ OpenTheory.Generative.DepthSepa… [5ea1ea] | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ Continuous g ∧ OpenTheory.Generative.DepthSepa… [5ea1ea] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ Continuous g ∧ OpenTheory.Generative.DepthSepa… [5ea1ea] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2) | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2) | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2) | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ m + 1 ≤ 2 ^ (D - 2) | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ m + 1 ≤ 2 ^ (D - 2) | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ m + 1 ≤ 2 ^ (D - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ m + 1 ≤ 2 ^ (D - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassRate` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ m + 1 ≤ 2 ^ (D - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ m + 1 ≤ 2 ^ (D - 2) | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | `none` | **sealed** `Exponential depth separation: O(D) para…` (L=3, U=2) | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ m + 1 ≤ 2 ^ (D - 2) | `OpenTheory.Grammar.Arch.numParams` | direct (1); inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ 2 ≤ p ∧ m + 1 ≤ 2 ^ (D - 2) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [d94f71] | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [d94f71] | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [d94f71] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [d94f71] | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [d94f71] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [d94f71] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ OpenTheory.Generative.DepthSeparationAndHierar… [d94f71] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ spec.IsSignTree | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ spec.IsSignTree | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ spec.IsSignTree | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ spec.IsSignTree | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ spec.IsSignTree | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ spec.IsSignTree | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ spec.IsSignTree | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 8 * (2 ^ D) ^ 2 * Real.log (… [7d94f5] | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 8 * (2 ^ D) ^ 2 * Real.log (… [7d94f5] | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 8 * (2 ^ D) ^ 2 * Real.log (… [7d94f5] | `OpenTheory.Generative.CostVector.params` | inherited (1 from f9bc20d7) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 8 * (2 ^ D) ^ 2 * Real.log (… [7d94f5] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | direct (1); inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 8 * (2 ^ D) ^ 2 * Real.log (… [7d94f5] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 8 * (2 ^ D) ^ 2 * Real.log (… [7d94f5] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ 8 * (2 ^ D) ^ 2 * Real.log (… [7d94f5] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ OpenTheory.Generative.DepthS… [261f90] | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ OpenTheory.Generative.DepthS… [261f90] | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ OpenTheory.Generative.DepthS… [261f90] | `OpenTheory.Generative.CostVector.params` | inherited (1 from f9bc20d7) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ OpenTheory.Generative.DepthS… [261f90] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ OpenTheory.Generative.DepthS… [261f90] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ OpenTheory.Generative.DepthS… [261f90] | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ OpenTheory.Generative.DepthS… [261f90] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ OpenTheory.Generative.DepthS… [261f90] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ ∀ (h : ℕ) (hh : h < D) (j :… [447552] | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ ∀ (h : ℕ) (hh : h < D) (j :… [447552] | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ ∀ (h : ℕ) (hh : h < D) (j :… [447552] | `OpenTheory.Generative.CostVector.params` | inherited (1 from f9bc20d7) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ ∀ (h : ℕ) (hh : h < D) (j :… [447552] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ ∀ (h : ℕ) (hh : h < D) (j :… [447552] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ ∀ (h : ℕ) (hh : h < D) (j :… [447552] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ ∀ (h : ℕ) (hh : h < D) (j :… [447552] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ↳ spec.IsSignTree ∧ ∀ (h : ℕ) (hh : h < D) (j :… [447552] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ ℓ < D, (OpenTheory.l2Norm… [1a5114] | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ ℓ < D, (OpenTheory.l2Norm… [1a5114] | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ ℓ < D, (OpenTheory.l2Norm… [1a5114] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ ℓ < D, (OpenTheory.l2Norm… [1a5114] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ ℓ < D, (OpenTheory.l2Norm… [1a5114] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ ℓ < D, (OpenTheory.l2Norm… [1a5114] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ ℓ < D, (OpenTheory.l2Norm… [1a5114] | `OpenTheory.l2Norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ j < D, ∀ (u v : H j), dis… [b7308d] | `Continuous` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ j < D, ∀ (u v : H j), dis… [b7308d] | `Insert.insert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ j < D, ∀ (u v : H j), dis… [b7308d] | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ j < D, ∀ (u v : H j), dis… [b7308d] | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ j < D, ∀ (u v : H j), dis… [b7308d] | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ j < D, ∀ (u v : H j), dis… [b7308d] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_depth_hierarchy` | ↳ ∀ j < D, 0 ≤ L j ∧ ∀ j < D, ∀ (u v : H j), dis… [b7308d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | inherited (1 from 142f11b1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `Nat.factorial` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ⊤ (empty assumptions) | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRFailureProb` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 4 ≤ p | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 4 ≤ p | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 4 ≤ p | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [083513] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [083513] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [083513] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [c6e1ed] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [c6e1ed] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [c6e1ed] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∃ f ∈ OpenTheory.Assumptions.Instances.FoldedM… [474971] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∃ f ∈ OpenTheory.Assumptions.Instances.FoldedM… [474971] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∃ f ∈ OpenTheory.Assumptions.Instances.FoldedM… [474971] | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [67f7c1] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [67f7c1] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [67f7c1] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ h ≠ OpenTheory.Assumptions.Instances.Relabelle… [14c7a6] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ h ≠ OpenTheory.Assumptions.Instances.Relabelle… [14c7a6] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ h ≠ OpenTheory.Assumptions.Instances.Relabelle… [14c7a6] | `StatLean.StatisticalLearning.bestRisk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ h ≠ OpenTheory.Assumptions.Instances.Relabelle… [14c7a6] | `StatLean.StatisticalLearning.risk` | inherited (1 from 9b67f7c1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ h ≠ OpenTheory.Assumptions.Instances.Relabelle… [123082] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ h ≠ OpenTheory.Assumptions.Instances.Relabelle… [123082] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ h ≠ OpenTheory.Assumptions.Instances.Relabelle… [123082] | `StatLean.StatisticalLearning.bestRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ h ≠ OpenTheory.Assumptions.Instances.Relabelle… [123082] | `StatLean.StatisticalLearning.risk` | inherited (1 from 9b67f7c1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod p), er… [107282] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod p), er… [107282] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod p), er… [107282] | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod p), er… [107282] | `OpenTheory.Generative.Task2TightAndNoise.task1_symLabelNoise_erm_pac_bound` | `none` | `open-gap` (L=2, U=2) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod p), er… [107282] | `StatLean.StatisticalLearning.risk` | inherited (1 from 9b67f7c1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [81e3ed] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [81e3ed] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [81e3ed] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [81e3ed] | `StatLean.StatisticalLearning.risk` | inherited (1 from 9b67f7c1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [5fe40a] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [5fe40a] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [5fe40a] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [818ecb] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [818ecb] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [818ecb] | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [818ecb] | `StatLean.StatisticalLearning.risk` | inherited (1 from a75fe40a) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [3986c4] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [3986c4] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [3986c4] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ OpenTheory.Generative.GuardedSymmetricLabelNoi… [3986c4] | `StatLean.StatisticalLearning.risk` | inherited (1 from a75fe40a) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 2 ≤ p | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 2 ≤ p | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModMatrix` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ δ ≤ 1 | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ δ ≤ 1 | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ δ ≤ 1 | `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_unbounded_ratio` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ δ ≤ 1 | `OpenTheory.Generative.ModArithArchitectures.foldModMatrix` | inherited (1 from a995086f) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [b41845] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [b41845] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from bfc6e1ed) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [b41845] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [b41845] | `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_unbounded_ratio` | inherited (1 from aa7afb71) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ↳ OpenTheory.Generative.ExpandedAssumptionsTheor… [b41845] | `OpenTheory.Generative.ModArithArchitectures.foldModMatrix` | inherited (1 from a995086f) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [9c714e] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [9c714e] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | direct (1); inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [85ff1b] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [85ff1b] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [85ff1b] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRMinimaxErr` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [cd06fd] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [cd06fd] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [cd06fd] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1ScaleContext` | `none` | **sealed** `Theta(p log p) asymptotic Filter.Tendst…` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [cd06fd] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRFailureProb` | inherited (1 from 16d9e602) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [cd06fd] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRMinimaxErr` | inherited (1 from 9d85ff1b) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ᶠ (p : ℕ) in Filter.atTop, ↑(n_sub p) ≤ ↑p /… [cd06fd] | `OpenTheory.Generative.ScaleContext.limitFilter` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 17 ≤ p ∧ Nat.Prime p ∧ 0 < ε ∧ q < p ∧ ↑n ≤ ↑p… [36b48c] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 17 ≤ p ∧ Nat.Prime p ∧ 0 < ε ∧ q < p ∧ ↑n ≤ ↑p… [36b48c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ 17 ≤ p ∧ Nat.Prime p ∧ 0 < ε ∧ q < p ∧ ↑n ≤ ↑p… [36b48c] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [99c096] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [99c096] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [99c096] | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [99c096] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), (∀… [99c096] | `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_sample_separation` | `none` | `open-gap` (L=2, U=2) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∃ f ∈ OpenTheory.Assumptions.Instances.Relabel… [06fc74] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∃ f ∈ OpenTheory.Assumptions.Instances.Relabel… [06fc74] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∃ f ∈ OpenTheory.Assumptions.Instances.Relabel… [06fc74] | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∃ f ∈ OpenTheory.Assumptions.Instances.Relabel… [06fc74] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1_online_adversarial_mistake_bound` | `none` | `open-gap` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [d9e602] | `Nat.factorial` | inherited (1 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [d9e602] | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | inherited (2 from eb1e5ff1) | — | — | `bridge-open` (samples) |
| `ctx_expanded_assumptions` | ↳ ∀ᶠ (p : ℕ) in Filter.atTop, 8 * ↑p * Real.log… [d9e602] | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRFailureProb` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `HasDerivAt` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `Nat.decLe` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Task.Junta` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ⊤ (empty assumptions) | `OpenTheory.TwoLayerNet.forward` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [66a01c] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1); inherited (1 from e966a01c) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ ∀ (j : Fin d), MeasureTheory.Integrable (fun (… [04f5e8] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [17f31a] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `Nat.choose` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ H ≤ M | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `Nat.choose` | direct (1); inherited (1 from 95ecc708) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ H ≤ M ∧ 1 ≤ n | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin 49), (OpenTheory.Generative.SparseP… [5a1f42] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `OpenTheory.TwoLayerNet.W₁` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < n | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | direct (1); inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.Generative.ContinuousFeatureLearning.mup_one_step_continuous_alignment_prob` | `none` | **sealed** `O(d / (n * eps)) continuous w*-blind μP…` (L=3, U=3) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | inherited (2 from e966a01c, f904f5e8) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD` | `open-frontier` | `open` | 1 open (Open Frontier 7 (Rung 2B): unrestricted j…) | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.TwoLayerNet.W₁` | inherited (1 from 93a28c59) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ ∀ (j : Fin d), MeasureTheo… [a15877] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `OpenTheory.FeatureStep.preactivation` | direct (1); inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `OpenTheory.TwoLayerNet.W₁` | inherited (1 from 93a28c59) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ↳ deriv act.σ 0 = α ∧ act.σ 0 = 0 ∧ 0 < ↑m ∧ 0 < n | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `OpenTheory.Generative.SparseParityFeatureLearning.learnedW1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [cee5b4] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ 1 - ε ≤ OpenTheory.Generative.ContinuousFeatur… [9a6090] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.alignment H₀ P_tgt < OpenTheory.ali… [6e8c5f] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ OpenTheory.IsOrthoProjector P_tgt ∧ 0 < n ∧ P_… [49f283] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `OpenTheory.Generative.SparseParityFeatureLearning.rawOneStepW1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ j ∉ S, (OpenTheory.Generative.SparseParityFe… [92974d] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ p.totalDegree < S.card | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity` | `open-frontier` | `open` | 1 open (Open Frontier 6 (Rung 2A): unrestricted j…) | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | `none` | **sealed** `Exponential separation: poly(k, log d) …` (L=3, U=2) | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (x : Fin d → ZMod 2), \|OpenTheory.Generativ… [f9b63f] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (i j k : Fin d), MeasureTheory.Integrable (f… [8848ab] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ u ∈ U, (K u).totalDegree < S.card | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ (OpenTheory.Generative.ContinuousFeatureLearni… [58b3f7] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `OpenTheory.FeatureStep.preactivation` | direct (1); inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (k : Fin n), \|deriv net.act.σ (OpenTheory.F… [c747a7] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `HasDerivAt` | inherited (3 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `Nat.decLe` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `OpenTheory.Assumptions.Task.Junta` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `OpenTheory.FeatureStep.preactivation` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | direct (1); inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_feature_learning` | ↳ ∀ (t : Fin Q), (OpenTheory.Generative.SparsePa… [22ae62] | `OpenTheory.TwoLayerNet.forward` | inherited (1 from 6d921d78) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `Dvd.dvd` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `Finset.filter` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `Nat.Prime` | direct (5) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.CostVector.params` | `none` | **sealed** `Exact factor-p parameter savings (p*q v…` (L=2, U=3) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | direct (4) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ⊤ (empty assumptions) | `OpenTheory.Generative.WellPosedSetting` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ m ∧ 1 ≤ n | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ m ∧ 1 ≤ n | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ m ∧ 1 ≤ n | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | direct (1); inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 144 * q < p ∧ Nat.Prime p ∧ 0 < ε ∧ 48 * ↑p *… [4e66f7] | `Set.Ioo` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | `OpenTheory.Generative.ModArithDynamics.foldedGDTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [9acc7d] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Nat.Prime p ∧ 16 * q ≤ p ∧ ↑n ≤ ↑p * ↑p / (16… [981ca4] | `OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_Task2_TightWorExactRecoveryUpper` | `open-frontier` | `open` | 1 open (Open Frontier 5: matching O((p² / q) log(…) | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Assumptions.Task.IsAddHom` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ q < p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `Dvd.dvd` | direct (1); inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | direct (1) | **sealed** `Exact \|Stab\| = 2 < p - 1, \|H_{p,q}\|…` (L=1, U=2) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Task.IsAddHom` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Generative.FoldedModAdd.folded_iid_uniform_bound` | `none` | `open-gap` (L=2, U=1) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [7c0f7c] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (d : Fin n → (ZMod p × ZMod p) × ZMod q), Op… [d29a6f] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedPermEquiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Instances.FoldedMod… [c33099] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [d6fab0] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 64 * ↑q * Real.log (4 * ↑p / δ) + 1 ≤ ↑p ∧ Nat… [d91044] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [77d16a] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [74701e] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 97adf71e) | `open-gap` (L=3, U=1) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [fb4724] | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task2_DeepNonlinearCompositionalGrokking` | `open-frontier` | `open` | 1 open (Open Frontier 2: unrestricted arbitrary-d…) | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | direct (1); inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Generative.GuardedContaminated` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_sharp_theta_q_div_psq_bracket` | `none` | **sealed** `Theta(q / p^2) exact same-observable ex…` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ x ∈ OpenTheory.Generative.FoldedModAdd.input… [e632c1] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Generative.GuardedContaminated` | direct (1); inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ε ≤ 1 ∧ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ENNReal.… [b6a66c] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Generative.GuardedContaminated` | direct (1); inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ENNReal.ofReal (4 * ↑q / (↑p * ↑p)) ≤ ε ∧ ε ≤… [66f21c] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound` | `none` | `lower-only` (L=3) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 5 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p * ↑p / (8 * ↑q) | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `Nat.descFactorial` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | inherited (1 from f7eddaf9) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [c3d294] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ ¬q ∣ p ∧ q < p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | `OpenTheory.Generative.ModArithDynamics.fourierTask2Readout` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p), (0… [ab08c7] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ¬q ∣ p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ n ≤ p * p ∧ 1 ≤ n | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ n ≤ p * p ∧ 1 ≤ n | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ n ≤ p * p ∧ 1 ≤ n | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ n ≤ p * p ∧ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ n ≤ p * p ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ n ≤ p * p ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ n ≤ p * p ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ n ≤ p * p ∧ 1 ≤ n | `OpenTheory.Generative.WellPosedSetting` | direct (1); inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ 2 ≤ p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 1 ≤ n | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `TorchLean.Tensor.getScalar` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 5 ≤ p | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 5 ≤ p | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 5 ≤ p | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ 5 ≤ p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 17 ≤ p | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 17 ≤ p | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 17 ≤ p | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ (π_in : Equiv.Perm (ZMod p)), OpenTheory.Ass… [a2f55f] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 97adf71e) | `open-gap` (L=3, U=1) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [a8c529] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Specs.Generative.ModArithMaster.Task2PredictiveCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [afc4fd] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung1DiscreteGroupCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `Nat.factorial` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ ∀ h ∈ OpenTheory.Assumptions.Instances.FoldedM… [798bde] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `Dvd.dvd` | inherited (2 from 19db8a36, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | inherited (1 from 173f2af1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1); inherited (2 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from 081242d8) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | inherited (2 from 928cc458, 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Assumptions.Task.IsAddHom` | inherited (1 from 97adf71e) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 928cc458) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | inherited (1 from 647800d0) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 957f7e9b) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound` | `none` | `lower-only` (L=5) | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ Nat.Prime p ∧ q < p ∧ ↑n ≤ ↑p / 8 * Real.log ↑p | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | `Dvd.dvd` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | `Finset.filter` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | `Nat.Prime` | inherited (5 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (4 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_folded_modadd` | ↳ ∀ (y : ZMod q) (s : ZMod p), \|M₀ y s - OpenTh… [6c958f] | `OpenTheory.Generative.WellPosedSetting` | inherited (1 from 19db8a36) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ CostLeYZ(g, B₂) | `pred:CostLeXZ` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ CostLeYZ(g, B₂) ∧ CostLeXY(f, B₁) | `pred:CostLeXZ` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_full` | ↳ ProbLeX(E₂, δ₂) | `pred:ProbLeX` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ProbLeX(E₁, δ₁) ∧ ProbLeX(E₂, δ₂) | `pred:ProbLeX` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ContinuousXZ(compXYZ(g, f)) | `pred:MeasurableXZ` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `pred:ContinuousXZ` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `pred:MeasurableXZ` | inherited (1 from b73595e4) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:ContinuousXY` | inherited (1 from 73adb929) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:ContinuousXZ` | inherited (1 from 3a1a06ee) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:LipschitzXZ` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:MeasurableXY` | inherited (1 from a6404188) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) | `pred:MeasurableXZ` | inherited (1 from b73595e4) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ContinuousYZ(g) ∧ ContinuousXY(f) | `pred:ContinuousXZ` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ContinuousYZ(g) ∧ ContinuousXY(f) | `pred:MeasurableXY` | inherited (1 from a6404188) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ContinuousYZ(g) ∧ ContinuousXY(f) | `pred:MeasurableXZ` | inherited (1 from b73595e4) | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ MeasurableXY(f) | `pred:ContinuousXY` | `open-frontier` | `open` | 1 open (ContinuousXY(f)) | `bridge-open` (samples) |
| `ctx_full` | ↳ ↳ ContinuousXY(f) | `pred:LipschitzXY` | `false-floor` | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ContinuousXY(f) | `pred:MeasurableXY` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:ContinuousXY` | direct (1) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:CostLeXY` | `open-frontier` | `open` | 1 open (CostLeXY(f, B₁)) | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:LipschitzXZ` | `false-floor` | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ ↳ ↳ LipschitzXY(L₁, f) | `pred:MeasurableXY` | inherited (1 from a6404188) | — | — | `black-box-testable` (queries), `provably-untestable` (samples) |
| `ctx_full` | ↳ CostLeXY(f, B₁) | `pred:CostLeXZ` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ LipschitzYZ(L₂, g) | `pred:LipschitzXZ` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_full` | ↳ ProbLeX(E₁, δ₁) | `pred:ProbLeX` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [393f5a] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | direct (1); inherited (1 from cbae4746) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [393f5a] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [393f5a] | `OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk` | `none` | **sealed** `Exact factor-K worst-vs-average ratio (…` (L=1, U=2) | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [393f5a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [393f5a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure Q | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ InformationTheory.klDi… [fe76ee] | `InformationTheory.klDiv` | direct (1); inherited (1 from 3ff46cba) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ InformationTheory.klDi… [fe76ee] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ InformationTheory.klDi… [fe76ee] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ InformationTheory.klDi… [fe76ee] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ InformationTheory.klDi… [fe76ee] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ ctx.toMetric.toMeas.ge… [3b453a] | `InformationTheory.klDiv` | inherited (1 from 3ff46cba) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ ctx.toMetric.toMeas.ge… [3b453a] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ ctx.toMetric.toMeas.ge… [3b453a] | `OpenTheory.Generative.GenerativeModelingTheory.reverseChain_tvDist_le_sqrt_sum` | `none` | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ ctx.toMetric.toMeas.ge… [3b453a] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ ctx.toMetric.toMeas.ge… [3b453a] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ ctx.toMetric.toMeas.ge… [3b453a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ∀ t < T, 0 ≤ ε_step t ∧ ctx.toMetric.toMeas.ge… [3b453a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith L g ∧ Measurable f ∧ MeasureTheo… [1e4c95] | `InformationTheory.klDiv` | inherited (1 from 3ff46cba) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith L g ∧ Measurable f ∧ MeasureTheo… [1e4c95] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith L g ∧ Measurable f ∧ MeasureTheo… [1e4c95] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith L g ∧ Measurable f ∧ MeasureTheo… [1e4c95] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith L g ∧ Measurable f ∧ MeasureTheo… [1e4c95] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ LipschitzWith L g ∧ Measurable f ∧ MeasureTheo… [1e4c95] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ LipschitzWith L g ∧ ∀ (z : Z), edist (g₁ z) (g… [da3317] | `InformationTheory.klDiv` | inherited (1 from 3ff46cba) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ LipschitzWith L g ∧ ∀ (z : Z), edist (g₁ z) (g… [da3317] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ LipschitzWith L g ∧ ∀ (z : Z), edist (g₁ z) (g… [da3317] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ LipschitzWith L g ∧ ∀ (z : Z), edist (g₁ z) (g… [da3317] | `OpenTheory.Probability.wasserstein1` | direct (1); inherited (1 from fd1e4c95) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ LipschitzWith L g ∧ ∀ (z : Z), edist (g₁ z) (g… [da3317] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ LipschitzWith L g ∧ ∀ (z : Z), edist (g₁ z) (g… [da3317] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ctx.toMeas.dataLaw = MeasureTheory.Measure.map… [3c9450] | `InformationTheory.klDiv` | inherited (1 from 3ff46cba) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ctx.toMeas.dataLaw = MeasureTheory.Measure.map… [3c9450] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ctx.toMeas.dataLaw = MeasureTheory.Measure.map… [3c9450] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ctx.toMeas.dataLaw = MeasureTheory.Measure.map… [3c9450] | `OpenTheory.Probability.wasserstein1` | direct (1); inherited (2 from 3dda3317, fd1e4c95) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ctx.toMeas.dataLaw = MeasureTheory.Measure.map… [3c9450] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ ↳ ↳ ctx.toMeas.dataLaw = MeasureTheory.Measure.map… [3c9450] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [7144bd] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [7144bd] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [7144bd] | `OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [7144bd] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ θ ∈ 𝓗, Measurable (OpenTheory.Generative.Gen… [7144bd] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `provably-untestable` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x : X) (z : Z), 0 < OpenTheory.Generative.G… [ff8435] | `OpenTheory.Generative.GenerativeModelingTheory.discreteExpectedLogLik` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x : X) (z : Z), 0 < OpenTheory.Generative.G… [ff8435] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x : X) (z : Z), 0 < OpenTheory.Generative.G… [ff8435] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x : X) (z : Z), 0 < OpenTheory.Generative.G… [ff8435] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x : X) (z : Z), 0 < OpenTheory.Generative.G… [ff8435] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 2 ≤ p | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 2 ≤ p | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 2 ≤ p | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 2 ≤ p | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 2 ≤ p | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsFiniteMeasure ctx.latentPrior… [9fe39d] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsFiniteMeasure ctx.latentPrior… [9fe39d] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsFiniteMeasure ctx.latentPrior… [9fe39d] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsFiniteMeasure ctx.latentPrior… [9fe39d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ MeasureTheory.IsFiniteMeasure ctx.latentPrior… [9fe39d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen θ).compProd posterior = OpenT… [fd9581] | `InformationTheory.klDiv` | direct (1); inherited (1 from 029fe39d) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen θ).compProd posterior = OpenT… [fd9581] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen θ).compProd posterior = OpenT… [fd9581] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen θ).compProd posterior = OpenT… [fd9581] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ↳ (ctx.marginalGen θ).compProd posterior = OpenT… [fd9581] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x y : X), edist x y ≤ D ∧ InformationTheory… [5ff90a] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x y : X), edist x y ≤ D ∧ InformationTheory… [5ff90a] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x y : X), edist x y ≤ D ∧ InformationTheory… [5ff90a] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x y : X), edist x y ≤ D ∧ InformationTheory… [5ff90a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ ∀ (x y : X), edist x y ≤ D ∧ InformationTheory… [5ff90a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [19dda6] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [19dda6] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [19dda6] | `OpenTheory.Probability.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [19dda6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv ctx.dataLaw (ctx.genLa… [19dda6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e7e4df] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e7e4df] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e7e4df] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e7e4df] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e7e4df] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [a83611] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [a83611] | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [a83611] | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [a83611] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_generative_dro` | ↳ InformationTheory.klDiv (OpenTheory.Generative… [a83611] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | inherited (1 from cbae4746) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | MeasureTheory.IsFiniteMeasure s.population | `MeasureTheory.tvDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s.population ∧ M… [f97f68] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s.population ∧ M… [f97f68] | `MeasureTheory.tvDist` | inherited (1 from 5530e4c0) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s.population ∧ P… [4956dc] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ MeasureTheory.IsFiniteMeasure s.population ∧ P… [4956dc] | `MeasureTheory.tvDist` | inherited (1 from 5530e4c0) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure Q | `MeasureTheory.IsFiniteMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Probability.IsCoupling` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Probability.tvDist` | direct (1) | `open-gap` (L=2, U=3) | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ LipschitzWith L f ∧ OpenTheory.Probability.was… [da9d1a] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 29a2aad1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ LipschitzWith L f ∧ OpenTheory.Probability.was… [da9d1a] | `OpenTheory.Probability.IsCoupling` | inherited (1 from 29a2aad1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ LipschitzWith L f ∧ OpenTheory.Probability.was… [da9d1a] | `OpenTheory.Probability.tvDist` | inherited (1 from 29a2aad1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ LipschitzWith L f ∧ OpenTheory.Probability.was… [da9d1a] | `OpenTheory.Probability.wasserstein1` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ∀ (θ : Θ), Δ ≤ L₁ θ + L₂ θ ∧ Measurable fun (ω… [8b04c1] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 29a2aad1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ∀ (θ : Θ), Δ ≤ L₁ θ + L₂ θ ∧ Measurable fun (ω… [8b04c1] | `OpenTheory.Probability.IsCoupling` | inherited (1 from 29a2aad1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ∀ (θ : Θ), Δ ≤ L₁ θ + L₂ θ ∧ Measurable fun (ω… [8b04c1] | `OpenTheory.Probability.tvDist` | direct (1); inherited (1 from 29a2aad1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ InformationTheory.klDiv μ ν ≠ ⊤ ∧ ∀ (θ : Θ), Δ… [a41e62] | `InformationTheory.klDiv` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ InformationTheory.klDiv μ ν ≠ ⊤ ∧ ∀ (θ : Θ), Δ… [a41e62] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from 29a2aad1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ InformationTheory.klDiv μ ν ≠ ⊤ ∧ ∀ (θ : Θ), Δ… [a41e62] | `OpenTheory.Probability.IsCoupling` | inherited (1 from 29a2aad1) | — | — | `bridge-open` (samples) |
| `ctx_info_theory` | ↳ ↳ InformationTheory.klDiv μ ν ≠ ⊤ ∧ ∀ (θ : Θ), Δ… [a41e62] | `OpenTheory.Probability.tvDist` | inherited (2 from 29a2aad1, d28b04c1) | — | — | `bridge-open` (samples) |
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
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `Measurable` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.samplin… [1f4051] | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `Measurable` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | direct (2); inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPiecewiseAffine g | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `Measurable` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `OpenTheory.Exact.InBox` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.OnRegion.certify g r θ b c = true | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `Measurable` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.dataLaw | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `Measurable` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.initMem | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `Measurable` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ∀ (i : ι), ProbabilityTheory.IsMarkovKernel (c… [768a53] | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `Measurable` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ctx.latentPrior | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `Measurable` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `OpenTheory.Assumptions.Sampling.IID` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure ρ | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `Measurable` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Generative.seqRollout_canonical` | `none` | `upper-only` (U=8) | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure S | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `Measurable` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `MeasureTheory.IsProbabilityMeasure` | direct (1); inherited (1 from d67b6a70) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from d67b6a70) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedContaminated ρ Q ε S | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `Measurable` | inherited (2 from 801698c7, b560c89d) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `MeasureTheory.IsProbabilityMeasure` | direct (1); inherited (1 from d67b6a70) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from d67b6a70) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ↳ OpenTheory.Generative.GuardedWithoutReplacemen… [8eef72] | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `Measurable` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `MeasureTheory.IsProbabilityMeasure` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ ProbabilityTheory.IsMarkovKernel κ | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `Measurable` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ MeasureTheory.IsProbabilityMeasure Q | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `Measurable` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `Optim.Step.parameters` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ u.optimizerState.weightDecay = 0 | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `Measurable` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ b₁ = 0 | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `Measurable` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `OpenTheory.Exact.Net.eval` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `OpenTheory.Generative.PairedContext.left` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `OpenTheory.Generative.SaddleContext.maximinVal` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `OpenTheory.Grammar.Arch.numParams` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | inherited (5 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | direct (1); inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `OpenTheory.Sound` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `Optim.Step.parameters` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
| `ctx_l3_contexts` | ↳ OpenTheory.Grammar.Properties.IsPositivelyHomogeneous g | `TorchLean.Tensor.getScalar` | inherited (1 from 801698c7) | — | — | `bridge-open` (samples) |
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
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), ∑ j : Fin m, U c j * h (a,… [5cff74] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [eb705a] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (2 from 78732d47, ddeb705a) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [ca166c] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Generative.ModArithDynamics.spectralMomentumTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (x : X) (y : Y), T x y = OpenTheory.Generati… [8237bb] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Generative.GuardedContaminated` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 4 ≤ p ∧ ε ≤ 1 ∧ ENNReal.ofReal (6 / ↑p) ≤ ε | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 3 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [2fcb1a] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Generative.ModArithDynamics.fourierTask1Readout` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p), (0… [6063da] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 1 ≤ n | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.depthLTransformerLogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 * p ≤ m ∧ 1 ≤ n | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithArchitectures.deepReLULogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithArchitectures.depthLTransformerLogits` | inherited (1 from 8ca62f34) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 2 * p ≤ m | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ 2 ≤ p | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Generative.ModArithDynamics.quadL2NormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ α ≠ 0 | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 5 ≤ p | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 78732d47) | **sealed** `Theta(p log p)` (L=2, U=2) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [32756f] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 78732d47) | **sealed** `Theta(p log p)` (L=2, U=1) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ ↑n ≤ ↑p / 12 * Real.log ↑(p - 1) | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ ∀ (π : Equiv.Perm (ZMod p)), OpenTheory.Assump… [a119eb] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [6f9faf] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 78732d47) | **sealed** `Theta((p / c) log p) with c = 0 blind-s…` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedSelectionBiased (… [cbc50e] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | direct (1) | **sealed** `Theta(log(1 / a_0) / eta)` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ η ≤ 1 / 2 ∧ ε < 1 / 2 ∧ 0 < ε ∧ K₀ < K… [f07a4b] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | inherited (1 from 1ef07a4b) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Specs.Generative.ModArithMaster.Task1PredictiveCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ ε < 1… [511b60] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ Nat.Prime p | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 78732d47) | **sealed** `Theta(p log p)` (L=4, U=1) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 2 ≤ p ∧ 0 < ε ∧ 8 * ↑p * Real.log (4 * ↑p / δ)… [501a07] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (2 from 28501a07, 78732d47) | **sealed** `Theta(p log p)` (L=2, U=3) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_DeepNonlinearAdamWGrokking` | `open-frontier` | `open` | 1 open (Open Frontier 1: unrestricted arbitrary-d…) | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [810a57] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (3 from 28501a07, 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [05862e] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Generative.RelabelledModAddSampling.iidDatasetLaw` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ 1 ≤ OpenTheory.Generative.FiniteWithoutReplace… [b24097] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [0145f7] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 78732d47) | **sealed** `Theta(1 / p) breakdown threshold` (L=1, U=1) | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (2 from 78732d47, a23d2eb4) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ ↳ ↳ OpenTheory.Generative.GuardedContaminated (Ope… [172f2d] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ OpenTheory.Assumptions.Sampling.WithoutReplace… [982c17] | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | inherited (1 from 4372da35) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ 2 * 3 ^ 14 ≤ p | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.RelabelledModAddNeural.adamWTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ OpenTheory.Generative.RelabelledModAddNeural.P… [c19fbb] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Generative.ModArithDynamics.VecAdamState.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [850e60] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Generative.ModArithDynamics.VecAdamState.params` | direct (1); inherited (1 from 51850e60) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ↳ st₀.v2 j = 0 ∧ ∀ (t : ℕ) (w : J → ℝ), grad t w… [e4df0d] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (b : ZMod p), b ≠ π₁ 0 → OpenTheory.Assumpti… [9eccf8] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Generative.ModArithDynamics.TwoLayerFactorState.a` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ st₀.a j = st₀.b j ∧ 0 < st₀.a j ∧ st₀.a j ^ 2… [db2449] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Generative.ModArithDynamics.TwoLayerFactorState.a` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (k : Fin p), a_min ≤ st₀.a k ∧ ∀ (k : Fin p)… [47924c] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `Continuous` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `Nat.Prime` | inherited (5 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `NeZero` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Assumptions.Task.GroupLaw` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Generative.GuardedContaminated` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | direct (1); inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Generative.RelabelledModAddNeural.logits` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_relabelled_modadd` | ↳ ∀ (a b c : ZMod p), OpenTheory.Generative.ModA… [27673e] | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | inherited (1 from 78732d47) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `HasDerivAt` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.CostVector.params` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Generative.ScaleContext.limitFilter` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLScaleBase.σ₂` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | **sealed** `Exact Bayes-optimal ICL MSE d*(d + kapp…` (L=2, U=4) | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (N : ℕ), 1 ≤ N → Real.log (↑B.d * ↑N) / (4 *… [584fb2] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (M : ℕ) (p : OpenTheory.Generative.SequenceA… [ade742] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < ε ∧ 1 ≤ n | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < ε ∧ 1 ≤ n | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < ε ∧ 1 ≤ n | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < ε ∧ 1 ≤ n | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < ε ∧ 1 ≤ n | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < ε ∧ 1 ≤ n | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < ε ∧ 1 ≤ n | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < ε ∧ 1 ≤ n | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 < ε ∧ 1 ≤ n | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | inherited (1 from 1d106e73) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 ∧ 0 < ε ∧ 1 ≤ n… [0d2998] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ p | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ p | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ p | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ p | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ p | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ p | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ p | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ p | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 ≤ p | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | inherited (1 from e95f53e8) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [ce4903] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | inherited (1 from e95f53e8) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [4ff70d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ δ | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ δ | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ δ | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ δ | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ δ | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ δ | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ δ | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ δ | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 0 ≤ δ | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `Norm.norm` | inherited (1 from 7ad575cd) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `OpenTheory.Generative.SequenceArchSeparation.attnLogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn` | `none` | **sealed** `Unbounded separation as context length …` (L=5, U=4) | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↳ 0 < 1 - 2 * (2 * ↑M * Real.exp (-β₁)) ∧ Real.l… [fe3dd9] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ η * OpenTheory.Generative.ICLLinearAttentionGD… [2e07c3] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ R.κ₄ = 3 | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ R.κ₄ = 3 | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ R.κ₄ = 3 | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | direct (1); inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ R.κ₄ = 3 | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ R.κ₄ = 3 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ R.κ₄ = 3 | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ R.κ₄ = 3 | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ R.κ₄ = 3 | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * η * R.cEff ≤ 1 ∧ 0 < ε | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * η * R.cEff ≤ 1 ∧ 0 < ε | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * η * R.cEff ≤ 1 ∧ 0 < ε | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * η * R.cEff ≤ 1 ∧ 0 < ε | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * η * R.cEff ≤ 1 ∧ 0 < ε | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * η * R.cEff ≤ 1 ∧ 0 < ε | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * η * R.cEff ≤ 1 ∧ 0 < ε | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * η * R.cEff ≤ 1 ∧ 0 < ε | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ 2 * η * R.cEff ≤ 1 ∧ 0 < ε | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [313345] | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [313345] | `OpenTheory.Generative.CostVector.params` | direct (1); inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [313345] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [313345] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [313345] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [313345] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [313345] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [313345] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | `OpenTheory.Generative.SequenceArchSeparation.causalRecurrentPred` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ∀ (p : OpenTheory.Generative.SequenceArchSepar… [fb827d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↑t < ↑s | `HasDerivAt` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↑t < ↑s | `OpenTheory.Generative.CostVector.params` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↑t < ↑s | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↑t < ↑s | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | inherited (2 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↑t < ↑s | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↑t < ↑s | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↑t < ↑s | `OpenTheory.Generative.ScaleContext.limitFilter` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↑t < ↑s | `OpenTheory.InContextRetrieval.iclRowWeights` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sequence_icl` | ↳ ↑t < ↑s | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | inherited (1 from 249bd9b0) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.Accepts` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ⊤ (empty assumptions) | `OpenTheory.Bridge.LocalToGlobal` | direct (7) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ 0 < n | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ 0 < n | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ 0 < n | `OpenTheory.Bridge.Sampling.Accepts` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ tests, Measurable t ∧ ∀ t ∈ tests, ∀ (z… [688e1e] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ tests, Measurable t ∧ ∀ t ∈ tests, ∀ (z… [688e1e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ tests, Measurable t ∧ ∀ t ∈ tests, ∀ (z… [688e1e] | `OpenTheory.Bridge.Sampling.Accepts` | direct (1); inherited (1 from fb7c461e) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ t ∈ tests, Measurable t ∧ ∀ t ∈ tests, ∀ (z… [688e1e] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `black-box-testable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ cert.loss θ₀ ∈ cert.tests ∧ ∀ (z : Z), cert.lo… [3fbc51] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ cert.loss θ₀ ∈ cert.tests ∧ ∀ (z : Z), cert.lo… [3fbc51] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ cert.loss θ₀ ∈ cert.tests ∧ ∀ (z : Z), cert.lo… [3fbc51] | `OpenTheory.Bridge.Sampling.Accepts` | inherited (1 from fb7c461e) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ cert.loss θ₀ ∈ cert.tests ∧ ∀ (z : Z), cert.lo… [3fbc51] | `StatLean.StatisticalLearning.empRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∃ (f : X → Y) (g : X → Y), Measurable f ∧ Meas… [8d917d] | `OpenTheory.Assumptions.Sampling.labelled` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∃ (f : X → Y) (g : X → Y), Measurable f ∧ Meas… [8d917d] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∃ (f : X → Y) (g : X → Y), Measurable f ∧ Meas… [8d917d] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [a6a6b5] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [a6a6b5] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [a6a6b5] | `Rat.cast` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ∀ (i : Fin m), net.W₂ 0 i = ↑(w2 i) ∧ OpenTheo… [52bd49] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ∀ (i : Fin m), net.W₂ 0 i = ↑(w2 i) ∧ OpenTheo… [52bd49] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ∀ (i : Fin m), net.W₂ 0 i = ↑(w2 i) ∧ OpenTheo… [52bd49] | `Rat.cast` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [6b3d33] | `OpenTheory.Assumptions.distToSet` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [6b3d33] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.rej (ProbabilityTheory.unifo… [6b3d33] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsFiniteMeasure P | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsFiniteMeasure P | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ MeasureTheory.IsFiniteMeasure P | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ μ_loc Bad_loc ≤ δ_loc ∧ MeasureTheory.IsFinite… [9835aa] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ_loc Bad_loc ≤ δ_loc ∧ MeasureTheory.IsFinite… [9835aa] | `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ_loc Bad_loc ≤ δ_loc ∧ MeasureTheory.IsFinite… [9835aa] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ decide (Fintype.card Θ ≤ K) = true | `Finite` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ decide (Fintype.card Θ ≤ K) = true | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ decide (Fintype.card Θ ≤ K) = true | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ q < p | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ q < p | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from a53fabed) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ q < p | `OpenTheory.Bridge.LocalToGlobal` | direct (1); inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ loss θ₀ ∈ tests ∧ ∀ t ∈ tests, Measurable t ∧… [05a0bf] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ loss θ₀ ∈ tests ∧ ∀ t ∈ tests, Measurable t ∧… [05a0bf] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ loss θ₀ ∈ tests ∧ ∀ t ∈ tests, Measurable t ∧… [05a0bf] | `StatLean.StatisticalLearning.empRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ₁ {ω₁ : Ω₁ \| Acc₁ ω₁ ∧ s ∉ OpenTheory.Assump… [b170f9] | `Inter.inter` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ₁ {ω₁ : Ω₁ \| Acc₁ ω₁ ∧ s ∉ OpenTheory.Assump… [b170f9] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ μ₁ {ω₁ : Ω₁ \| Acc₁ ω₁ ∧ s ∉ OpenTheory.Assump… [b170f9] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ decide (∀ (p : O × Y), 0 ≤ loss p.1 p.2 ∧ loss… [0476cb] | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ decide (∀ (p : O × Y), 0 ≤ loss p.1 p.2 ∧ loss… [0476cb] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ decide (∀ (p : O × Y), 0 ≤ loss p.1 p.2 ∧ loss… [0476cb] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (x : V), x + x = 0 | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (x : V), x + x = 0 | `OpenTheory.Bridge.LocalToGlobal` | direct (1); inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (x : V), x + x = 0 ∧ 0 ≤ δ | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (x : V), x + x = 0 ∧ 0 ≤ δ | `OpenTheory.Bridge.LocalToGlobal` | inherited (8 from 37878a39, face25eb) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ f =ᵐ[P] g ∧ Measurable f | `OpenTheory.Assumptions.dataLaw` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ f =ᵐ[P] g ∧ Measurable f | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ f =ᵐ[P] g ∧ Measurable f | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LocalToGlobal P Q check R c ∧ ε₁ ≤ ε₂ | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LocalToGlobal P Q check R c ∧ ε₁ ≤ ε₂ | `OpenTheory.Bridge.LocalToGlobal` | direct (1); inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LocalToGlobal P Q check R c ∧ T₁ ⊆ T₂ | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.LocalToGlobal P Q check R c ∧ T₁ ⊆ T₂ | `OpenTheory.Bridge.LocalToGlobal` | direct (1); inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ε₁ ≤ ε₂ ∧ T₁ ⊆ T₂ ∧ OpenTheory.Assumptions.Hol… [2c758d] | `OpenTheory.Assumptions.Holds` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ε₁ ≤ ε₂ ∧ T₁ ⊆ T₂ ∧ OpenTheory.Assumptions.Hol… [2c758d] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ε₁ ≤ ε₂ ∧ T₁ ⊆ T₂ ∧ OpenTheory.Assumptions.Hol… [2c758d] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∃ (f : X → Y) (g : X → Y), Measurable f ∧ Meas… [2d7d38] | `OpenTheory.Assumptions.dataLaw` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∃ (f : X → Y) (g : X → Y), Measurable f ∧ Meas… [2d7d38] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∃ (f : X → Y) (g : X → Y), Measurable f ∧ Meas… [2d7d38] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.… [b56e72] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.… [b56e72] | `OpenTheory.Bridge.Generative.FoldedModTester.foldedSettingDataLaws` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.… [b56e72] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ Bad_e2e ⊆ Bad_loc ×ˢ Set.univ ∪ Set.univ ×ˢ Ba… [9ab69d] | `MeasureTheory.Measure.prod` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ Bad_e2e ⊆ Bad_loc ×ˢ Set.univ ∪ Set.univ ×ˢ Ba… [9ab69d] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ Bad_e2e ⊆ Bad_loc ×ˢ Set.univ ∪ Set.univ ×ˢ Ba… [9ab69d] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ b₁ = true → P₁ ∧ (b₁ && b₂) = true | `Bool.and` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ b₁ = true → P₁ ∧ (b₁ && b₂) = true | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ b₁ = true → P₁ ∧ (b₁ && b₂) = true | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ 0 ≤ δ | `OpenTheory.Bridge.Accepts` | direct (3); inherited (2 from 37878a39) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 0 ≤ δ | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ 0 ≤ δ | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal` | `open-frontier` | `open` | 1 open (Open Frontier 3: dimension-independent O(…) | `black-box-testable` (queries), `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ δ ∧ Measurable f ∧ MeasureTheory.IsProbabi… [4a86de] | `OpenTheory.Bridge.Accepts` | direct (2); inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ δ ∧ Measurable f ∧ MeasureTheory.IsProbabi… [4a86de] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [ce87d1] | `OpenTheory.Bridge.Accepts` | inherited (6 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [ce87d1] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [ce87d1] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [f446b9] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [f446b9] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [f446b9] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [cfc5a9] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [cfc5a9] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [cfc5a9] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [cfc5a9] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8d524e] | `OpenTheory.Assumptions.Holds` | inherited (2 from 0dbe9532) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8d524e] | `OpenTheory.Bridge.Accepts` | direct (2); inherited (5 from 37878a39, 47ea539f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8d524e] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee` | `none` | **sealed** `O(1) n-independent stability ceiling b …` (L=2, U=3) | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8d524e] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [8d524e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [2ca110] | `OpenTheory.Assumptions.Holds` | inherited (2 from 0dbe9532) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [2ca110] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (7 from 278d524e, 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [2ca110] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [2ca110] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [c88ffc] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [c88ffc] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [c88ffc] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [c88ffc] | `StatLean.StatisticalLearning.risk` | direct (1); inherited (2 from 9088de84) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [895ae8] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [895ae8] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [895ae8] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [895ae8] | `StatLean.StatisticalLearning.risk` | direct (1); inherited (3 from 9088de84, d1c88ffc) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [0f8fc3] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 37878a39, 47ea539f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [0f8fc3] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s.model = OpenTheory.Bridge.Demo.parity ∧ ∀ (S… [0f8fc3] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [532058] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [532058] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [532058] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [532058] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Near (ENNReal.ofRea… [b002dd] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Near (ENNReal.ofRea… [b002dd] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Near (ENNReal.ofRea… [b002dd] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Assumptions.Near (ENNReal.ofRea… [b002dd] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : StatLean.StatisticalLearning.Sample ((Z… [5af80e] | `OpenTheory.Bridge.Accepts` | direct (2); inherited (7 from 37878a39, 47ea539f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : StatLean.StatisticalLearning.Sample ((Z… [5af80e] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : StatLean.StatisticalLearning.Sample ((Z… [5af80e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : StatLean.StatisticalLearning.Sample (X… [c0b892] | `OpenTheory.Assumptions.Holds` | inherited (2 from 0dbe9532) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : StatLean.StatisticalLearning.Sample (X… [c0b892] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 37878a39, 47ea539f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : StatLean.StatisticalLearning.Sample (X… [c0b892] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : StatLean.StatisticalLearning.Sample (X… [c0b892] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), \|f S… [9a9fee] | `Function.update` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), \|f S… [9a9fee] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), \|f S… [9a9fee] | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), \|f S… [9a9fee] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ε < (τ_base - b) / (B + C / wd) ∧ 0 < ε ∧ 0 ≤ δ | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ε < (τ_base - b) / (B + C / wd) ∧ 0 < ε ∧ 0 ≤ δ | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | inherited (1 from f9ce6899) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ε < (τ_base - b) / (B + C / wd) ∧ 0 < ε ∧ 0 ≤ δ | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ε < (τ_base - b) / (B + C / wd) ∧ 0 < ε ∧ 0 ≤ δ | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ q < p ∧ 0 ≤ δ | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | inherited (1 from f9096156) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ q < p ∧ 0 ≤ δ | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | inherited (1 from a53fabed) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ q < p ∧ 0 ≤ δ | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 37878a39, 47ea539f) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ Nat.Prime p ∧ q < p ∧ 0 ≤ δ | `OpenTheory.Bridge.LocalToGlobal` | inherited (8 from 37878a39, f9096156) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal P Q check R c… [15e884] | `OpenTheory.Bridge.Accepts` | direct (2); inherited (5 from 37878a39, 47ea539f) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Bridge.LocalToGlobal P Q check R c… [15e884] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ δ ∧ τ + t ≤ 1 / 6 | `OpenTheory.Bridge.Accepts` | direct (2); inherited (5 from 37878a39, 47ea539f) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ δ ∧ τ + t ≤ 1 / 6 | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [76cd1a] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [76cd1a] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [76cd1a] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ Jᶜ.Nonempty ∧ 0 ≤ δ | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ Jᶜ.Nonempty ∧ 0 ≤ δ | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (k : Fin K), ENNReal.ofReal (τ k + t) ≤ ρ ∧… [ce9558] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ (k : Fin K), ENNReal.ofReal (τ k + t) ≤ ρ ∧… [ce9558] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [2e204e] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [2e204e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [2e204e] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ δ ∧ MeasureTheory.IsProbabilityMeasure S ∧… [9c55a4] | `OpenTheory.Bridge.Accepts` | direct (1); inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ δ ∧ MeasureTheory.IsProbabilityMeasure S ∧… [9c55a4] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ δ ∧ ε ≠ ⊤ | `OpenTheory.Assumptions.Holds` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ δ ∧ ε ≠ ⊤ | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 0 ≤ δ ∧ ε ≠ ⊤ | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [984edf] | `OpenTheory.Assumptions.Holds` | inherited (2 from 0dbe9532) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [984edf] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [984edf] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ OpenTheory.Generative.CoupledStabilityAndRobus… [984edf] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ T, Measurable g ∧ 0 ≤ δ ∧ ε ≠ ⊤ | `OpenTheory.Assumptions.Holds` | direct (2); inherited (2 from 0dbe9532) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ T, Measurable g ∧ 0 ≤ δ ∧ ε ≠ ⊤ | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ ∀ g ∈ T, Measurable g ∧ 0 ≤ δ ∧ ε ≠ ⊤ | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Bridge.RetaskBound (OpenTheory.… [fc8506] | `OpenTheory.Assumptions.Holds` | inherited (2 from 0dbe9532) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Bridge.RetaskBound (OpenTheory.… [fc8506] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Bridge.RetaskBound (OpenTheory.… [fc8506] | `OpenTheory.Bridge.Accepts` | inherited (5 from 37878a39, 47ea539f) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ↳ s ∈ OpenTheory.Bridge.RetaskBound (OpenTheory.… [fc8506] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [b85f2e] | `OpenTheory.Assumptions.Architecture.DepthLE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [b85f2e] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [b85f2e] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ WB → Bad_e2e ⊆ Bad_loc ×ˢ Set.univ ∪ Set.univ… [47807d] | `MeasureTheory.Measure.prod` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ WB → Bad_e2e ⊆ Bad_loc ×ˢ Set.univ ∪ Set.univ… [47807d] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ WB → Bad_e2e ⊆ Bad_loc ×ˢ Set.univ ∪ Set.univ… [47807d] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [81f2bf] | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [81f2bf] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [81f2bf] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ Real.log (1 / δ) / (8 * ε ^ 2) ≤ ↑m ∧ 0 < ε | `OpenTheory.Bridge.Accepts` | direct (1); inherited (2 from 37878a39) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ Real.log (1 / δ) / (8 * ε ^ 2) ≤ ↑m ∧ 0 < ε | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `black-box-testable` (queries) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [ed7bea] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [ed7bea] | `OpenTheory.Bridge.Generative.BridgePropagation.NatCostBudget.toCostVector` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [ed7bea] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta S f ∧ S ⊆ T | `OpenTheory.Assumptions.Task.Junta` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta S f ∧ S ⊆ T | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Task.Junta S f ∧ S ⊆ T | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [c39696] | `OpenTheory.Assumptions.Architecture.DepthLE` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [c39696] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Assumptions.Architecture.Architectu… [c39696] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [da162d] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [da162d] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ OpenTheory.Bridge.Generative.BridgePropagation… [da162d] | `Rat.cast` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ p | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ p | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ p | `OpenTheory.Bridge.linearityCheck` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ 2 ≤ p | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1) | — | — | `white-box-checkable` (white-box) |
| `ctx_setting_bridge_near` | ↳ ↳ 2 ≤ p ∧ H ≤ M | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 2 ≤ p ∧ H ≤ M | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 2 ≤ p ∧ H ≤ M | `OpenTheory.Bridge.linearityCheck` | inherited (1 from 6d993a0e) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ 2 ≤ p ∧ H ≤ M | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | direct (1); inherited (1 from 6d993a0e) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ ρ ∈ laws, MeasureTheory.IsProbabilityMeasure… [a39fcf] | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | direct (3) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ ρ ∈ laws, MeasureTheory.IsProbabilityMeasure… [a39fcf] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ∀ ρ ∈ laws, MeasureTheory.IsProbabilityMeasure… [a39fcf] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `provably-untestable` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ ρ ∈ laws, MeasureTheory.IsProbabilityMeasure… [bd7258] | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | inherited (1 from e0a39fcf) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ ρ ∈ laws, MeasureTheory.IsProbabilityMeasure… [bd7258] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ ↳ ∀ ρ ∈ laws, MeasureTheory.IsProbabilityMeasure… [bd7258] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [88de84] | `OpenTheory.Bridge.Accepts` | inherited (2 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [88de84] | `OpenTheory.Bridge.LocalToGlobal` | inherited (7 from 37878a39) | — | — | `bridge-open` (samples) |
| `ctx_setting_bridge_near` | ↳ (OpenTheory.Probability.tvDist ρ ρ').toReal ≤… [88de84] | `StatLean.StatisticalLearning.risk` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Assumptions.Objective.Bounded01` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Generative.NativeSequentDisproved` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Pillars.Identifiable` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.Pillars.Universal` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ⊤ (empty assumptions) | `OpenTheory.rademacherAvg` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f6efe8] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f6efe8] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [f6efe8] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1da0f6] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 06f6efe8) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1da0f6] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from f2465732) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1da0f6] | `OpenTheory.Assumptions.Setting.risk` | `false-floor` | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1da0f6] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [1da0f6] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [51e3cb] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 06f6efe8) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [51e3cb] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from f2465732) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [51e3cb] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from c6d2b28d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [51e3cb] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | `open-gap` (L=1, U=3) | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [51e3cb] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [51e3cb] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [39aaff] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 06f6efe8) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [39aaff] | `OpenTheory.BinomialTail.count` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [39aaff] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [39aaff] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b18ab4] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 06f6efe8) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b18ab4] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from f2465732) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b18ab4] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from c6d2b28d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b18ab4] | `OpenTheory.PACBayes.badEvent` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b18ab4] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b18ab4] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ (θ : Θ), 0 ≤ π θ ∧ ∑ θ : Θ, π θ = 1 | `OpenTheory.PACBayes.IsDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (θ : Θ), 0 ≤ π θ ∧ ∑ θ : Θ, π θ = 1 | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (θ : Θ), 0 ≤ π θ ∧ ∑ θ : Θ, π θ = 1 | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 s.loss | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 s.loss | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 s.loss | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from c6d2b28d) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Assumptions.Setting.bayesRisk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.loss | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2a0d1c] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 06f6efe8) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2a0d1c] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from f2465732) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2a0d1c] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from 025b4a52) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2a0d1c] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from c6d2b28d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2a0d1c] | `OpenTheory.Assumptions.Setting.risk` | inherited (1 from 4c51e3cb) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2a0d1c] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [2a0d1c] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 06f6efe8) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from 025b4a52) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from c6d2b28d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 64f7fb78) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | `OpenTheory.Sound` | inherited (3 from 64f7fb78) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [b09315] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [bbc315] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from 025b4a52) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [bbc315] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from c6d2b28d) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [bbc315] | `OpenTheory.Assumptions.Setting.bayesRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [bbc315] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [bbc315] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : Θ), Measurable (s.pointLoss θ) ∧ OpenTh… [ff96fb] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from f2465732) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : Θ), Measurable (s.pointLoss θ) ∧ OpenTh… [ff96fb] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from c6d2b28d) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : Θ), Measurable (s.pointLoss θ) ∧ OpenTh… [ff96fb] | `OpenTheory.Assumptions.Setting.risk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : Θ), Measurable (s.pointLoss θ) ∧ OpenTh… [ff96fb] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (θ : Θ), Measurable (s.pointLoss θ) ∧ OpenTh… [ff96fb] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : X × Y), 0 ≤ s.pointLoss θ z | `OpenTheory.Generative.ennRisk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : X × Y), 0 ≤ s.pointLoss θ z | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : X × Y), 0 ≤ s.pointLoss θ z | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : X × Y), 0 ≤ s.pointLoss θ z ∧ MeasureTh… [5fa44e] | `OpenTheory.Generative.ennRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : X × Y), 0 ≤ s.pointLoss θ z ∧ MeasureTh… [5fa44e] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (z : X × Y), 0 ≤ s.pointLoss θ z ∧ MeasureTh… [5fa44e] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.IsDist Q ∧ ∀ (θ : Θ), 0 < π θ | `OpenTheory.PACBayes.expect` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.IsDist Q ∧ ∀ (θ : Θ), 0 < π θ | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.PACBayes.IsDist Q ∧ ∀ (θ : Θ), 0 < π θ | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (h… [829ed2] | `MeasureTheory.Integrable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (h… [829ed2] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (h… [829ed2] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (h… [829ed2] | `StatLean.StatisticalLearning.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (θ… [0ef6d9] | `MeasureTheory.Integrable` | inherited (1 from ca829ed2) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (θ… [0ef6d9] | `OpenTheory.PACBayes.badEvent` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (θ… [0ef6d9] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (θ… [0ef6d9] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (θ… [0ef6d9] | `StatLean.StatisticalLearning.empRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H) (z : Z), ℓ h z ∈ Set.Icc 0 1 ∧ ∀ (θ… [0ef6d9] | `StatLean.StatisticalLearning.risk` | inherited (1 from ca829ed2) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [43bcf4] | `OpenTheory.BinomialTail.binomCdf` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [43bcf4] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [43bcf4] | `OpenTheory.Sound` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [43bcf4] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 loss | `OpenTheory.Assumptions.Objective.Nonneg` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 loss | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Objective.Bounded01 loss | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne loss | `OpenTheory.Assumptions.Objective.Bounded01` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne loss | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from b156aaa7) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne loss | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne loss | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass s.model | `OpenTheory.Assumptions.Architecture.CountableClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass s.model | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass s.model | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 06f6efe8) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | `OpenTheory.Assumptions.Architecture.CountableClass` | inherited (1 from f2465732) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | `OpenTheory.Assumptions.Objective.Bounded01` | inherited (1 from 025b4a52) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | `OpenTheory.Assumptions.Objective.Nonneg` | inherited (1 from c6d2b28d) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | `OpenTheory.BinomialTail.occamEvent` | inherited (1 from 7cb09315) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 64f7fb78) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | `OpenTheory.Sound` | inherited (3 from 64f7fb78) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ OpenTheory.Assumptions.Sampling.IID s.law s.sa… [8841cf] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass model | `OpenTheory.Assumptions.Architecture.CountableClass` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass model | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ OpenTheory.Assumptions.Architecture.FiniteClass model | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ δ | `OpenTheory.DesignSampling.seedFrac` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ δ | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ δ | `OpenTheory.Sound` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 ≤ δ | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (k : Fin m), \|net.W₂ 0 k\| ≤ A ∧ 0 ≤ δ | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 64f7fb78) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (k : Fin m), \|net.W₂ 0 k\| ≤ A ∧ 0 ≤ δ | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (k : Fin m), \|net.W₂ 0 k\| ≤ A ∧ 0 ≤ δ | `OpenTheory.Sound` | inherited (3 from 64f7fb78) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (k : Fin m), \|net.W₂ 0 k\| ≤ A ∧ 0 ≤ δ | `OpenTheory.rademacherAvg` | direct (1); inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ H ≤ M ∧ 0 ≤ δ | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 64f7fb78) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ H ≤ M ∧ 0 ≤ δ | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ H ≤ M ∧ 0 ≤ δ | `OpenTheory.Sound` | direct (2); inherited (3 from 64f7fb78) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ H ≤ M ∧ 0 ≤ δ | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H), Measurable (ℓ h) ∧ ∀ (h : H) (z : Z… [bd30d3] | `OpenTheory.BinomialTail.occamEvent` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H), Measurable (ℓ h) ∧ ∀ (h : H) (z : Z… [bd30d3] | `OpenTheory.DesignSampling.seedFrac` | inherited (1 from 64f7fb78) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H), Measurable (ℓ h) ∧ ∀ (h : H) (z : Z… [bd30d3] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H), Measurable (ℓ h) ∧ ∀ (h : H) (z : Z… [bd30d3] | `OpenTheory.Sound` | inherited (3 from 64f7fb78) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ ∀ (h : H), Measurable (ℓ h) ∧ ∀ (h : H) (z : Z… [bd30d3] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : H), \|D.empiricalRisk (F h) loss - P.ri… [5d37ca] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : H), \|D.empiricalRisk (F h) loss - P.ri… [5d37ca] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : H), \|D.empiricalRisk (F h) loss - P.ri… [5d37ca] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ \|OpenTheory.rademacherAvg X' (fun (i : Fin n)… [37994a] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ \|OpenTheory.rademacherAvg X' (fun (i : Fin n)… [37994a] | `OpenTheory.rademacherAvg` | direct (1); inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : OpenTheory.QuantizedMLP.Code 118 4), Me… [f2ac03] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : OpenTheory.QuantizedMLP.Code 118 4), Me… [f2ac03] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (h : OpenTheory.QuantizedMLP.Code 118 4), Me… [f2ac03] | `StatLean.StatisticalLearning.empRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 < n | `OpenTheory.Pillars.Identifiable` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 < n | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ 0 < n | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ↳ s ∈ {s : OpenTheory.Assumptions.Setting X Y O… [95c70b] | `OpenTheory.Assumptions.Setting.task` | direct (1) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ s ∈ {s : OpenTheory.Assumptions.Setting X Y O… [95c70b] | `OpenTheory.Pillars.Identifiable` | inherited (3 from 4c845d55) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ s ∈ {s : OpenTheory.Assumptions.Setting X Y O… [95c70b] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ↳ s ∈ {s : OpenTheory.Assumptions.Setting X Y O… [95c70b] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `provably-untestable` (samples) |
| `ctx_setting_iid` | ↳ ∀ h ∈ 𝓗, Measurable (supervisedLossClass F los… [04577e] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ h ∈ 𝓗, Measurable (supervisedLossClass F los… [04577e] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ h ∈ 𝓗, Measurable (supervisedLossClass F los… [04577e] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ T.Nonempty ∧ 2 ≤ p ∧ 0 < ε | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ T.Nonempty ∧ 2 ≤ p ∧ 0 < ε | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ T.Nonempty ∧ 2 ≤ p ∧ 0 < ε | `Set.iUnion` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin p) (v : Fin q), 0 < π i v ∧ ∀ (i :… [df155f] | `OpenTheory.PACBayes.kl` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin p) (v : Fin q), 0 < π i v ∧ ∀ (i :… [df155f] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (i : Fin p) (v : Fin q), 0 < π i v ∧ ∀ (i :… [df155f] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : Z), ℓ h z = 0 ∨ ℓ h z = 1 ∧ Measurable… [6d8ae1] | `OpenTheory.Pillars.Universal` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : Z), ℓ h z = 0 ∨ ℓ h z = 1 ∧ Measurable… [6d8ae1] | `OpenTheory.Sound` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_iid` | ↳ ∀ (z : Z), ℓ h z = 0 ∨ ℓ h z = 1 ∧ Measurable… [6d8ae1] | `OpenTheory.rademacherAvg` | inherited (1 from c0c711ca) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | Measurable f | `AEMeasurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ Continuous f | `AEMeasurable` | inherited (1 from fde63567) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ Continuous f | `Measurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ LipschitzWith K f | `AEMeasurable` | inherited (1 from fde63567) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ LipschitzWith K f | `Continuous` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ LipschitzWith K f | `Measurable` | inherited (1 from 2ab4c8d4) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Uniform P | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic κ f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | MeasureTheory.IsProbabilityMeasure s.sampling | `MeasureTheory.IsFiniteMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | Measurable s₁.risk ∧ s₁ ∈ R ∧ s₁.sampling = s₂… [1c28b1] | `OpenTheory.Pillars.minimaxExcess` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Task.Deterministic s.task f | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [892745] | `OpenTheory.Assumptions.Setting.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [892745] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from 5f4ee192) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [9ab8a1] | `OpenTheory.Assumptions.Setting.risk` | inherited (1 from 9f892745) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [9ab8a1] | `OpenTheory.Assumptions.taskDist` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [9ab8a1] | `OpenTheory.Pillars.minimaxExcess` | `none` | `lower-only` (L=1) | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [9ab8a1] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from 5f4ee192) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [24a1ef] | `OpenTheory.Assumptions.Setting.risk` | direct (1); inherited (1 from 9f892745) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Objective.ZeroOne s.los… [24a1ef] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from 5f4ee192) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Holds R G | `OpenTheory.Assumptions.Holds` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Holds R G ∧ ∀ (s : Open… [172ed1] | `OpenTheory.Assumptions.Holds` | direct (1); inherited (3 from 3b417e9f) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | MeasureTheory.Integrable f μ | `MeasureTheory.AEStronglyMeasurable` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | OpenTheory.Assumptions.Population.Probability… [5c7aae] | `MeasureTheory.IsFiniteMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Probability… [07b971] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from b95c7aae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Probability… [07b971] | `MeasureTheory.IsProbabilityMeasure` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `MeasureTheory.IsFiniteMeasure` | inherited (2 from 6f0e960d, b95c7aae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `MeasureTheory.IsProbabilityMeasure` | direct (1); inherited (1 from 8b07b971) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Generative.WellPosedSetting s | `ProbabilityTheory.IsMarkovKernel` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [df968e] | `MeasureTheory.IsFiniteMeasure` | inherited (1 from b95c7aae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [df968e] | `MeasureTheory.IsProbabilityMeasure` | inherited (1 from 8b07b971) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [df968e] | `OpenTheory.Assumptions.Population.Probability` | inherited (1 from baec8c30) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ ↳ OpenTheory.Assumptions.Population.Uniform s.po… [df968e] | `ProbabilityTheory.IsMarkovKernel` | inherited (1 from 5f4ee192) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Uniform s.population | `MeasureTheory.IsFiniteMeasure` | inherited (1 from b95c7aae) | — | — | `bridge-open` (samples) |
| `ctx_setting_wellposed` | ↳ OpenTheory.Assumptions.Population.Uniform s.population | `OpenTheory.Assumptions.Population.Probability` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ⊤ (empty assumptions) | `AnalyticOnNhd` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ 0 < ε | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ 0 < ε | `ProbabilityTheory.stdGaussian` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ H ≤ M ∧ 0 < ε ∧ ∀ (i : Fin M), ⋯.eigenvalues ⋯… [cbe985] | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ H ≤ M ∧ 0 < ε ∧ ∀ (i : Fin M), ⋯.eigenvalues ⋯… [cbe985] | `ProbabilityTheory.stdGaussian` | direct (1); inherited (1 from 48a57870) | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ H ≤ M ∧ 0 < ε ∧ ρ ≤ s2 / 4 ∧ OpenTheory.Trunca… [0312b7] | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ H ≤ M ∧ 0 < ε ∧ ρ ≤ s2 / 4 ∧ OpenTheory.Trunca… [0312b7] | `ProbabilityTheory.stdGaussian` | direct (1); inherited (1 from 48a57870) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ H ≤ M ∧ 1 < M ∧ 0 < ε ∧ OpenTheory.Generative.… [23bd6c] | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ H ≤ M ∧ 1 < M ∧ 0 < ε ∧ OpenTheory.Generative.… [23bd6c] | `OpenTheory.HilbertSchmidt.hs` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ ↳ H ≤ M ∧ 1 < M ∧ 0 < ε ∧ OpenTheory.Generative.… [23bd6c] | `ProbabilityTheory.stdGaussian` | inherited (1 from 48a57870) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ tsupport φ ⊆ ↑U ∧ ∀ x ∈ U, ∃ᶠ (y : EuclideanSp… [c41d74] | `AnalyticOnNhd` | inherited (1 from e2559e53) | — | — | `bridge-open` (samples) |
| `ctx_singular_slt` | ↳ tsupport φ ⊆ ↑U ∧ ∀ x ∈ U, ∃ᶠ (y : EuclideanSp… [c41d74] | `OpenTheory.Singular.IsRLCT` | direct (1) | — | — | `bridge-open` (samples) |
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
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.CostVector.flops` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.CostVector.params` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithSOTAArchs.resL2Norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetStateAt` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 1 ≤ n | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.CostVector.flops` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithSOTAArchs.resL2Norm` | inherited (1 from ea63afbb) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetStateAt` | inherited (1 from ea63afbb) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 0 < η * (1 + wd) ∧ η * (1 + wd) < 1 ∧ 0 ≤ δ ∧… [9f752b] | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.CostVector.flops` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.CostVector.params` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 0 < ε | `OpenTheory.Generative.ModArithSOTAArchs.swiGLULogits` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.CostVector.flops` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.CostVector.params` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Generative.ModArithSOTAArchs.swiGLULogits` | inherited (1 from 95c76172) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ ↳ 17 ≤ p ∧ η ≤ 1 / 2 ∧ η * (1 + wd) < 1 ∧ Nat.Pr… [e2a60f] | `OpenTheory.Specs.Generative.ModArithExpandedMaster.ExpandedModArithPredictiveCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.CostVector.flops` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.CostVector.params` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | direct (1); inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 4 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.CostVector.flops` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.CostVector.params` | direct (3); inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | inherited (2 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | inherited (1 from 8596a258) | — | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Generative.ModArithSOTAArchs.sota_twelve_arch_comparison` | `none` | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_sota_architectures` | ↳ 2 ≤ p | `OpenTheory.Specs.Generative.ModArithExpandedMaster.SOTATwelveArchCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.ConvolutionalGeneralization.convForward` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.FeatureStep.inputEnergy` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MuPScaling.width_pos` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.TwoLayerNet.forward` | direct (2) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.empiricalApproxError` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ⊤ (empty assumptions) | `OpenTheory.l2Norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [294afa] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [294afa] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [294afa] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [294afa] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [294afa] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [294afa] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [294afa] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [294afa] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | `OpenTheory.Population.IntegrableLoss` | direct (1) | `upper-only` (U=1) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [15875b] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [44aea1] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [44aea1] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [44aea1] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [44aea1] | `OpenTheory.Population.IntegrableLoss` | direct (1); inherited (1 from 7915875b) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [44aea1] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [44aea1] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [44aea1] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖values… [44aea1] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5f3e0a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5f3e0a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5f3e0a] | `OpenTheory.InContextRetrieval.bilinearScore` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5f3e0a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5f3e0a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5f3e0a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5f3e0a] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5f3e0a] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | inherited (1 from 16dfac17) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [b17cad] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1); inherited (1 from 02b17cad) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | inherited (1 from 16dfac17) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (t : Fin L), 0 ≤ c t… [bfb4f4] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | inherited (1 from 16dfac17) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | `OpenTheory.TransformerGeneralization.transformerStackLip` | direct (1) | `upper-only` (U=2) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (t : Fin L), 0 ≤ c t ∧ ∀ (t… [aa052d] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2… [5bcce1] | `HSMul.hSMul` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2… [5bcce1] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2… [5bcce1] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2… [5bcce1] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2… [5bcce1] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2… [5bcce1] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2… [5bcce1] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + S_loc / 2… [5bcce1] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ B_V h₀ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖O… [40ea43] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ B_V h₀ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖O… [40ea43] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ B_V h₀ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖O… [40ea43] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ B_V h₀ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖O… [40ea43] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ B_V h₀ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖O… [40ea43] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ B_V h₀ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖O… [40ea43] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ B_V h₀ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖O… [40ea43] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ B_V h₀ ∧ P.IntegrableLoss fun (z : Z) ↦ ‖O… [40ea43] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [1e65f8] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [1e65f8] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [1e65f8] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [1e65f8] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [1e65f8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [1e65f8] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [1e65f8] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ L (OpenTheory.PreconditionedDescent.preconditi… [1e65f8] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ α ≠ 0 ∧ L (u - OpenTheory.LocalSharpnessDescen… [85ab98] | `HSMul.hSMul` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ α ≠ 0 ∧ L (u - OpenTheory.LocalSharpnessDescen… [85ab98] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ α ≠ 0 ∧ L (u - OpenTheory.LocalSharpnessDescen… [85ab98] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ α ≠ 0 ∧ L (u - OpenTheory.LocalSharpnessDescen… [85ab98] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ α ≠ 0 ∧ L (u - OpenTheory.LocalSharpnessDescen… [85ab98] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ α ≠ 0 ∧ L (u - OpenTheory.LocalSharpnessDescen… [85ab98] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ α ≠ 0 ∧ L (u - OpenTheory.LocalSharpnessDescen… [85ab98] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ α ≠ 0 ∧ L (u - OpenTheory.LocalSharpnessDescen… [85ab98] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < T, \|OpenTheory.MLPComparison.cr… [b623c6] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < T, \|OpenTheory.MLPComparison.cr… [b623c6] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < T, \|OpenTheory.MLPComparison.cr… [b623c6] | `OpenTheory.MLPComparison.linearPrediction` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < T, \|OpenTheory.MLPComparison.cr… [b623c6] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < T, \|OpenTheory.MLPComparison.cr… [b623c6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < T, \|OpenTheory.MLPComparison.cr… [b623c6] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < T, \|OpenTheory.MLPComparison.cr… [b623c6] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < T, \|OpenTheory.MLPComparison.cr… [b623c6] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ H ≤ M ∧ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ… [c263c8] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ H ≤ M ∧ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ… [c263c8] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ H ≤ M ∧ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ… [c263c8] | `OpenTheory.FeatureStep.outputResidual` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ H ≤ M ∧ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ… [c263c8] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ H ≤ M ∧ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ… [c263c8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ H ≤ M ∧ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ… [c263c8] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ H ≤ M ∧ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ… [c263c8] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ H ≤ M ∧ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ… [c263c8] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ OpenTheory.frobeniusSq H ≠ 0 ∧ OpenThe… [7198ff] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ OpenTheory.frobeniusSq H ≠ 0 ∧ OpenThe… [7198ff] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ OpenTheory.frobeniusSq H ≠ 0 ∧ OpenThe… [7198ff] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ OpenTheory.frobeniusSq H ≠ 0 ∧ OpenThe… [7198ff] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ OpenTheory.frobeniusSq H ≠ 0 ∧ OpenThe… [7198ff] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ OpenTheory.frobeniusSq H ≠ 0 ∧ OpenThe… [7198ff] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ OpenTheory.frobeniusSq H ≠ 0 ∧ OpenThe… [7198ff] | `OpenTheory.frobeniusSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ OpenTheory.frobeniusSq H ≠ 0 ∧ OpenThe… [7198ff] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | `OpenTheory.PreconditionedDescent.coordProgress` | `none` | `upper-only` (U=3) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ‖g‖ ^ 2 / S_max < OpenTheory.PreconditionedDes… [9b9e25] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [5a1667] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [5a1667] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [5a1667] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [5a1667] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [5a1667] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [5a1667] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [5a1667] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [5a1667] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ MeasureTheory.AEStron… [8431a8] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ MeasureTheory.AEStron… [8431a8] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ MeasureTheory.AEStron… [8431a8] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ MeasureTheory.AEStron… [8431a8] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ MeasureTheory.AEStron… [8431a8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ MeasureTheory.AEStron… [8431a8] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ MeasureTheory.AEStron… [8431a8] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ MeasureTheory.AEStron… [8431a8] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (j : Fin n), j ≠ i_star → mask.getScalar j =… [b21534] | `TorchLean.Tensor.getScalar` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (j : Fin n), j ≠ i_star → mask.getSc… [bcb77d] | `TorchLean.Tensor.getScalar` | inherited (1 from 1ab21534) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable bound P.law ∧ Measure… [ff03bb] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable bound P.law ∧ Measure… [ff03bb] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable bound P.law ∧ Measure… [ff03bb] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable bound P.law ∧ Measure… [ff03bb] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable bound P.law ∧ Measure… [ff03bb] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable bound P.law ∧ Measure… [ff03bb] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable bound P.law ∧ Measure… [ff03bb] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.Integrable bound P.law ∧ Measure… [ff03bb] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 1 < C_axis | `OpenTheory.ConvolutionalGeneralization.archComplexity` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 1 < C_axis | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 1 < C_axis | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 1 < C_axis | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 1 < C_axis | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 1 < C_axis | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 1 < C_axis | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 1 < C_axis | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ q < p ∧ 1 < C_axis | `OpenTheory.ConvolutionalGeneralization.archComplexity` | direct (1) | `upper-only` (U=4) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ q < p ∧ 1 < C_axis | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ q < p ∧ 1 < C_axis | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ q < p ∧ 1 < C_axis | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ q < p ∧ 1 < C_axis | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ q < p ∧ 1 < C_axis | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ q < p ∧ 1 < C_axis | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ q < p ∧ 1 < C_axis | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ 1 / ↑m ≤ \|net.W₂ 0 i\| ∧ c ≤… [2c51c7] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ 1 / ↑m ≤ \|net.W₂ 0 i\| ∧ c ≤… [2c51c7] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ 1 / ↑m ≤ \|net.W₂ 0 i\| ∧ c ≤… [2c51c7] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ 1 / ↑m ≤ \|net.W₂ 0 i\| ∧ c ≤… [2c51c7] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ 1 / ↑m ≤ \|net.W₂ 0 i\| ∧ c ≤… [2c51c7] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ 1 / ↑m ≤ \|net.W₂ 0 i\| ∧ c ≤… [2c51c7] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ 1 / ↑m ≤ \|net.W₂ 0 i\| ∧ c ≤… [2c51c7] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ 1 / ↑m ≤ \|net.W₂ 0 i\| ∧ c ≤… [2c51c7] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : Z… [2d6963] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : Z… [2d6963] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : Z… [2d6963] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : Z… [2d6963] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : Z… [2d6963] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : Z… [2d6963] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : Z… [2d6963] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ MeasureTheory.AEStronglyMeasurable (fun (z : Z… [2d6963] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L, ∀ (a b :… [7ee0f7] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L, ∀ (a b :… [7ee0f7] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L, ∀ (a b :… [7ee0f7] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L, ∀ (a b :… [7ee0f7] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L, ∀ (a b :… [7ee0f7] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L, ∀ (a b :… [7ee0f7] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L, ∀ (a b :… [7ee0f7] | `OpenTheory.l2Norm` | direct (1); inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [7cb75e] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [7cb75e] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [7cb75e] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [7cb75e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [7cb75e] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [7cb75e] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [7cb75e] | `OpenTheory.l2Norm` | direct (1); inherited (2 from a57ee0f7, d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [8760e6] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [8760e6] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [8760e6] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [8760e6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [8760e6] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [8760e6] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ t < L, 0 ≤ L_σ t ∧ ∀ t < L,… [8760e6] | `OpenTheory.l2Norm` | direct (1); inherited (3 from 127cb75e, a57ee0f7) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (a b : ℝ), \|branch.act.σ a… [0ffbb9] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (a b : ℝ), \|branch.act.σ a… [0ffbb9] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (a b : ℝ), \|branch.act.σ a… [0ffbb9] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (a b : ℝ), \|branch.act.σ a… [0ffbb9] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (a b : ℝ), \|branch.act.σ a… [0ffbb9] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (a b : ℝ), \|branch.act.σ a… [0ffbb9] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (a b : ℝ), \|branch.act.σ a… [0ffbb9] | `OpenTheory.l2Norm` | direct (2); inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ L (OpenTheory.Precond… [2399ce] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ L (OpenTheory.Precond… [2399ce] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ L (OpenTheory.Precond… [2399ce] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ L (OpenTheory.Precond… [2399ce] | `OpenTheory.PreconditionedDescent.signStep` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ L (OpenTheory.Precond… [2399ce] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ L (OpenTheory.Precond… [2399ce] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ L (OpenTheory.Precond… [2399ce] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ∀ (t : Fin L), 0 ≤ c t ∧ L (OpenTheory.Precond… [2399ce] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory.… [2dce07] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory.… [2dce07] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory.… [2dce07] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory.… [2dce07] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory.… [2dce07] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory.… [2dce07] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory.… [2dce07] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory.… [2dce07] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | `OpenTheory.MLPTrajectory.linearizedForward` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (a b : ℝ), \|deriv net.act.σ a - der… [20b28f] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [e4083d] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [9a5d18] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | `Norm.norm` | direct (1); inherited (1 from 329a5d18) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [d597f3] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | `Norm.norm` | direct (1); inherited (2 from 329a5d18, fad597f3) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 ≤ δ ∧ ∀ (r : Fin n) (i : Fin m), \|OpenTheor… [bbd927] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [5e023e] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [98e697] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | `OpenTheory.TangentStep.tangentOutput` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑m ∧ 0 ≤ δ ∧ ∀ (i : Fin m), \|deriv net.ac… [9c48c9] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v… [418227] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | direct (1); inherited (1 from fa418227) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [8a8bce] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `Norm.norm` | direct (1); inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net… [b61781] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `Norm.norm` | inherited (2 from 1a6e2444, 82b61781) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ σ_min ^ 2 / ↑n ≤ OpenT… [72915b] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.TwoLayerNet.forward` | direct (1); inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ∑ θ : Θ, π θ = 1 ∧ ∑ w : Ω, p w * z w ^ 2 = σ… [ae6cdd] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | `OpenTheory.MLPTrajectory.linearizedForward` | direct (1); inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [e6a5f8] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | `OpenTheory.MLPComparison.linearPrediction` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (2 from 69e6a5f8, ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ \|1 - η * (OpenT… [c81d08] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.MLPComparison.linearPrediction` | inherited (1 from 15c81d08) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.MLPEndpoint.endpoint` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (2 from 69e6a5f8, ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ \|1 - η… [3d3bc5] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ε | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ε | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ε | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ε | `OpenTheory.Ridge.objective` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ε | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ε | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ε | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ε | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ε | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | `OpenTheory.RidgeRisk.ridgeSolution` | direct (1); inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ η * ↑(OpenTheory.Ridge.smoothn… [9e5001] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `Norm.norm` | direct (1); inherited (4 from 1a6e2444, 940b10aa) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (2 from 7d9e5001, eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [5f37ea] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `Norm.norm` | direct (1); inherited (5 from 1a6e2444, 3a5f37ea) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (2 from 7d9e5001, eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [bc495b] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `Norm.norm` | direct (1); inherited (3 from 1a6e2444, 4f510bd1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (2 from 7d9e5001, eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(OpenTheory.Ridge… [bb8da8] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `Norm.norm` | direct (1); inherited (4 from 1a6e2444, 940b10aa) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.MLPContractive.uniformBatchGap` | `none` | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (2 from 7d9e5001, eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization` | `open-frontier` | `open` | 1 open (Open Frontier 9 (Core MLP): non-contracti…) | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [e81cfe] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `Norm.norm` | direct (1); inherited (5 from 1a6e2444, 940b10aa) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (2 from 7d9e5001, eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ MeasureTheory.Integrable (fun (z : OpenTheory.… [55d1d5] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `Norm.norm` | direct (3) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [0b10aa] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `Norm.norm` | direct (1); inherited (3 from 940b10aa) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ 0 < ε ∧ MeasureTheory.IsProbabilityMea… [3a4fff] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `Norm.norm` | direct (1); inherited (4 from 1a6e2444, 940b10aa) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ MeasureTheory.Integrable (fun (z : Ope… [53cb0d] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.PreconditionedDescent.preconditionedStep` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [92dfd6] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.PreconditionedDescent.preconditionedStep` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ δ ≤ 1 ∧ ∀ (t : ℕ), L (OpenTheory.Preco… [bae086] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ models, Measurable (loss… [9b35b7] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.LocalSharpnessDescent.stepProgress` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ K₀ < K₁ | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.LocalSharpnessDescent.stepProgress` | inherited (1 from b8810c39) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ K₀ < K₁ ∧ (K₁ * (K₀ + lam) + K… [fea9a2] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.JointPLConvergence.feature_learning_contraction_rate_strict_improvement` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.LocalSharpnessDescent.stepProgress` | inherited (1 from b8810c39) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ σ_feat ^ 2 / ↑n ≤ S_safe ∧ 0 < ε ∧ K₀… [5d3c3e] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.BallCover.coverAxis` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ 0 < ε ∧ q < p | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.FeatureLearningAdvantage.biasSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse` | `none` | `upper-only` (U=5) | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ α ≠ 0 ∧ 0 < ε ∧ K₀ * σ ^ 2 < lam * Δy ^ 2 ∧ 1… [5f3781] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.LocalSharpnessDescent.pl_trajectory_geometric_convergence` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ β₁ ≤ β₂ ∧ ∀ (t : ℕ), 0 < S_loc t ∧ ∀ (… [4fe3b4] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 0 ≤ δ | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `IsCompact` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ h ∈ K, ∀ g ∈ K, ∀ (z : Z), \… [5708de] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [54be8e] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (p₁ p₂ y : ℝ), \|ℓ p₁ y - ℓ… [2ebd86] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1); inherited (1 from ad2ebd86) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [1ebc8c] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1); inherited (2 from ad2ebd86, e41ebc8c) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [5dc800] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `Norm.norm` | inherited (2 from 1a6e2444, 4f510bd1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | inherited (1 from ad2ebd86) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ u ∈ OpenTheory.Traje… [ca5b56] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.EmpiricalRisk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ ∀ (t : ℝ), descent.derivL t ≤… [6124aa] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ 1 ≤ n ∧ ∀ (ch : Fin c), \|net.… [e87c82] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.MLPContractive.nonlinearRate` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < n ∧ η * lam ≤ 1 ∧ ↑m * √↑m * A ^ 2 * L ^ 2… [0616df] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `Norm.norm` | direct (1); inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ T ^ 2 ≤ lam * R ^ 2 ∧ 1 ≤ n ∧… [864cf0] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.SpectralGap.bulk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.SpectralGap.leading` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [ca6f7f] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ Real.exp (2 * sg.leading * (sc… [133e55] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `Norm.norm` | inherited (1 from 1a6e2444) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.SpectralGap.gap` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 0 ≤ δ ∧ OpenTheory.IsOrthoProjector P… [34098c] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.Population.risk` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [8786d8] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [485d71] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.Population.risk` | direct (1); inherited (1 from 5d485d71) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ h ∈ K, ∃ g ∈ models, ∀ (z :… [12fa47] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ↑n - 1 ∧ 0 < ε ∧ ↑T * η * Δ_g ≥ Real.log (… [62bebe] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.Population.risk` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < ε ∧ 1 ≤ n ∧ ∀ (s : StatLean.StatisticalLea… [c09c75] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ β₁ ≤ β₂ | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ β₁ ≤ β₂ | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ β₁ ≤ β₂ | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ β₁ ≤ β₂ | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ β₁ ≤ β₂ | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ β₁ ≤ β₂ | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ β₁ ≤ β₂ | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ β₁ ≤ β₂ | `OpenTheory.subGaussianOpTail` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5c41e8] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5c41e8] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5c41e8] | `OpenTheory.InContextRetrieval.scoreTrajectory` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5c41e8] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5c41e8] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5c41e8] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5c41e8] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ j ≠ i_star ∧ 0 ≤ δ ∧ mask j = true ∧ ∀ (j : Fi… [5c41e8] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Att… [d16792] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Att… [d16792] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Att… [d16792] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Att… [d16792] | `OpenTheory.Population.IntegrableLoss` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Att… [d16792] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Att… [d16792] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Att… [d16792] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Att… [d16792] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ σ₁ * ‖OpenTheory.MLPBatchTraje… [6fa0bf] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ σ₁ * ‖OpenTheory.MLPBatchTraje… [6fa0bf] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ σ₁ * ‖OpenTheory.MLPBatchTraje… [6fa0bf] | `OpenTheory.JointPLConvergence.unregMSE` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ σ₁ * ‖OpenTheory.MLPBatchTraje… [6fa0bf] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ σ₁ * ‖OpenTheory.MLPBatchTraje… [6fa0bf] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ σ₁ * ‖OpenTheory.MLPBatchTraje… [6fa0bf] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ σ₁ * ‖OpenTheory.MLPBatchTraje… [6fa0bf] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < n ∧ 0 ≤ δ ∧ σ₁ * ‖OpenTheory.MLPBatchTraje… [6fa0bf] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | `Norm.norm` | `false-floor` | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [4b1da9] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 ≤ δ ∧ ∀ (v : ℝ), \|der… [6e605b] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `Norm.norm` | direct (1); inherited (2 from 1a6e2444, 3e6e605b) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧ η * ↑(Op… [8d1ddf] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `Norm.norm` | direct (1); inherited (4 from 1a6e2444, 3e6e605b) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.MLPTrajectory.linearizedForward` | inherited (1 from ec20b28f) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.Ridge.objective` | inherited (1 from eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.RidgeRisk.ridgeSolution` | inherited (2 from 7d9e5001, eb3cb539) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ ↳ ↳ 0 < n ∧ \|1 - η * lam\| ≤ 1 ∧ 0 < ε ∧ 0 ≤ δ ∧… [812851] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | `Norm.norm` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 ≤ δ ∧ ∀ (v : ℝ), \|deriv net.act.σ v\| ≤ L ∧… [510bd1] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ deriv net.act.σ (OpenTheory.FeatureSt… [8e3807] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ deriv net.act.σ (OpenTheory.FeatureSte… [cef81a] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ deriv net.act.σ (OpenTheory.FeatureSte… [cef81a] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ deriv net.act.σ (OpenTheory.FeatureSte… [cef81a] | `OpenTheory.FeatureStep.preactivation` | direct (1); inherited (1 from 968e3807) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ deriv net.act.σ (OpenTheory.FeatureSte… [cef81a] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ deriv net.act.σ (OpenTheory.FeatureSte… [cef81a] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ deriv net.act.σ (OpenTheory.FeatureSte… [cef81a] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ deriv net.act.σ (OpenTheory.FeatureSte… [cef81a] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ ↳ 0 < n ∧ deriv net.act.σ (OpenTheory.FeatureSte… [cef81a] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.alignment H₀ P < OpenTheory.alignme… [16ecad] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.alignment H₀ P < OpenTheory.alignme… [16ecad] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.alignment H₀ P < OpenTheory.alignme… [16ecad] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.alignment H₀ P < OpenTheory.alignme… [16ecad] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.alignment H₀ P < OpenTheory.alignme… [16ecad] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.alignment H₀ P < OpenTheory.alignme… [16ecad] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.alignment H₀ P < OpenTheory.alignme… [16ecad] | `OpenTheory.frobeniusSq` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ OpenTheory.alignment H₀ P < OpenTheory.alignme… [16ecad] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [a193a4] | `OpenTheory.ConvolutionalGeneralization.convForward` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [a193a4] | `OpenTheory.FeatureStep.inputEnergy` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [a193a4] | `OpenTheory.FeatureStep.preactivation` | direct (1) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [a193a4] | `OpenTheory.MuPScaling.width_pos` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [a193a4] | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [a193a4] | `OpenTheory.TwoLayerNet.forward` | inherited (2 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [a193a4] | `OpenTheory.empiricalApproxError` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |
| `ctx_training_dynamics` | ↳ 0 < ↑m ∧ 0 ≤ δ ∧ \|deriv net.act.σ (OpenTheory… [a193a4] | `OpenTheory.l2Norm` | inherited (1 from d5fed767) | — | — | `bridge-open` (samples) |

## Top-Down Frontier Compression Summary

| Context | Mechanical Observable | Target Claim | True Ceiling | Inherited (Collapsed) | False Floor | Open Frontier |
|---|---|---|---|---|---|---|
| `ctx_coupled_stability_robustness` | `OpenTheory.Assumptions.Setting.empRisk` | \|∫ (ω : Ω), ∫ (S : Fin n → X × Y), ctx.setting.risk (ctx… | `70bc7d25` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `43fbb7c3` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `c8b96b44` | 2 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `a56ca8e0` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.quadLogitsVec` | (∀ (c : ZMod p), c ≠ OpenTheory.Assumptions.Instances.Rel… | `91db2738` | 0 | `2582ffd0` | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxProb` | 1 / 2 < OpenTheory.Generative.CoupledStabilityAndRobustne… | `5e4c41f4` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | OpenTheory.Generative.CoupledStabilityAndRobustness.stric… | `2582ffd0` | 40 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | (∀ (δ_a δ_b : ZMod p → ℝ), OpenTheory.Generative.CoupledS… | `a20e8a1d` | 2 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | (∀ (δ_a δ_b : ZMod p → ℝ), OpenTheory.Generative.CoupledS… | `b780b847` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | (∀ (x : ZMod p × ZMod p), (∑ i : Fin (2 * p), OpenTheory.… | `a9de48e7` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.fourierSymProj` | 1 / 2 < 1 / (1 + wd) ∧ (∀ (W₀ : ZMod p → Fin (2 * p) → ℝ)… | `8cad2029` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | Filter.Tendsto (fun (t : ℕ) ↦ \|P (OpenTheory.Generative.… | `aa6b205b` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | Filter.Tendsto (fun (t : ℕ) ↦ \|P (OpenTheory.Generative.… | `b5bf303b` | 0 | `6d15f538` | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | (∀ (η : ℝ), 0 < η → η < 2 / (α + wd) → \|1 - η * (α + wd)… | `8fd73c5e` | 3 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | Filter.Tendsto (fun (t : ℕ) ↦ \|OpenTheory.Generative.Mod… | `aa3509a2` | 0 | `b6c8f7ba` | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithDynamics.spectralGDTrajectory` | (∀ (η : ℝ) (W₀ : Y → J → ℝ) (t : ℕ) (y : Y) (j : J), Open… | `638e66a6` | 7 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.empRidgeLoss` | (∀ (t : ℕ), OpenTheory.Generative.ModArithPredictiveDynam… | `ed833c1b` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | √(OpenTheory.Generative.ModArithPredictiveDynamics.frobNo… | `6ec859b7` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | (∀ (t : ℕ), (OpenTheory.Generative.ModArithPredictiveDyna… | `ce2c9845` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | (∀ (t : ℕ), (OpenTheory.Generative.ModArithPredictiveDyna… | `914bcd97` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Generative.ModArithPredictiveDynamics.frobNormSq` | α / (α + wd) < τ ∧ (OpenTheory.Generative.ModArithPredict… | `8b302332` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Probability.tvDist` | OpenTheory.Probability.tvDist (OpenTheory.Assumptions.dat… | `b07b9e52` | 14 | — | 0 |
| `ctx_coupled_stability_robustness` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower` | Open Frontier 8 (Rung 4B): sharp matching continuous-spac… | — | 0 | — | 1 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample ℝ 20), StatL… | `2582ffd0` | 40 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample (Fin 8 → ℝ) … | `2582ffd0` | 40 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample Z n), ∫ (θ :… | `7484dc5f` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample Z n), StatLe… | `e2280391` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.empRisk` | \|∫ (S : StatLean.StatisticalLearning.Sample Z n), ∫ (θ :… | `db05e0ab` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), StatL… | `bd739a5c` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), StatL… | `57b9bf41` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), ∫ (θ … | `ce58f330` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk P (fun (g : X → Y → ℝ) … | `9764c765` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), ∫ (θ … | `1570af5c` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), StatL… | `443dfc83` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), StatL… | `617373bd` | 6 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), StatL… | `3599ed62` | 0 | — | 0 |
| `ctx_coupled_stability_robustness` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), StatL… | `4e72037c` | 1 | — | 0 |
| `ctx_coupled_stability_robustness` | `deriv` | (∀ (t : ℝ), deriv (fun (s : ℝ) ↦ (A_flow s).transpose * A… | `1cba970a` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `Continuous` | Continuous ((OpenTheory.Generative.DepthSeparationAndHier… | `142f11b1` | 13 | — | 0 |
| `ctx_depth_hierarchy` | `Insert.insert` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `142f11b1` | 13 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hierTr… | `f9bc20d7` | 5 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoo… | `7294ed4c` | 3 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `c77d94f5` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HBool` | Fintype.card (OpenTheory.Generative.DepthSeparationAndHie… | `142f11b1` | 13 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `cb447552` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec.heightNodePair` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `5e4d058e` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.composeStages` | dist D (OpenTheory.Generative.DepthSeparationAndHierarchy… | `d2b7308d` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | 2 ^ (D - 1) - (S.card + 1) ≤ OpenTheory.Generative.DepthS… | `82d94f71` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassCount` | 2 ^ (D - 1) - (m + 1) ^ (L + 1) ≤ OpenTheory.Generative.D… | `9e5bde33` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassRate` | 1 / 4 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy… | `5a957513` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.evalArch1D` | OpenTheory.Generative.DepthSeparationAndHierarchy.evalArc… | `142f11b1` | 13 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | 1 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy.hyp… | `ba4ae907` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | (OpenTheory.Generative.DepthSeparationAndHierarchy.hyperc… | `34261f90` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean` | 1 ≤ OpenTheory.Generative.DepthSeparationAndHierarchy.hyp… | `ba4ae907` | 1 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth` | 1 / 4 - ↑S.card / 2 ^ (D + 1) ≤ ∫ (x : ℝ) in Set.Icc 0 1,… | `9e5ea1ea` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (OpenTheory.Generative.… | `142f11b1` | 13 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (OpenTheory.Generative.… | `5a957513` | 0 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4DepthAndContinuousTransferCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung4D… | `142f11b1` | 13 | — | 0 |
| `ctx_depth_hierarchy` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun (i : Fin d) ↦ OpenTheory.DeepResid… | `141a5114` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `Nat.factorial` | d.factorial ≤ Fintype.card (AddAut (Fin d → ZMod 2)) | `eb1e5ff1` | 22 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod q \| ∃ f ∈ OpenTh… | `66083513` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | ENNReal.ofReal (1 / 4) ≤ max ((StatLean.StatisticalLearni… | `683986c4` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | (OpenTheory.Generative.FoldedModAdd.foldedWithoutReplacem… | `8599c096` | 0 | `de36b48c` | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∃ f ∈ OpenTh… | `22b41845` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∃ f ∈ OpenTh… | `bfc6e1ed` | 1 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | ENNReal.ofReal (1 / 4) ≤ max ((StatLean.StatisticalLearni… | `8b81e3ed` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.AdvOnlineContext.minimaxRegret` | ENNReal.ofReal ↑(p - 3) ≤ (OpenTheory.Generative.Expanded… | `bcc4205e` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithArchitectures.foldModHeadC… | `8599c096` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.BlockSubsampledLaw` | ¬∃ (S : MeasureTheory.Measure (Fin 4 → (ZMod 5 × ZMod 5) … | — | 0 | `eb1e5ff1` | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | Nat.card ↑(OpenTheory.Generative.ExpandedAssumptionsTheor… | `eb1e5ff1` | 22 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | Nat.card ↑(OpenTheory.Generative.ExpandedAssumptionsTheor… | `eb1e5ff1` | 22 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.groupHypothesisClass` | S {d : Fin n → (G × G) × G \| ∃ f ∈ OpenTheory.Generative… | `7d9c714e` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | 2 ^ OpenTheory.Generative.ExpandedAssumptionsTheory.onlin… | `a506fc74` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount` | 2 ^ OpenTheory.Generative.ExpandedAssumptionsTheory.onlin… | `b9474971` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRFailureProb` | Filter.Tendsto (fun (p : ℕ) ↦ OpenTheory.Generative.Expan… | `16d9e602` | 1 | `eb1e5ff1` | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.task1WoRMinimaxErr` | (∀ᶠ (p : ℕ) in Filter.atTop, ENNReal.ofReal (1 / 4) ≤ Ope… | `9d85ff1b` | 1 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_unbounded_ratio` | ∀ᶠ (p : ℕ) in Filter.atTop, M * (↑m * ↑m * Real.log (↑m /… | `aa7afb71` | 1 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Assum… | `19107282` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Assum… | `b3818ecb` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ModArithArchitectures.foldModMatrix` | OpenTheory.Generative.ModArithArchitectures.foldModMatrix… | `a995086f` | 2 | — | 0 |
| `ctx_expanded_assumptions` | `OpenTheory.Generative.ScaleContext.limitFilter` | Filter.Tendsto (OpenTheory.Generative.ExpandedAssumptions… | `00cd06fd` | 0 | — | 0 |
| `ctx_expanded_assumptions` | `StatLean.StatisticalLearning.bestRisk` | 0 < StatLean.StatisticalLearning.risk (OpenTheory.Assumpt… | `35123082` | 0 | `7014c7a6` | 0 |
| `ctx_expanded_assumptions` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk (OpenTheory.Assumptions… | `a75fe40a` | 2 | — | 0 |
| `ctx_expanded_assumptions` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk (OpenTheory.Assumptions… | `9b67f7c1` | 4 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun (t : ℝ) ↦ OpenTheory.Generative.SparsePar… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun (t : ℝ) ↦ OpenTheory.Generative.Continuou… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `HasDerivAt` | HasDerivAt (fun (t : ℝ) ↦ OpenTheory.Generative.SparsePar… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `Nat.choose` | ∃ (s : Fin k ↪ Fin d), α ⟨k - 1, ⋯⟩ ^ 2 * (1 - ↑M / ↑(d.c… | `70d8df8f` | 0 | — | 0 |
| `ctx_feature_learning` | `Nat.choose` | ∃ (S : Finset (Fin d)), S.card = k ∧ 1 - ↑M / ↑(d.choose … | `95ecc708` | 1 | — | 0 |
| `ctx_feature_learning` | `Nat.decLe` | (∑ r : Fin k, if 1 ≤ ↑r then α r ^ 2 else 0) ≤ OpenTheory… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `Norm.norm` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `4958b3f7` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta J (OpenTheory.Assumptio… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE K₁ l… | `cc6e8c5f` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.Generati… | `7adc959a` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Genera… | `c1c747a7` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero` | Filter.Tendsto (fun (m : ℕ) ↦ C / √↑m) Filter.atTop (nhds… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | (StatLean.StatisticalLearning.sampleLaw P n) {S : StatLea… | `6ca15877` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.cosSim` | (StatLean.StatisticalLearning.sampleLaw OpenTheory.Genera… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | ∫ (x : Fin d → ℝ), (c₁ * OpenTheory.Generative.Continuous… | `899a6090` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | ∫ (x : Fin d → ℝ), (a + OpenTheory.Generative.ContinuousF… | `198848ab` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecDot` | ∫ (x : Fin d → ℝ), (φ (OpenTheory.Generative.ContinuousFe… | `a917f31a` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | (1 - ↑r / ↑d ≤ 1 / ↑d * ∑ j : Fin d, OpenTheory.Generativ… | `be49f283` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | (StatLean.StatisticalLearning.sampleLaw P n) {S : StatLea… | `f904f5e8` | 1 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq` | ∫ (S : StatLean.StatisticalLearning.Sample ((Fin d → ℝ) ×… | `e966a01c` | 2 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity` | Open Frontier 6 (Rung 2A): unrestricted joint random-init… | — | 0 | — | 1 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | (OpenTheory.Generative.SparseParityFeatureLearning.cubeEx… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect` | ∃ (S : Finset (Fin d)), S.card = k ∧ ∀ (t : Fin Q), \|Ope… | `8922ae62` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.learnedW1` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `44cee5b4` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | OpenTheory.Generative.SparseParityFeatureLearning.popMSE … | `33bb69ad` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.popMSE` | 1 ≤ OpenTheory.Generative.SparseParityFeatureLearning.pop… | `e50f401b` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.rawOneStepW1` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Gener… | `6492974d` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | 99 / 100 ≤ (StatLean.StatisticalLearning.sampleLaw (OpenT… | `2b5a1f42` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport` | 1 - δ ≤ (StatLean.StatisticalLearning.sampleLaw (OpenTheo… | `76f9b63f` | 0 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Generative.SparseParityFeatureLearning.walshChar` | OpenTheory.Generative.SparseParityFeatureLearning.walshCh… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD` | Open Frontier 7 (Rung 2B): unrestricted joint multi-step … | — | 0 | — | 1 |
| `ctx_feature_learning` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2FeatureLearningCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung2F… | `6d921d78` | 21 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.TwoLayerNet.W₁` | (OpenTheory.Generative.ContinuousFeatureLearning.afterBat… | `93a28c59` | 2 | — | 0 |
| `ctx_feature_learning` | `OpenTheory.TwoLayerNet.forward` | (OpenTheory.Generative.SparseParityFeatureLearning.traine… | `6d921d78` | 21 | — | 0 |
| `ctx_folded_modadd` | `Dvd.dvd` | 3 < 6 ∧ 3 ∣ 6 ∧ (∀ (a b : ZMod 6), OpenTheory.Assumptions… | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `Dvd.dvd` | ¬q ∣ p | `97adf71e` | 19 | — | 0 |
| `ctx_folded_modadd` | `Finset.filter` | {pair : ZMod q × ZMod p \| OpenTheory.Generative.ModArith… | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | ∃ (π_in : Equiv.Perm (ZMod 17)) (π_out : Equiv.Perm (ZMod… | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | Nat.Prime 3 ∧ Nat.Prime 5 ∧ ¬5 < 3 ∧ Function.Injective (… | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `Nat.Prime` | ∃ (Q : MeasureTheory.Measure ((ZMod 17 × ZMod 17) × ZMod … | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `Nat.descFactorial` | ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (1 / 2 * (↑((p * … | `0cc3d294` | 0 | — | 0 |
| `ctx_folded_modadd` | `Nat.factorial` | ↑(p * p) < 1 / Δ * Real.log (↑(p.factorial * q.factorial … | `cf798bde` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod` | (∀ (s : ZMod p), OpenTheory.Assumptions.Instances.FoldedM… | `173f2af1` | 21 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | (OpenTheory.Generative.FoldedModAdd.foldedIidDatasetLaw p… | `d977d16a` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | ENNReal.ofReal (1 / 2) ≤ (OpenTheory.Generative.FoldedMod… | `48d1c662` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod q \| ∃ h ∈ OpenTh… | `7874701e` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | Nat.card ↑(OpenTheory.Assumptions.Instances.FoldedModular… | `97adf71e` | 19 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod q \| ∃ h ∈ OpenTh… | `31d6fab0` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod q \| ∃ h ∈ OpenTh… | `78fb4724` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | (OpenTheory.Generative.FoldedModAdd.foldedIidDatasetLaw p… | `97adf71e` | 19 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | ENNReal.ofReal (1 / 2) ≤ S {d : Fin n → (ZMod p × ZMod p)… | `b9a8c529` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | ∃ (a : ZMod p) (b₁ : ZMod p) (b₂ : ZMod p), b₁ ≠ b₂ ∧ Ope… | `081242d8` | 21 | `19db8a36` | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedPermEquiv` | OpenTheory.Assumptions.Instances.FoldedModularAddition.fo… | `f0c33099` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | Fintype.card ↥(OpenTheory.Assumptions.Instances.FoldedMod… | `928cc458` | 10 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer` | Fintype.card ↥(OpenTheory.Assumptions.Instances.FoldedMod… | `97adf71e` | 19 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | ENNReal.ofReal (1 / 4) ≤ ⨆ (π_in : Equiv.Perm (ZMod p)), … | `c3981ca4` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | ENNReal.ofReal (1 / 2) ≤ max (S₁ {d : Fin n → (ZMod p × Z… | `54e632c1` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget` | ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (1 / 2 * (1 - 4 *… | `f7eddaf9` | 1 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | ∃ (n : ℕ), 8 * ↑p * Real.log (4 * ↑p / δ) ≤ ↑n ∧ ↑n ≤ ↑p … | `20d91044` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Assumptions.Task.IsAddHom` | ¬OpenTheory.Assumptions.Task.IsAddHom (OpenTheory.Assumpt… | `97adf71e` | 19 | `081242d8` | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithArchitectures.foldModHeadC… | `b550ec09` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | ∫ (d : Fin n → (ZMod p × ZMod p) × ZMod q), OpenTheory.Ge… | `ced29a6f` | 0 | `4f7c0f7c` | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | ENNReal.ofReal (↑q / (2 * (↑p * ↑p))) ≤ ⨆ (π_in : Equiv.P… | `48d1c662` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.FoldedModAdd.foldedDisagreeFrac` | ENNReal.ofReal (↑q / (2 * (↑p * ↑p))) ≤ ⨆ (π_in : Equiv.P… | `8aa2f55f` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.GuardedContaminated` | ∃ (Q₁ : MeasureTheory.Measure ((ZMod p × ZMod p) × ZMod q… | `3666f21c` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.GuardedContaminated` | ∃ (Q₁ : MeasureTheory.Measure ((ZMod p × ZMod p) × ZMod q… | `10b6a66c` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.GuardedContaminated` | (∃ (n : ℕ), 1 ≤ n ∧ ∀ (π_in : Equiv.Perm (ZMod p)) (π_out… | `928cc458` | 10 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `e70d9ed9` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithDynamics.foldedGDTrajectory` | OpenTheory.Generative.ModArithDynamics.foldedGDTrajectory… | `829acc7d` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq` | OpenTheory.Generative.ModArithDynamics.foldedQuadL2NormSq… | `647800d0` | 16 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | (∀ (x : ZMod p × ZMod p), ∑ i : Fin (2 * p), (OpenTheory.… | `336c958f` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierTask2Readout` | ∑ y : ZMod q, ∑ j : Fin (2 * p), (OpenTheory.Generative.M… | `01ab08c7` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures` | ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod … | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | ↑p * (↑p - 1) / 2 ≤ ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMo… | `957f7e9b` | 11 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Assump… | `19db8a36` | 35 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Generative.WellPosedSetting` | OpenTheory.Generative.WellPosedSetting (OpenTheory.Assump… | `63e9e606` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_Task2_TightWorExactRecoveryUpper` | Open Frontier 5: matching O((p² / q) log(p / (q δ))) With… | — | 0 | — | 1 |
| `ctx_folded_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task2_DeepNonlinearCompositionalGrokking` | Open Frontier 2: unrestricted arbitrary-depth random-init… | — | 0 | — | 1 |
| `ctx_folded_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.Task2PredictiveCert` | OpenTheory.Specs.Generative.ModArithMaster.Task2Predictiv… | `62afc4fd` | 0 | — | 0 |
| `ctx_folded_modadd` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung1DiscreteGroupCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung1D… | `62afc4fd` | 0 | — | 0 |
| `ctx_folded_modadd` | `Set.Ioo` | ∃ ε ∈ Set.Ioo 0 (ENNReal.ofReal (1 / (36 * ↑p))), (∀ (Q :… | `504e66f7` | 0 | — | 0 |
| `ctx_folded_modadd` | `TorchLean.Tensor.getScalar` | (∀ (a b : ZMod p) (y : ZMod q), ((OpenTheory.Generative.M… | `66a1f2ef` | 0 | — | 0 |
| `ctx_full` | `pred:ContinuousXY` | ContinuousXY(f) | `73adb929` | 1 | — | 1 |
| `ctx_full` | `pred:ContinuousXZ` | ContinuousXZ(compXYZ(g, f)) | `3a1a06ee`, `eb29b8ca` | 1 | — | 0 |
| `ctx_full` | `pred:CostLeXY` | CostLeXY(f, B₁) | — | 0 | — | 1 |
| `ctx_full` | `pred:CostLeXZ` | CostLeXZ(compXYZ(g, f), natAdd(B₂, B₁)) | `f008a1d1` | 0 | `cc0f4b18`, `9247e638` | 0 |
| `ctx_full` | `pred:LipschitzXY` | LipschitzXY(L₁, f) | — | 0 | `a6404188` | 0 |
| `ctx_full` | `pred:LipschitzXZ` | LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) | `bb09e92f` | 0 | `73adb929`, `8b6ac5ac` | 0 |
| `ctx_full` | `pred:MeasurableXY` | MeasurableXY(f) | `a6404188` | 3 | — | 0 |
| `ctx_full` | `pred:MeasurableXZ` | MeasurableXZ(compXYZ(g, f)) | `b73595e4` | 3 | — | 0 |
| `ctx_full` | `pred:ProbLeX` | ProbLeX(unionX(E₁, E₂), ennrealAdd(δ₁, δ₂)) | `fbe9c2c8` | 0 | `789d36dc`, `3a7fd217` | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv ctx.dataLaw (ctx.marginalGen θ) ≤… | `f1a83611` | 0 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `3ff46cba` | 5 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `cefd9581` | 0 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv ctx.dataLaw (ctx.marginalGen θ) ≤… | `029fe39d` | 1 | — | 0 |
| `ctx_generative_dro` | `InformationTheory.klDiv` | InformationTheory.klDiv (OpenTheory.Generative.Generative… | `3efe76ee` | 0 | — | 0 |
| `ctx_generative_dro` | `MeasureTheory.IsProbabilityMeasure` | (∀ (g : Fin K), MeasureTheory.IsProbabilityMeasure ((Open… | `cd15551c` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.discreteExpectedLogLik` | OpenTheory.Generative.GenerativeModelingTheory.discreteEx… | `dcff8435` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | (∀ (w : G → ℝ), OpenTheory.Generative.GenerativeModelingT… | `cbae4746` | 16 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.groupRisk` | ENNReal.ofReal (1 - δ) ≤ (OpenTheory.Generative.Generativ… | `ce393f5a` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.uniformAvgEnnRisk` | OpenTheory.Generative.GenerativeModelingTheory.uniformAvg… | `cbae4746` | 16 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk` | (OpenTheory.Generative.GenerativeModelingTheory.multiGrou… | `1b7144bd` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist ctx.dataLaw (ctx.genLaw θ)… | `e019dda6` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.tvDist` | (OpenTheory.Probability.tvDist ctx.toMetric.toMeas.dataLa… | `833b453a` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 ctx.toMeas.dataLaw (c… | `793c9450` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `fd1e4c95` | 2 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 (MeasureTheory.Measur… | `3dda3317` | 1 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Probability.wasserstein1` | OpenTheory.Probability.wasserstein1 ctx.toMeas.dataLaw (c… | `745ff90a` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPr… | `36e7e4df` | 0 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPr… | `cbae4746` | 16 | — | 0 |
| `ctx_generative_dro` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5GenerativeDROAndBridgeCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung5G… | `cbae4746` | 16 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | ENNReal.ofReal (Δ / 2) * (1 - ENNReal.ofReal √((Informati… | `aca41e62` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (s₁.population.bind ⇑κ) (s₂.popul… | `024956dc` | 0 | — | 0 |
| `ctx_info_theory` | `InformationTheory.klDiv` | InformationTheory.klDiv (MeasureTheory.Measure.map g s₁.p… | `4df97f68` | 0 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure S₁ | `29a2aad1` | 3 | — | 0 |
| `ctx_info_theory` | `MeasureTheory.tvDist` | MeasureTheory.tvDist s₁.population s₂.population = ∫ (x :… | `5530e4c0` | 2 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.IsCoupling` | ∃ (γ : MeasureTheory.Measure (Z × Z)), OpenTheory.Probabi… | `29a2aad1` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (2 * (OpenTheory.Probability.tvDist μ ν).t… | `29a2aad1` | 3 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.tvDist` | ENNReal.ofReal (Δ / 2) * (1 - OpenTheory.Probability.tvDi… | `d28b04c1` | 1 | — | 0 |
| `ctx_info_theory` | `OpenTheory.Probability.wasserstein1` | \|∫ (x : X), f x ∂μ - ∫ (x : X), f x ∂ν\| ≤ ↑L * (OpenThe… | `a2da9d1a` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (z_map : ↑unitInterval → Z) (dec_map : Θ → Z → ↑unitInt… | `0580177c` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_data : ↑unitInterval → X) (f_gen : Θ → ↑unitInterval… | `85df9578` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_init : ↑unitInterval → Mem) (f_pol : ℕ → Mem → ↑unit… | `77a962ba` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_pop : G → ↑unitInterval → X) (g_task : G → X → ↑unit… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f : ↑unitInterval → X), Measurable f ∧ MeasureTheory.M… | `ba5d1aa7` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_pop : ι → ↑unitInterval → X) (g_task : ι → X → ↑unit… | `57768a53` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (f_pop : ↑unitInterval → X) (g_task : X → ↑unitInterval… | `6d1f4051` | 0 | — | 0 |
| `ctx_l3_contexts` | `Measurable` | ∃ (g : X → ↑unitInterval → Y), Measurable (Function.uncur… | `b560c89d` | 1 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | ∃ (prompt : MeasureTheory.Measure (Fin L → V)) (κ : OpenT… | `d67b6a70` | 2 | — | 0 |
| `ctx_l3_contexts` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure S | `44ad6294`, `368eef72` | 0 | `b560c89d` | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Sampling.IID` | OpenTheory.Assumptions.Sampling.IID ρ S ↔ S = OpenTheory.… | `e7a55e74` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Assumptions.Sampling.WithoutReplacement` | ∃ (S : MeasureTheory.Measure (Fin 3 → Bool × Bool)), Fint… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.InBox` | (∃ (x : TorchLean.Tensor ℝ [m]), OpenTheory.Exact.InBox b… | `18af47c1` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Exact.Net.eval` | (OpenTheory.Exact.reluMLP d [m] o).eval ((θ₁, ()), θ₂) x … | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.PairedContext.left` | (OpenTheory.Generative.PairedContext.ofSettingWithAlgorit… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Generative.SaddleContext.maximinVal` | ctx.maximinVal ≤ ctx.minimaxVal | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Arch.numParams` | OpenTheory.Grammar.Arch.numParams (NN.GraphSpec.Models.ml… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine (g ∘ f) | `e8c9c0ed` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine (Spec.lin… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine fun (x : … | `e8c9c0ed` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine Activatio… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPiecewiseAffine` | OpenTheory.Grammar.Properties.IsPiecewiseAffine ((OpenThe… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous (g … | `85743ae6` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous Act… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Grammar.Properties.IsPositivelyHomogeneous` | OpenTheory.Grammar.Properties.IsPositivelyHomogeneous ((O… | `3a1c1aa4` | 0 | — | 0 |
| `ctx_l3_contexts` | `OpenTheory.Sound` | OpenTheory.Sound (MeasureTheory.Measure.dirac ()) (fun (x… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `Optim.Step.parameters` | (OpenTheory.Generative.adamWStep grad t d u).parameters =… | `cd0c8298` | 0 | — | 0 |
| `ctx_l3_contexts` | `Optim.Step.parameters` | (OpenTheory.Generative.sgdStep grad t d u).parameters = O… | `801698c7` | 16 | — | 0 |
| `ctx_l3_contexts` | `ProbabilityTheory.IsMarkovKernel` | ∃ (κ : OpenTheory.Assumptions.Canonical.Chain Z n), (∀ (i… | `d67b6a70` | 2 | — | 0 |
| `ctx_l3_contexts` | `TorchLean.Tensor.getScalar` | (OpenTheory.Torch.legacyForward net (OpenTheory.Torch.vec… | `801698c7` | 16 | — | 0 |
| `ctx_relabelled_modadd` | `Continuous` | Continuous θ.evalTensor ∧ OpenTheory.Grammar.Properties.I… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 17)) (n : ℕ) (S : MeasureTheory.M… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 5)) (n : ℕ) (sel : (ZMod 5 × ZMod… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 5)) (n : ℕ) (Q : MeasureTheory.Me… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 7)) (n : ℕ) (ε : ENNReal) (Q₁ : M… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `Nat.Prime` | ∃ (π : Equiv.Perm (ZMod 67)) (S : MeasureTheory.Measure (… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `NeZero` | ∃ (π : Equiv.Perm (ZMod (2 * 3 ^ 14))) (S : MeasureTheory… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∃ f ∈ OpenTh… | `afcbc50e`, `ce810a57` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | ENNReal.ofReal (1 / 2) ≤ (OpenTheory.Generative.Relabelle… | `6b59a8e8` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∃ f ∈ OpenTh… | `a5172f2d` | 0 | `ff0145f7` | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | (OpenTheory.Generative.RelabelledModAddSampling.iidDatase… | `28501a07` | 2 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | ENNReal.ofReal (1 / 2) ≤ S {d : Fin n → (ZMod p × ZMod p)… | `cd32756f` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | Nat.card ↑(OpenTheory.Assumptions.Instances.RelabelledMod… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass` | 1 ≤ ↑(Nat.card ↑(OpenTheory.Assumptions.Instances.Relabel… | `2d024e0d` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | ENNReal.ofReal (1 / 2) ≤ max (S₁ {d : Fin n → (ZMod p × Z… | `9a6f9faf` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| erm d ≠ Open… | `9c05862e` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | ∃ (π₁ : Equiv.Perm (ZMod p)) (π₂ : Equiv.Perm (ZMod p)), … | `0ac4c10b` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | ¬3 ≤ 2 ∧ (¬∃ (U : ZMod 3 → Fin 2 → ℝ) (h : ZMod 3 × ZMod … | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | OpenTheory.Assumptions.Instances.RelabelledModularAdditio… | `969eccf8` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | H ≤ M | `105cff74`, `ddeb705a`, `ce2fcb1a` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Assumptions.Task.GroupLaw` | OpenTheory.Assumptions.Task.GroupLaw (OpenTheory.Assumpti… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | ENNReal.ofReal (↑(p - 4) / (2 * (↑p * ↑p))) ≤ ⨆ (π : Equi… | `6b59a8e8` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | S {d : Fin n → X × Y \| ∃ h ∈ H, (∀ (i : Fin n), h (d i).… | `03982c17` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.FiniteWithoutReplacement.disagreeFrac` | ENNReal.ofReal (↑(p - 4) / (2 * (↑p * ↑p))) ≤ ⨆ (π : Equi… | `39a119eb` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.GuardedContaminated` | ∃ (Q₁ : MeasureTheory.Measure ((ZMod p × ZMod p) × ZMod p… | `a5c0f676` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.GuardedContaminated` | ∃ (Q₁ : MeasureTheory.Measure ((ZMod 7 × ZMod 7) × ZMod 7… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | OpenTheory.Generative.ModArithArchitectures.attnLogits (O… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.attnLogits` | p ≤ d ∧ p ≤ H * d_v | `8b27673e` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.deepReLULogits` | OpenTheory.Generative.ModArithArchitectures.deepReLULogit… | `8b16bb44` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.depthLTransformerLogits` | OpenTheory.Generative.ModArithArchitectures.depthLTransfo… | `8ca62f34` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits` | OpenTheory.Generative.ModArithArchitectures.ltiSSMLogits … | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | ¬(¬3 ≤ 2 ∧ (¬∃ (U : ZMod 3 → Fin 2 → ℝ) (h : ZMod 3 × ZMo… | — | 0 | `78732d47` | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | p ≤ m ∧ p ≤ d ∧ p ≤ H * d_v ∧ p ≤ d_s | `00ca166c` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.quadLogits` | OpenTheory.Generative.ModArithArchitectures.quadLogits (O… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithArchitectures.selectiveSSMLogits` | OpenTheory.Generative.ModArithArchitectures.selectiveSSML… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.TwoLayerFactorState.a` | (∀ (t : ℕ), ↑t < Real.log (√(s_star j / 2) / st₀.a j) / (… | `c9db2449` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.TwoLayerFactorState.a` | (∀ (t : ℕ), ↑t < Real.log (√(1 / 2) / a_max) / η → ∀ (k :… | `fe47924c` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.VecAdamState.params` | (∀ (t : ℕ), (OpenTheory.Generative.ModArithDynamics.vecAd… | `14e4df0d` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.VecAdamState.params` | (OpenTheory.Generative.ModArithDynamics.vecAdamTrajectory… | `51850e60` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierFeatureMap` | (∀ (x : ZMod p × ZMod p), (∑ i : Fin (2 * p), OpenTheory.… | `1ef07a4b` | 1 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierTask1Readout` | ∑ c : ZMod p, ∑ j : Fin (2 * p), (OpenTheory.Generative.M… | `e66063da` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierTask1Readout` | ∑ c : ZMod p, ∑ j : Fin (2 * p), (OpenTheory.Generative.M… | `e66063da` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.fourierTask1Readout` | ∑ c : ZMod p, ∑ j : Fin (2 * p), (OpenTheory.Generative.M… | `e66063da` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.quadL2NormSq` | OpenTheory.Generative.ModArithDynamics.quadL2NormSq (Open… | `8c217773` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithDynamics.spectralMomentumTrajectory` | ∃ (C : Y → J → ℝ), (∀ (y : Y) (j : J), 0 ≤ C y j) ∧ ∀ (t … | `db8237bb` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot` | ∃ (π : Equiv.Perm (ZMod 5)) (u : ZMod 5) (v : ZMod 5) (n … | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.adamWTrajectory` | OpenTheory.Generative.RelabelledModAddNeural.adamWTraject… | `a2c19fbb` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory` | OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory… | `a2c19fbb` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory` | OpenTheory.Generative.RelabelledModAddNeural.gdTrajectory… | `a2c19fbb` | 0 | `78732d47` | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.logits` | OpenTheory.Generative.RelabelledModAddNeural.logits Real.… | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | ↑p * (↑p - 1) ≤ ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,… | `a23d2eb4` | 18 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddNeural.oneHot` | (∀ (π : Equiv.Perm (ZMod 3)) (a b : ZMod 3), a ≠ b → ∑ i … | `78732d47` | 38 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Generative.RelabelledModAddSampling.iidDatasetLaw` | S {d : Fin n → (ZMod p × ZMod p) × ZMod p \| ∀ (i : Fin n… | `cab24097` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_DeepNonlinearAdamWGrokking` | Open Frontier 1: unrestricted arbitrary-depth (L ≥ 2, m ≥… | — | 0 | — | 1 |
| `ctx_relabelled_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.Task1PredictiveCert` | OpenTheory.Specs.Generative.ModArithMaster.Task1Predictiv… | `85511b60` | 0 | — | 0 |
| `ctx_relabelled_modadd` | `OpenTheory.Specs.Generative.ModArithMaster.task1PredictedParams` | OpenTheory.Specs.Generative.ModArithMaster.task1Predicted… | `4372da35` | 21 | — | 0 |
| `ctx_sequence_icl` | `HasDerivAt` | HasDerivAt (fun (s : ℝ) ↦ OpenTheory.Generative.ICLLinear… | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `HasDerivAt` | HasDerivAt (fun (s : ℝ) ↦ OpenTheory.Generative.ICLLinear… | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `Norm.norm` | ‖OpenTheory.Generative.SequenceArchSeparation.attnLogits … | `7ad575cd` | 1 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.SequenceArchSeparation.twoLayerAtt… | `21313345` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.SequenceArchSeparation.twoLayerAtt… | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable` | OpenTheory.Generative.CoupledStabilityAndRobustness.Unifo… | `1d106e73` | 1 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | R.WStar = (↑R.N / (↑R.N + ↑R.d + 1 + R.σ₂)) • 1 ∧ OpenThe… | `384e7639` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLRegime.WStar` | OpenTheory.Generative.ICLLinearAttentionGD.witnessRegime4… | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.ICLScaleBase.σ₂` | Filter.Tendsto (fun (N : ℕ) ↦ if hN : 1 ≤ N then ↑N * (B.… | `91584fb2` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq (Op… | `ae2e07c3` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq` | OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq (R.… | `2bb6ffe5` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE M W … | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE` | OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE M W … | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred` | OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred … | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred` | OpenTheory.Generative.ICLLinearAttentionGD.linAttnPred (α… | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.ScaleContext.limitFilter` | Filter.Tendsto (OpenTheory.Generative.SequenceArchSeparat… | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | (∀ (M : ℕ), 1 ≤ M → ∀ (vals : Fin M → Fin K) (q : Fin M),… | `e95f53e8` | 2 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.argmaxToken` | (∀ (M : ℕ) [inst : NeZero M] (p : OpenTheory.Generative.S… | `76ade742` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.attnLogits` | (∀ (c : Fin K), c ≠ OpenTheory.Generative.SequenceArchSep… | `82fe3dd9` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.causalRecurrentPred` | K ^ M ≤ Fintype.card S ∧ (1 ≤ K → ↑M * Real.log ↑K ≤ Real… | `26fb827d` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | H ≤ M | `10ce4903` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Generative.SequenceArchSeparation.linearSSMLogit` | M * (K - 1) ≤ d_s | `a84ff70d` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.InContextRetrieval.iclRowWeights` | OpenTheory.InContextRetrieval.iclRowWeights (OpenTheory.G… | `5c8eba04` | 0 | — | 0 |
| `ctx_sequence_icl` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3SequencesICLCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.Rung3S… | `249bd9b0` | 15 | — | 0 |
| `ctx_sequence_icl` | `StatLean.StatisticalLearning.risk` | ∫ (S : StatLean.StatisticalLearning.Sample Z B), StatLean… | `630d2998` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Bool.and` | P₁ ∧ P₂ | `1d1b8190` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Finite` | Fintype.card Θ ≤ K ∧ Finite Θ ∧ Countable Θ | `f793abed` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Function.update` | (StatLean.StatisticalLearning.sampleLaw ρ n) {S : StatLea… | `609a9fee` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Inter.inter` | (μ₁.prod μ₂) {p : Ω₁ × Ω₂ \| Acc₁ p.1 ∧ Acc₂ p.2 ∧ s ∉ Op… | `b5b170f9` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `MeasureTheory.Measure.prod` | (μ_loc.prod μ_train) Bad_e2e ≤ δ_loc + δ_train | `909ab69d`, `af47807d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.ArchitectureIs` | OpenTheory.Assumptions.Architecture.ArchitectureIs t mode… | `a581f2bf` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.DepthLE` | OpenTheory.Assumptions.Architecture.DepthLE k t model ∧ O… | `3cb85f2e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Architecture.DepthLE` | OpenTheory.Assumptions.Architecture.DepthLE k (t₁.seq t₂)… | `26c39696` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `ce3fa817` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `0dbe9532` | 6 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `ce3fa817` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `0dbe9532` | 6 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Near… | `bf2c758d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass` | f ∈ OpenTheory.Assumptions.Instances.FoldedModularAdditio… | `f9096156` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd` | (∃ (a : ZMod p) (b₁ : ZMod p) (b₂ : ZMod p), b₁ ≠ b₂ ∧ Op… | `a53fabed` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 loss | `fe0476cb` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.MixtureOfIID` | ∫⁻ (d : Fin n → X × Y), φ d ∂S ≤ α | `e0a39fcf` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Sampling.labelled` | ∃ (g : X → Y) (hg : Measurable g), ¬PropF g ∧ ∫⁻ (d : Fin… | `7d8d917d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.risk θ ≤ b + B * ε.toReal | `05fc8506` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | ∫ (S : Fin n → X × Y), s.risk (A S) ∂s.sampling ≤ b + (B … | `37984edf` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {S : Fin n → X × Y \| η + 2 * ε < s.risk (erm … | `30b002dd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.Task.Junta` | OpenTheory.Assumptions.Task.Junta S f | `bf29b74f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.dataLaw` | StatLean.StatisticalLearning.sampleLaw (OpenTheory.Assump… | `c67296c4` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.dataLaw` | ∃ (g : X → Y) (hg : Measurable g), ¬PropF g ∧ ∫⁻ (d : Sta… | `c22d7d38` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Assumptions.distToSet` | OpenTheory.Assumptions.distToSet (ProbabilityTheory.unifo… | `7b6b3d33` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw Q m_loc) {qs : St… | `278d524e` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `47ea539f` | 31 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw Q m) {qs : StatLe… | `8815e884` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `06b1dbd5` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `37878a39` | 67 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `6a5af80e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `37878a39` | 67 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw Q m_loc).prod s_… | `092ca110` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw Q m).prod s.samp… | `c9c0b892` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (OpenTheory.Bridg… | `744a86de` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (OpenTheory.Bridge.Demo.groupLawQueryLaw p m) {qs : (Fin … | `4aaffee2` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `47ea539f` | 31 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `f633de71` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw Q m_loc).prod s_… | `278d524e` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw D m) {qs : StatLe… | `ccce9558` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `3d283a22` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (P.prod (Probabil… | `b09c55a4` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `cdc34c73` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `4aaffee2` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | have η := (3 - √5) / 2 * (τ + t); have gap := 2 * √(Real.… | `6a5af80e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw Q m) {qs : StatLe… | `8815e884` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | (StatLean.StatisticalLearning.sampleLaw (ProbabilityTheor… | `47ea539f` | 31 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Accepts` | ((StatLean.StatisticalLearning.sampleLaw (ProbabilityTheo… | `440f8fc3` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.BridgePropagation.NatCostBudget.toCostVector` | c.toCostVector ≤ B.toCostVector | `e4ed7bea` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop` | Filter.Tendsto (fun (n : ℕ) ↦ B * (↑n + 1) * ε / ((B + C … | `f9ce6899` | 12 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation` | b + (B + C / wd) * ε < τ_base ∧ (∀ (n : ℕ), C / (B * wd) … | `5d6afccd` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.FoldedModTester.foldedSettingDataLaws` | ∫⁻ (d : Fin n → (ZMod p × ZMod p) × ZMod q), φ d ∂S ≤ α | `aeb56e72` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer` | S₂ E ≤ δ + ε | `079835aa` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `37878a39` | 67 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal P Q check R c | `a56211ed`, `73a735ff` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `37878a39` | 67 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal P (P.prod (ProbabilityThe… | `37878a39` | 67 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `37878a39` | 67 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `37878a39` | 67 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal P (OpenTheory.Bridge.Inva… | `37878a39` | 67 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `face25eb` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `f9096156` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.LocalToGlobal` | OpenTheory.Bridge.LocalToGlobal (ProbabilityTheory.unifor… | `37878a39` | 67 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Sampling.Accepts` | (OpenTheory.Bridge.Sampling.twoSampleLaw P Q m) {x : (Fin… | `12688e1e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.Sampling.Accepts` | (OpenTheory.Bridge.Sampling.twoSampleLaw cert.refLaw cert… | `fb7c461e` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Bridge.linearityCheck` | ¬OpenTheory.Bridge.linearityCheck (OpenTheory.Assumptions… | `6d993a0e` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | (∀ (δ_a δ_b : ZMod p → ℝ), OpenTheory.Generative.CoupledS… | `835ef37f` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Generative.CoupledStabilityAndRobustness.strictZeroOneLoss` | (∀ (δ_a δ_b : ZMod p → ℝ), OpenTheory.Generative.CoupledS… | `6d993a0e` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal` | Open Frontier 3: dimension-independent O(1) (c = 64) Loca… | — | 0 | — | 1 |
| `ctx_setting_bridge_near` | `Rat.cast` | 0 < ↑η ∧ 0 < ↑lam ∧ OpenTheory.MLPContractive.nonlinearRa… | `e352bd49` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Rat.cast` | (WithLp.toLp 2 fun (i : Fin p) ↦ ↑(u i)) ∈ OpenTheory.Tra… | `97a6a6b5` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `Rat.cast` | 0 < ↑S_max ∧ (∀ (i : Fin p), 0 < ↑(S i)) ∧ ∀ (i : Fin p),… | `74da162d` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.empRisk` | ((StatLean.StatisticalLearning.sampleLaw P 397).prod (Ope… | `fc05a0bf` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.empRisk` | ((StatLean.StatisticalLearning.sampleLaw cert.refLaw n_he… | `2e3fbc51` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (X × Y) n),… | `c8895ae8` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | (StatLean.StatisticalLearning.sampleLaw ρ n) {S : StatLea… | `facfc5a9` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), StatL… | `a02e204e` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), StatL… | `3676cd1a` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample Z n), ∫ (θ … | `7af446b9` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample ((ZMod p × … | `9088de84` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (X × Y) n),… | `7fce87d1` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample (X × Y) n),… | `d1c88ffc` | 1 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | \|∫ (S' : StatLean.StatisticalLearning.Sample ((ZMod p × … | `9088de84` | 2 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk P (fun (g : X → Y → ℝ) … | `4496aa62` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | (StatLean.StatisticalLearning.sampleLaw ρ n) {S : StatLea… | `50532058` | 0 | — | 0 |
| `ctx_setting_bridge_near` | `StatLean.StatisticalLearning.risk` | 1 - 4 * ↑tests.card * ENNReal.ofReal (Real.exp (-2 * ↑m *… | `12688e1e` | 0 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.Integrable` | MeasureTheory.Integrable (ℓ h) D | `ca829ed2` | 1 | — | 0 |
| `ctx_setting_iid` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.sampling | `06f6efe8` | 7 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.CountableClass` | OpenTheory.Assumptions.Architecture.CountableClass model | `1ded37cc` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Architecture.CountableClass` | OpenTheory.Assumptions.Architecture.CountableClass s.model | `f2465732` | 6 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | ¬∃ (s : OpenTheory.Assumptions.Setting Bool Bool Bool Boo… | — | 0 | `c0c711ca` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 loss | `ae8bb7ff` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Bounded01` | OpenTheory.Assumptions.Objective.Bounded01 s.loss | `025b4a52` | 4 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Nonneg` | OpenTheory.Assumptions.Objective.Nonneg s.loss | `c6d2b28d` | 8 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Objective.Nonneg` | OpenTheory.Assumptions.Objective.Nonneg loss | `b156aaa7` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.bayesRisk` | s.bayesRisk ≤ 0 | `0dbbc315` | 0 | `025b4a52` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.risk` | s.sampling {d : Fin n → X × Y \| ∃ (θ : Θ), ε < \|s.empRi… | `4c51e3cb` | 1 | `8e1da0f6`, `1fff96fb` | 0 |
| `ctx_setting_iid` | `OpenTheory.Assumptions.Setting.task` | ⇑s.task =ᵐ[s.population] ⇑s'.task | `d795c70b` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.binomCdf` | s.sampling {S : Fin n → X × Y \| OpenTheory.BinomialTail.… | `b643bcf4` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.count` | s.sampling {d : Fin n → X × Y \| OpenTheory.BinomialTail.… | `9339aaff` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | s.sampling (OpenTheory.BinomialTail.occamEvent s.pointLos… | `7cb09315` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.BinomialTail.occamEvent` | (StatLean.StatisticalLearning.sampleLaw D n) (OpenTheory.… | `abbd30d3` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.DesignSampling.seedFrac` | OpenTheory.DesignSampling.seedFrac (OpenTheory.DesignSamp… | `64f7fb78` | 5 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.NativeSequentDisproved` | ¬OpenTheory.Generative.NativeSequentDisproved {s : OpenTh… | — | 0 | `c0c711ca` | 0 |
| `ctx_setting_iid` | `OpenTheory.Generative.ennRisk` | OpenTheory.Generative.ennRisk s θ = ENNReal.ofReal (s.ris… | `eb5fa44e` | 0 | `d0096abc` | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.IsDist` | OpenTheory.PACBayes.IsDist Q | `cd15fac2` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.badEvent` | s.sampling (OpenTheory.PACBayes.badEvent s.pointLoss s.la… | `88b18ab4` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.badEvent` | (StatLean.StatisticalLearning.sampleLaw D n) (OpenTheory.… | `ce0ef6d9` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.expect` | OpenTheory.PACBayes.expect Q f ≤ OpenTheory.PACBayes.kl Q… | `e42994c7` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.PACBayes.kl` | OpenTheory.PACBayes.kl (OpenTheory.PACBayes.prodDist Q) (… | `6fdf155f` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s : OpenTheory.Assumptio… | `4c845d55` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s : OpenTheory.Assumptio… | — | 0 | `c0c711ca` | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s : OpenTheory.Assumptio… | `4c845d55` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Identifiable` | OpenTheory.Pillars.Identifiable {s : OpenTheory.Assumptio… | `4c845d55` | 1 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Pillars.Universal` | OpenTheory.Pillars.Universal {s : OpenTheory.Assumptions.… | `c0c711ca` | 36 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | P.risk (supervisedLossClass F loss trained) - P.risk (sup… | `7b5d37ca` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw P.law n) {D : Sta… | `a604577e` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw n b) (fun (seed : Fi… | `64f7fb78` | 5 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw n b) (fun (s : Fin n… | `e293fcdd` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw n b) (fun (s : Fin n… | `e293fcdd` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (StatLean.StatisticalLearning.sampleLaw … | `446d8ae1` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound s.sampling (fun (S : Fin n → X × Y) (kp … | `b643bcf4` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (nA + nB) b) (fun (s… | `64f7fb78` | 5 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.Sound` | OpenTheory.Sound (OpenTheory.seedLaw (nA + nB) b) (fun (s… | `64f7fb78` | 5 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg X ε fun (x : Fin d → ℝ) ↦ Open… | `c0c711ca` | 36 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|OpenTheory.rademacherAvg X ε net.forward\| ≤ A * ∑ k : … | `60321bcc` | 0 | — | 0 |
| `ctx_setting_iid` | `OpenTheory.rademacherAvg` | \|(↑n)⁻¹ * ∑ i : Fin n, ε i * (f (X i) - f (X' i))\| ≤ 2 … | `cc37994a` | 0 | — | 0 |
| `ctx_setting_iid` | `Set.iUnion` | (StatLean.StatisticalLearning.sampleLaw P.law n) (⋃ t ∈ T… | `6b31254d` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw P.law 1400) {s : … | `2bf2ac03` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.empRisk` | (StatLean.StatisticalLearning.sampleLaw D n) {s : StatLea… | `ce0ef6d9` | 0 | — | 0 |
| `ctx_setting_iid` | `StatLean.StatisticalLearning.risk` | StatLean.StatisticalLearning.risk D ℓ h ∈ Set.Icc 0 1 | `ca829ed2` | 1 | — | 0 |
| `ctx_setting_wellposed` | `AEMeasurable` | AEMeasurable f μ | `fde63567` | 2 | — | 0 |
| `ctx_setting_wellposed` | `Continuous` | Continuous f | `7a21ebac` | 0 | — | 0 |
| `ctx_setting_wellposed` | `Measurable` | Measurable f | `2ab4c8d4` | 1 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.AEStronglyMeasurable` | MeasureTheory.AEStronglyMeasurable f μ | `ca419e76` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure s.sampling | `6f0e960d` | 1 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsFiniteMeasure` | MeasureTheory.IsFiniteMeasure s.population | `b95c7aae` | 4 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.sampling | `481e3754` | 0 | — | 0 |
| `ctx_setting_wellposed` | `MeasureTheory.IsProbabilityMeasure` | MeasureTheory.IsProbabilityMeasure s.law | `8b07b971` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (OpenTheory.Assumptions.Regi… | `3b417e9f` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds (R \ R') G | `3b417e9f` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds R G | `d1172ed1` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Holds` | OpenTheory.Assumptions.Holds R fun (s : OpenTheory.Assump… | `3b417e9f` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability P | `87ecb968` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Population.Probability` | OpenTheory.Assumptions.Population.Probability s.population | `481e3754`, `baec8c30` | 1 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | s.risk θ = (OpenTheory.Assumptions.taskDist s.population … | `4124a1ef` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.Setting.risk` | s.risk θ ≤ s.excessRisk θ | `9f892745` | 2 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Assumptions.taskDist` | ENNReal.ofReal ((OpenTheory.Assumptions.taskDist s₁.popul… | `9a9ab8a1` | 0 | — | 0 |
| `ctx_setting_wellposed` | `OpenTheory.Pillars.minimaxExcess` | ENNReal.ofReal (Δ / 2) ≤ OpenTheory.Pillars.minimaxExcess… | `491c28b1` | 0 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel s.task | `481e3754`, `5f4ee192` | 4 | — | 0 |
| `ctx_setting_wellposed` | `ProbabilityTheory.IsMarkovKernel` | ProbabilityTheory.IsMarkovKernel κ | `01fcaea6` | 0 | — | 0 |
| `ctx_singular_slt` | `AnalyticOnNhd` | ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))… | `e2559e53` | 5 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.HilbertSchmidt.hs` | Filter.Tendsto (fun (n : ℕ) ↦ ∫⁻ (x : EuclideanSpace ℝ (F… | `5623bd6c` | 0 | — | 0 |
| `ctx_singular_slt` | `OpenTheory.Singular.IsRLCT` | ∃ (lam : ℚ), 0 < lam ∧ OpenTheory.Singular.IsRLCT K φ Mea… | `ebc41d74` | 0 | — | 0 |
| `ctx_singular_slt` | `ProbabilityTheory.stdGaussian` | ∃ (bad : ℕ → Set (EuclideanSpace ℝ (Fin N × Fin M))), (∀ … | `940312b7` | 0 | — | 0 |
| `ctx_singular_slt` | `ProbabilityTheory.stdGaussian` | (∃ (bad : ℕ → Set (EuclideanSpace ℝ (Fin N × Fin M))), (∀… | `adcbe985` | 0 | — | 0 |
| `ctx_singular_slt` | `ProbabilityTheory.stdGaussian` | ∃ (bad : ℕ → Set (EuclideanSpace ℝ (Fin N × Fin M))), (∀ … | `48a57870` | 3 | — | 0 |
| `ctx_sota_architectures` | `Equiv.swap` | ¬∃ (π : Equiv.Perm (ZMod 5)), π = Equiv.swap 0 1 ∧ π ≠ 1 … | — | 0 | `8596a258` | 0 |
| `ctx_sota_architectures` | `OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget` | (∀ (x : ZMod p × ZMod p) (c : ZMod p), (OpenTheory.Genera… | `2f9f752b` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.flops` | (OpenTheory.Generative.ModArithSOTAArchs.sparseMoECost p … | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.params` | 2 * (2 * p) = 4 * p ∧ (OpenTheory.Generative.ModArithSOTA… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithSOTAArchs.circConvNetCost … | `acc98f47` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithSOTAArchs.circConvNetCost … | `acc98f47` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.CostVector.params` | (OpenTheory.Generative.ModArithArchitectures.quadMLPCost … | `acc98f47` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithArchitectures.foldModHead` | OpenTheory.Generative.ModArithArchitectures.foldModHead p… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter` | OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits (… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits` | OpenTheory.Generative.ModArithSOTAArchs.cayleyGNNLogits θ… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | ∃ (π : Equiv.Perm (ZMod p)), ∀ (θ : OpenTheory.Generative… | `d1954197` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits` | OpenTheory.Generative.ModArithSOTAArchs.circConvNetLogits… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.dftC` | OpenTheory.Generative.ModArithSOTAArchs.dftC (OpenTheory.… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.resL2Norm` | (∀ (θ : OpenTheory.Generative.ModArithSOTAArchs.ScaledRes… | `ea63afbb` | 1 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D` | OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D θ₁ u… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.scaledResNetStateAt` | ∑ t : Fin (4 * p), (OpenTheory.Generative.ModArithSOTAArc… | `ea63afbb` | 1 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.smtLogits` | OpenTheory.Generative.ModArithSOTAArchs.smtLogits (OpenTh… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.softmaxAttnWeight` | (∀ (j : Fin 2), 0 < OpenTheory.Generative.ModArithSOTAArc… | `8596a258` | 6 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Generative.ModArithSOTAArchs.swiGLULogits` | (∀ (c : ZMod p), OpenTheory.Generative.ModArithSOTAArchs.… | `95c76172` | 1 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Specs.Generative.ModArithExpandedMaster.ExpandedModArithPredictiveCert` | OpenTheory.Specs.Generative.ModArithExpandedMaster.Expand… | `64e2a60f` | 0 | — | 0 |
| `ctx_sota_architectures` | `OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_SoftmaxTransformer_JointAttentionGD` | Open Frontier 4: joint weight-decayed GD across all 9 tra… | — | 0 | — | 1 |
| `ctx_sota_architectures` | `OpenTheory.Specs.Generative.ModArithExpandedMaster.SOTATwelveArchCert` | OpenTheory.Specs.Generative.ModArithExpandedMaster.SOTATw… | `acc98f47` | 0 | — | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | L (u - OpenTheory.LocalSharpnessDescent.adaptiveStep S_lo… | `b685ab98` | 0 | — | 0 |
| `ctx_training_dynamics` | `HSMul.hSMul` | L (u - η • g) ≤ L u - OpenTheory.LocalSharpnessDescent.st… | `7e5bcce1` | 0 | — | 0 |
| `ctx_training_dynamics` | `IsCompact` | ∃ (models : Finset H), (∀ g ∈ models, g ∈ K) ∧ ∀ h ∈ K, ∃… | `2d5708de` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design net X) uStar… | `7955d1d5` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have D := OpenTheory.MLPBatchTrajectory.batchShiftEnvelop… | `5e8d1ddf` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput net X (OpenThe… | `b9bb8da8` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.batchOutput net X (OpenThe… | `c2812851` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPFixedDesign.design (OpenTheory.MLPTrajecto… | `fad597f3` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters m), ‖p z - A θStar‖ ^ 2 ∂μ)… | `f353cb0d` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters n), ‖OpenTheory.MLPFixedDes… | `940b10aa` | 6 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design net X) uStar… | `1abc495b` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (StatLean.StatisticalLearning.sampleLaw P.law n) {s : Sta… | `1d864cf0` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters m), ‖A (OpenTheory.RidgeRis… | `940b10aa` | 6 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖(ContinuousLinearMap.adjoint (OpenTheory.MLPFixedDesign.… | `1ebbd927` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters m), ‖A (OpenTheory.RidgeRis… | `223a4fff` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design net X) uStar… | `3a5f37ea` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchBounds.output net X U - OpenTheory.ML… | `329a5d18` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `82b61781` | 3 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory n… | `3e6e605b` | 2 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | (∫ (z : OpenTheory.Parameters m), ‖(OpenTheory.KernelRidg… | `940b10aa` | 6 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.Attention.rowOutput s mask v - v i_star‖ ≤ ↑(… | `b5bcb77d` | 0 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ‖OpenTheory.MLPBatchTrajectory.nonlinearBatchTrajectory n… | `4f510bd1` | 2 | `204b1da9` | 0 |
| `ctx_training_dynamics` | `Norm.norm` | have S := ‖(OpenTheory.MLPFixedDesign.design net X) uStar… | `afe81cfe` | 1 | — | 0 |
| `ctx_training_dynamics` | `Norm.norm` | ∃ (models : Finset (OpenTheory.Parameters d)), (∀ g ∈ mod… | `1a6e2444` | 29 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.BallCover.coverAxis` | (OpenTheory.BallCover.coverAxis rad δ (c * k) + 1) ^ (c *… | `5dec12b1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.archComplexity` | OpenTheory.ConvolutionalGeneralization.archComplexity (c … | `ef92adeb` | 0 | `f67abd0a` | 0 |
| `ctx_training_dynamics` | `OpenTheory.ConvolutionalGeneralization.convForward` | OpenTheory.ConvolutionalGeneralization.convForward net em… | `d5fed767` | 98 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.EmpiricalRisk` | OpenTheory.EmpiricalRisk sample (path t) ≤ floor + Real.e… | `d16124aa` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureLearningAdvantage.biasSq` | K₀ < K_T ∧ OpenTheory.FeatureLearningAdvantage.biasSq K_T… | `635f3781` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE` | OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE K₁ l… | `dafea9a2` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.inputEnergy` | 0 ≤ OpenTheory.FeatureStep.inputEnergy x | `d5fed767` | 98 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.outputResidual` | \|OpenTheory.FeatureStep.outputResidual (OpenTheory.MLPTr… | `d7c263c8` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `bea193a4` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | c ^ 3 ≤ \|OpenTheory.FeatureStep.preactivation (OpenTheor… | `5a2c51c7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `8c5a1667` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `c9cef81a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | OpenTheory.FeatureStep.preactivation (OpenTheory.FeatureS… | `968e3807` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.FeatureStep.preactivation` | \|OpenTheory.FeatureStep.preactivation (OpenTheory.Featur… | `f72dce07` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.bilinearScore` | OpenTheory.InContextRetrieval.bilinearScore scale (fun (l… | `8a5f3e0a` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.InContextRetrieval.scoreTrajectory` | OpenTheory.InContextRetrieval.scoreTrajectory η scores₀ g… | `0c5c41e8` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.feature_learning_contraction_rate_strict_improvement` | 1 - σ_feat ^ 2 / ↑n / S_safe < 1 - σ₀ ^ 2 / ↑n / S_safe ∧… | `7f5d3c3e` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have r_u := OpenTheory.MLPBatchTrajectory.batchOutput net… | `9d6fa0bf` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.JointPLConvergence.unregMSE` | have S_safe := OpenTheory.MLPLocalSharpness.mlpLocalSharp… | `9572915b` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have S_loc := OpenTheory.MLPLocalSharpness.mlpLocalSharpn… | `d08a8bce` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | OpenTheory.LocalSharpnessDescent.batchRegularizedObjectiv… | `fa418227` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.batchRegularizedObjective` | have u := OpenTheory.MLPBatchTrajectory.nonlinearBatchTra… | `3f98e697` | 0 | `a45e023e` | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.pl_trajectory_geometric_convergence` | L (u T) - floor ≤ (1 - μ / S_max) ^ T * (L (u 0) - floor) | `194fe3b4` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.LocalSharpnessDescent.stepProgress` | OpenTheory.LocalSharpnessDescent.stepProgress (OpenTheory… | `b8810c39` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.linearPrediction` | \|(OpenTheory.MLPTrajectory.atDisplacement net (OpenTheor… | `65b623c6` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPComparison.linearPrediction` | have D := ↑T * (η * R * A * L * OpenTheory.FeatureStep.in… | `15c81d08` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPContractive.nonlinearRate` | OpenTheory.MLPContractive.nonlinearRate m n η lam A L E <… | `190616df` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPEndpoint.endpoint` | have D := ↑T * (η * R * A * L * OpenTheory.FeatureStep.in… | `083d3bc5` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | \|(OpenTheory.MLPTrajectory.atDisplacement net U).forward… | `ec20b28f` | 22 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MLPTrajectory.linearizedForward` | \|(OpenTheory.MLPTrajectory.atDisplacement net (OpenTheor… | `69e6a5f8` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MuPScaling.width_pos` | 0 < ↑m | `d5fed767` | 98 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.MultiStepSpectralBias.modeAmpCont` | ¬∃ (leading : ℝ) (bulk : ℝ) (a₀ : ℝ), 0 ≤ bulk ∧ leading … | — | 0 | `d5fed767` | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.AttentionAbla… | `4f8431a8` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.AttentionAbla… | `c0d16792` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Attention.row… | `7e44aea1` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Attention.row… | `7915875b` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.AttentionAbla… | `2040ea43` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | P.IntegrableLoss loss ∧ P.risk loss ≤ P.risk bound | `d8ff03bb` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.IntegrableLoss` | (P.IntegrableLoss fun (z : Z) ↦ ‖OpenTheory.Attention.row… | `442d6963` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | have rad := OpenTheory.MLPContractive.uniformNormEnvelope… | `dfca5b56` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw P.law n) {s : Sta… | `0212fa47` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw P.law n) {s : Sta… | `869b35b7` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw P.law n) {s : Sta… | `e9c09c75` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Population.risk` | (StatLean.StatisticalLearning.sampleLaw P.law n) {s : Sta… | `5d485d71` | 1 | `a98786d8` | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | L (u T) - floor ≤ (1 - μ_P) ^ T * (L (u 0) - floor) | `36bae086` | 0 | `3692dfd6` | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | L (OpenTheory.PreconditionedDescent.preconditionedStep (O… | `1b1e65f8` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.preconditionedStep` | L (OpenTheory.PreconditionedDescent.preconditionedStep η … | `94294afa` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.scalarMaxProgress` | OpenTheory.PreconditionedDescent.scalarMaxProgress S_max … | `f29b9e25` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.PreconditionedDescent.signStep` | L (OpenTheory.PreconditionedDescent.signStep η u g) ≤ L u… | `292399ce` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Ridge.objective` | ∃ (w : OpenTheory.MLPEndpoint.TangentParameters d m), (∀ … | `eb3cb539` | 46 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | A (OpenTheory.RidgeRisk.ridgeSolution A y c lam hc hlam) … | `eb3cb539` | 46 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.RidgeRisk.ridgeSolution` | ∃ (uStar : OpenTheory.Parameters (m * d)), uStar = OpenTh… | `7d9e5001` | 6 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNonlinearMLPAndDynamicsCert` | OpenTheory.Specs.Generative.PredictiveTheoryMaster.CoreNo… | `d5fed767` | 98 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization` | Open Frontier 9 (Core MLP): non-contractive arbitrary-dep… | — | 0 | — | 1 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.bulk` | 0 < ↑m ∧ 1 < (1 + η * sg.leading) / (1 + η * sg.bulk) ∧ 1… | `bdca6f7f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 1 - B₀ / S₀ * Real.exp (-2 * model.gap.gap * t) ≤ OpenThe… | `5734098c` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 1 - B₀ / S₀ * Real.exp (-2 * sg.gap * t) ≤ OpenTheory.ali… | `ae54be8e` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.gap` | 0 < 2 * scale.lr_W1 * sg.gap ∧ 1 - B₀ / S₀ * Real.exp (-(… | `b4133e55` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.SpectralGap.leading` | 1 - B₀ / S₀ * ((1 + η * sg.bulk) / (1 + η * sg.leading)) … | `bdca6f7f` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep net x y (Op… | `50e4083d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TangentStep.tangentOutput` | \|(OpenTheory.FeatureStep.afterFirstLayerStep net x y (Op… | `5d9c48c9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | ∃ (models : Finset (OpenTheory.Parameters (m * d))), (∀ g… | `ad2ebd86` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.ConvolutionalGeneralization.convLoss… | `e5e87c82` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.TrajectoryGeneralization.paramLossLi… | `8a5dc800` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := OpenTheory.TrajectoryGeneralization.paramLossLi… | `e41ebc8c` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := L_ℓ * OpenTheory.TransformerGeneralization.tran… | `02b17cad` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TrajectoryGeneralization.trajectoryBall` | have ρ := L_ℓ * OpenTheory.TransformerGeneralization.tran… | `cfbfb4f4` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TransformerGeneralization.iclTotalRiskBound` | 2 * ((↑n - 1) * D_V * Real.exp (-γ₀ - ↑T * η * Δ_g)) ^ 2 … | `a862bebe` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TransformerGeneralization.transformerLossLipConst` | 0 ≤ OpenTheory.TransformerGeneralization.transformerLossL… | `16dfac17` | 3 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TransformerGeneralization.transformerStackLip` | OpenTheory.TransformerGeneralization.transformerStackLip … | `03aa052d` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | net.forward x = ∑ k : Fin m, net.W₂ 0 k * OpenTheory.hidd… | `d5fed767` | 98 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | ∃ (C : ℝ), \|net.forward x - net.forward y\| ≤ C * OpenTh… | `d5fed767` | 98 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.TwoLayerNet.forward` | have S := \|net.forward x - target\| + Z; have R := OpenT… | `3bae6cdd` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.empiricalApproxError` | OpenTheory.empiricalApproxError (OpenTheory.subspaceLiftN… | `d5fed767` | 98 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (H - H * P) ≤ ε * OpenTheory.frobe… | `a97198ff` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.frobeniusSq` | OpenTheory.frobeniusSq (H₁ - H₁ * P) < OpenTheory.frobeni… | `ef16ecad` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun (i : Fin d) ↦ OpenTheory.residualS… | `540ffbb9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm (OpenTheory.matVec W x) ≤ √(OpenTheory.… | `d5fed767` | 98 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun (i : Fin d) ↦ OpenTheory.DeepResid… | `127cb75e` | 1 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | ∃ (lip : ℝ), 0 ≤ lip ∧ lip ≤ 1 + c / √↑L ∧ ∀ (x y : Fin d… | `540ffbb9` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | OpenTheory.l2Norm (OpenTheory.DeepResidualScaling.deepRes… | `658760e6` | 0 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.l2Norm` | (OpenTheory.l2Norm fun (i : Fin d) ↦ OpenTheory.DeepResid… | `a57ee0f7` | 2 | — | 0 |
| `ctx_training_dynamics` | `OpenTheory.subGaussianOpTail` | OpenTheory.subGaussianOpTail t₁ ≤ OpenTheory.subGaussianO… | `5144d318` | 0 | — | 0 |
| `ctx_training_dynamics` | `TorchLean.Tensor.getScalar` | (∀ (j : Fin n), j ≠ i_star → (OpenTheory.Attention.rowWei… | `1ab21534` | 1 | — | 0 |
