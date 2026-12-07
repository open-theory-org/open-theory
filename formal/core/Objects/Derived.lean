import Objects.Setup
import Objects.Architecture.EuclideanPack
import Objects.Architecture.Cut
import StatLean.StatisticalLearning.Core.Defs
import StatsMLlib.LearningTheory.Rademacher.Defs
import StatsMLlib.LearningTheory.EmpiricalProcess.FunctionClass
import StatsMLlib.Analysis.MetricEntropy.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Stratified Derived Object Tower (`Objects/Derived.lean`)

Layer 2 (`Objects.Derived`) defines all derived observables of a learning setup across four
strictly stratified structural tiers so no metric, smoothness, analytic, or representation
assumption silently leaks downward into measure-only theory:

* **Tier 0 (`MeasureOnly`):** `dataLaw`, `pointLoss`/`pointLossENN`/`pointLossReal`,
  `ennRisk`/`realRisk`, `ennEmpRisk`/`realEmpRisk`, `ennClassRisk`, `ennBayesRisk`,
  `zeroEmpLossSet`/`empMinSet`/`zeroPopLossSet`, `learningLaw`, `ennExcessRisk`/`ennApproxError`/
  `ennOptError`, decoupled `evalEnnRisk`, posterior-averaged Gibbs risk `gibbsEnnRisk`/
  `gibbsRealRisk`/`gibbsEnnEmpRisk`/`gibbsRealEmpRisk` and `bayesPredictiveMean` (+ Jensen
  separation, `S2-GAP-5`), fixed-design `inSampleDenoisingMSE` (+ Pythagorean noisy-MSE identity,
  `S2-GAP-4`), adversarial online regret `seqRegret`/`worstCaseRegret`/`minimaxRegret` and
  `StatsMLlib` empirical-process observables `empRademacher`/`dudleyIntegral` (`S2-GAP-11`),
  and input-perturbation threat models `ThreatModel`/`advEnnRisk`/`certifiedRadius` (`S2-GAP-8`).
* **Tier 1 (`SmoothAndClarke`):** anti-junk `paramGrad?` (`none` at ReLU kinks, never Mathlib
  junk `0`), Clarke generalized directional derivative `clarkeDirDeriv` in `EReal`,
  `clarkeSubdiff`, `bouligandSubdiff` (with nonemptiness via Mathlib Rademacher's theorem
  `LipschitzWith.ae_differentiableAt`), `clarkeLimitingSubdiff`, `IsClarkeStationary`,
  certified `paramHessian?` + Schwarz symmetry, coordinate-free `rayleighTop`/`sharpness?`
  bridged to `LinearMap.IsSymmetric.eigenvalues`, certified `ntk?`/`operatorNTK`/`ntkGram` (PSD),
  anisotropic smoothness `AnisotropicSmoothAt`/`PreconditionedPL`/`sharpnessL1` (`S2-GAP-2`),
  first-order tangent linearization `tangentLinearizedPredictor`/`tangentLinearizedMap`, and
  `empiricalKernelOp`/`empiricalKernelSmoother`/`ridgeDegreesOfFreedom` (`S2-GAP-4`).
* **Tier 2 (`SingularAndBayesian`):** `zetaIntegral`, `IsRLCT`, `IsRLCTWithMult`,
  `gibbsPosterior` via `Measure.tilted` supporting σ-finite improper priors guarded by
  `IsProperPosterior` (`S2-GAP-5`), `partitionFn`, and `freeEnergy`.
* **Tier 3 (`RepresentationsAndSafety`):** linear `SafetyProbe` (`S2-GAP-8`) and bridges
  connecting `Objects.Architecture.ArchCut` and `Objects.Architecture.RepFactorization` to
  `Setup` population ablation risk and safety violation rates (`S2-GAP-9`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ContDiff BigOperators

namespace OpenTheory.Objects.Derived

/-! ## Tier 0: Measure-Only Derived Objects (Zero topology, metric, or smoothness) -/

section MeasureOnly

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- Joint one-example population law `P_X ⊗ₘ κ` of a `Setup`. -/
def dataLaw (s : Setup X Y O Θ U T D) : Measure (X × Y) :=
  s.world.dataLaw

/-- `EReal`-valued pointwise loss `ℓ(f_θ(x), y)`. -/
def pointLoss (s : Setup X Y O Θ U T D) (θ : Θ) (z : X × Y) : EReal :=
  s.loss (s.model θ z.1) z.2

/-- `ℝ≥0∞`-valued pointwise loss (clamps negative values to `0`, preserves `⊤`). -/
def pointLossENN (s : Setup X Y O Θ U T D) (θ : Θ) (z : X × Y) : ℝ≥0∞ :=
  (pointLoss s θ z).toENNReal

/-- `ℝ`-valued pointwise loss (`EReal.toReal`). -/
def pointLossReal (s : Setup X Y O Θ U T D) (θ : Θ) (z : X × Y) : ℝ :=
  (pointLoss s θ z).toReal

/-- `ℝ≥0∞`-valued population risk (non-integrability evaluates to `⊤`, NEVER Bochner junk `0`). -/
def ennRisk (s : Setup X Y O Θ U T D) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, pointLossENN s θ z ∂(dataLaw s)

/-- `ℝ`-valued Bochner population risk via `StatLean` (agrees with `ennRisk` under integrability). -/
def realRisk (s : Setup X Y O Θ U T D) (θ : Θ) : ℝ :=
  StatLean.StatisticalLearning.risk (dataLaw s) (pointLossReal s) θ

/-- Agreement between `ennRisk` and `ENNReal.ofReal (realRisk s θ)` for nonnegative, finite,
integrable losses. -/
theorem ennRisk_eq_ofReal_realRisk (s : Setup X Y O Θ U T D) (θ : Θ)
    (hnn : ∀ z, 0 ≤ pointLoss s θ z) (hfin : ∀ z, pointLoss s θ z ≠ ⊤)
    (hint : Integrable (pointLossReal s θ) (dataLaw s)) :
    ennRisk s θ = ENNReal.ofReal (realRisk s θ) := by
  have hpoint : ∀ z, pointLossENN s θ z = ENNReal.ofReal (pointLossReal s θ z) := fun z =>
    EReal.toENNReal_of_ne_top (hfin z)
  have hae : 0 ≤ᵐ[dataLaw s] pointLossReal s θ :=
    ae_of_all _ fun z => EReal.toReal_nonneg (hnn z)
  calc
    ennRisk s θ = ∫⁻ z, ENNReal.ofReal (pointLossReal s θ z) ∂(dataLaw s) := by
      unfold ennRisk
      congr 1
      funext z
      exact hpoint z
    _ = ENNReal.ofReal (∫ z, pointLossReal s θ z ∂(dataLaw s)) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae).symm
    _ = ENNReal.ofReal (realRisk s θ) := rfl

/-- `ℝ≥0∞`-valued empirical risk on `n` examples (explicitly guarded at `n = 0`). -/
def ennEmpRisk (s : Setup X Y O Θ U T D) {n : ℕ}
    (d : Fin n → X × Y) (θ : Θ) : ℝ≥0∞ :=
  if n = 0 then 0 else (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, pointLossENN s θ (d i)

/-- `ℝ`-valued empirical risk via `StatLean`. -/
def realEmpRisk (s : Setup X Y O Θ U T D) {n : ℕ}
    (d : Fin n → X × Y) (θ : Θ) : ℝ :=
  StatLean.StatisticalLearning.empRisk (pointLossReal s) d θ

/-- Agreement between `ennEmpRisk` and `ENNReal.ofReal (realEmpRisk s d θ)` for nonnegative finite
losses. -/
theorem ennEmpRisk_eq_ofReal_realEmpRisk (s : Setup X Y O Θ U T D) {n : ℕ}
    (d : Fin n → X × Y) (θ : Θ)
    (hnn : ∀ i, 0 ≤ pointLoss s θ (d i)) (hfin : ∀ i, pointLoss s θ (d i) ≠ ⊤) :
    ennEmpRisk s d θ = ENNReal.ofReal (realEmpRisk s d θ) := by
  by_cases hn : n = 0
  · subst hn
    simp [ennEmpRisk, realEmpRisk, StatLean.StatisticalLearning.empRisk]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpoint : ∀ i, pointLossENN s θ (d i) = ENNReal.ofReal (pointLossReal s θ (d i)) := fun i =>
      EReal.toENNReal_of_ne_top (hfin i)
    have hsum_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ pointLossReal s θ (d i) :=
      fun i _ => EReal.toReal_nonneg (hnn i)
    simp only [ennEmpRisk, hn, ↓reduceIte, realEmpRisk, StatLean.StatisticalLearning.empRisk]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
      ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg hsum_nn]
    congr 1
    refine Finset.sum_congr rfl fun i _ => hpoint i

/-- `ℝ≥0∞`-valued best-in-class population risk (`⊤` on empty `Θ`, NEVER `sInf ∅ = 0`). -/
def ennClassRisk (s : Setup X Y O Θ U T D) : ℝ≥0∞ :=
  ⨅ θ : Θ, ennRisk s θ

theorem ennClassRisk_le_ennRisk (s : Setup X Y O Θ U T D) (θ : Θ) :
    ennClassRisk s ≤ ennRisk s θ :=
  iInf_le (fun θ' => ennRisk s θ') θ

/-- `ℝ≥0∞`-valued Bayes risk over all measurable predictors `X → O`. -/
def ennBayesRisk [MeasurableSpace O] (s : Setup X Y O Θ U T D) : ℝ≥0∞ :=
  ⨅ f : {f : X → O // Measurable f},
    ∫⁻ z, (s.loss (f.val z.1) z.2).toENNReal ∂(dataLaw s)

theorem ennBayesRisk_le_ennRisk [MeasurableSpace O] (s : Setup X Y O Θ U T D) (θ : Θ)
    (hmeas : Measurable (s.model θ)) :
    ennBayesRisk s ≤ ennRisk s θ :=
  iInf_le (fun f : {f : X → O // Measurable f} =>
    ∫⁻ z, (s.loss (f.val z.1) z.2).toENNReal ∂(dataLaw s)) ⟨s.model θ, hmeas⟩

theorem ennBayesRisk_le_ennClassRisk [MeasurableSpace O] (s : Setup X Y O Θ U T D)
    (hmeas : ∀ θ, Measurable (s.model θ)) :
    ennBayesRisk s ≤ ennClassRisk s :=
  le_iInf fun θ => ennBayesRisk_le_ennRisk s θ (hmeas θ)

/-- Zero-loss empirical variety `M_S = {θ | R̂_d(θ) = 0}`. -/
def zeroEmpLossSet (s : Setup X Y O Θ U T D) {n : ℕ} (d : Fin n → X × Y) : Set Θ :=
  {θ | ennEmpRisk s d θ = 0}

/-- Global empirical-minimizer variety `{θ | R̂_d(θ) = inf_{θ'} R̂_d(θ')}`. -/
def empMinSet (s : Setup X Y O Θ U T D) {n : ℕ} (d : Fin n → X × Y) : Set Θ :=
  {θ | ennEmpRisk s d θ = ⨅ θ' : Θ, ennEmpRisk s d θ'}

/-- Zero-loss population variety `M_ρ = {θ | R(θ) = 0}`. -/
def zeroPopLossSet (s : Setup X Y O Θ U T D) : Set Θ :=
  {θ | ennRisk s θ = 0}

/-- Every interpolating parameter (`ennEmpRisk = 0`) is a global empirical minimizer. -/
theorem zeroEmpLossSet_subset_empMinSet (s : Setup X Y O Θ U T D) {n : ℕ}
    (d : Fin n → X × Y) : zeroEmpLossSet s d ⊆ empMinSet s d := by
  intro θ hθ
  change ennEmpRisk s d θ = ⨅ θ' : Θ, ennEmpRisk s d θ'
  have hle : (⨅ θ' : Θ, ennEmpRisk s d θ') ≤ ennEmpRisk s d θ := iInf_le _ θ
  rw [hθ] at hle ⊢
  exact (le_antisymm hle bot_le).symm

/-- Joint law of `(dataset, trained_params)` at time `t : T` (supports both discrete `ℕ` and
continuous `ℝ≥0` time domains!). -/
def learningLaw [MeasurableSpace Θ]
    (s : Setup X Y O Θ U T D) (t : T) : Measure (D × Θ) :=
  s.sampling.bind fun d => (s.algorithm.paramLaw d t).map (Prod.mk d)

/-- `learningLaw s t` is a probability measure whenever `s.WellPosed` holds. -/
theorem isProbabilityMeasure_learningLaw [MeasurableSpace Θ]
    (s : Setup X Y O Θ U T D) (hwp : s.WellPosed) (t : T) :
    IsProbabilityMeasure (learningLaw s t) := by
  have hprobS : IsProbabilityMeasure s.sampling := hwp.prob_sampling
  have hmeas_map : AEMeasurable (fun d : D => (s.algorithm.paramLaw d t).map (Prod.mk d))
      s.sampling := by
    have hmeas_param : Measurable (fun d : D => s.algorithm.paramLaw d t) := by
      unfold Objects.Optimizer.Algorithm.paramLaw
      exact (Measure.measurable_map _ hwp.meas_params).comp (hwp.meas_stateLaw t)
    let κ : ProbabilityTheory.Kernel D Θ := {
      toFun := fun d => s.algorithm.paramLaw d t
      measurable' := hmeas_param
    }
    have : IsMarkovKernel κ := ⟨fun d => hwp.isProbabilityMeasure_paramLaw d t⟩
    refine Measurable.aemeasurable ?_
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have happly : (fun d : D => ((s.algorithm.paramLaw d t).map (Prod.mk d)) A) =
        fun d : D => ∫⁻ θ, A.indicator (fun _ => (1 : ℝ≥0∞)) (d, θ) ∂(κ d) := by
      funext d
      rw [Measure.map_apply measurable_prodMk_left hA,
        ← lintegral_indicator_one (measurable_prodMk_left hA)]
      rfl
    rw [happly]
    have hind : Measurable (fun p : D × Θ => A.indicator (fun _ => (1 : ℝ≥0∞)) p) :=
      measurable_const.indicator hA
    exact hind.lintegral_kernel_prod_right' (κ := κ)
  constructor
  rw [learningLaw, Measure.bind_apply MeasurableSet.univ hmeas_map]
  have h1 : ∀ d : D, ((s.algorithm.paramLaw d t).map (Prod.mk d)) Set.univ = 1 := by
    intro d
    have : IsProbabilityMeasure (s.algorithm.paramLaw d t) := hwp.isProbabilityMeasure_paramLaw d t
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  simp [h1]

/-- `ℝ≥0∞`-valued excess risk `R(θ) - R*`. -/
def ennExcessRisk [MeasurableSpace O] (s : Setup X Y O Θ U T D) (θ : Θ) : ℝ≥0∞ :=
  ennRisk s θ - ennBayesRisk s

/-- `ℝ≥0∞`-valued approximation error `inf_θ R(θ) - R*`. -/
def ennApproxError [MeasurableSpace O] (s : Setup X Y O Θ U T D) : ℝ≥0∞ :=
  ennClassRisk s - ennBayesRisk s

/-- `ℝ≥0∞`-valued empirical optimization error `R̂_d(θ) - inf_{θ'} R̂_d(θ')`. -/
def ennOptError (s : Setup X Y O Θ U T D) {n : ℕ} (d : Fin n → X × Y) (θ : Θ) : ℝ≥0∞ :=
  ennEmpRisk s d θ - (⨅ θ' : Θ, ennEmpRisk s d θ')

/-- Decoupled evaluation risk under a separate evaluation loss `evalLoss` (`Δ_eval`, e.g.,
training on cross-entropy while evaluating 0-1 classification error). -/
def evalEnnRisk (s : Setup X Y O Θ U T D) (evalLoss : O → Y → ℝ≥0∞) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, evalLoss (s.model θ z.1) z.2 ∂(dataLaw s)

theorem ennRisk_eq_evalEnnRisk (s : Setup X Y O Θ U T D) (θ : Θ) :
    ennRisk s θ = evalEnnRisk s (fun o y => (s.loss o y).toENNReal) θ := rfl

/-! ### Tier 0A: Posterior-Averaged Gibbs Risk & Bayes Predictive-Mean Risk (`S2-GAP-5`) -/

/-- Posterior-averaged Gibbs population risk `∫⁻ R(θ) dQ(θ)` in `ℝ≥0∞`. -/
def gibbsEnnRisk [MeasurableSpace Θ] (s : Setup X Y O Θ U T D) (Q : Measure Θ) : ℝ≥0∞ :=
  ∫⁻ θ, ennRisk s θ ∂Q

/-- Posterior-averaged Gibbs population risk `∫ R(θ) dQ(θ)` in `ℝ`. -/
def gibbsRealRisk [MeasurableSpace Θ] (s : Setup X Y O Θ U T D) (Q : Measure Θ) : ℝ :=
  ∫ θ, realRisk s θ ∂Q

/-- Posterior-averaged Gibbs empirical risk `∫⁻ R̂_d(θ) dQ(θ)` in `ℝ≥0∞`. -/
def gibbsEnnEmpRisk [MeasurableSpace Θ] (s : Setup X Y O Θ U T D) {n : ℕ}
    (d : Fin n → X × Y) (Q : Measure Θ) : ℝ≥0∞ :=
  ∫⁻ θ, ennEmpRisk s d θ ∂Q

/-- Posterior-averaged Gibbs empirical risk `∫ R̂_d(θ) dQ(θ)` in `ℝ`. -/
def gibbsRealEmpRisk [MeasurableSpace Θ] (s : Setup X Y O Θ U T D) {n : ℕ}
    (d : Fin n → X × Y) (Q : Measure Θ) : ℝ :=
  ∫ θ, realEmpRisk s d θ ∂Q

theorem gibbsEnnRisk_dirac [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (s : Setup X Y O Θ U T D) (θ : Θ) (hmeas : Measurable (ennRisk s)) :
    gibbsEnnRisk s (Measure.dirac θ) = ennRisk s θ := by
  unfold gibbsEnnRisk
  exact lintegral_dirac' θ hmeas

/-- **Bayes predictive-mean estimator** `x ↦ ∫ f_θ(x) dQ(θ)` (distinct from the randomized Gibbs
predictor, required for Watanabe singular learning theory and `ScaleInvariantPrior`). -/
def bayesPredictiveMean [NormedAddCommGroup O] [NormedSpace ℝ O] [MeasurableSpace Θ]
    (model : Θ → X → O) (Q : Measure Θ) (x : X) : O :=
  ∫ θ, model θ x ∂Q

/-- `ℝ≥0∞`-valued population risk of the Bayes predictive-mean estimator. -/
def bayesPredictiveEnnRisk [NormedAddCommGroup O] [NormedSpace ℝ O] [MeasurableSpace Θ]
    (s : Setup X Y O Θ U T D) (Q : Measure Θ) : ℝ≥0∞ :=
  ∫⁻ z, (s.loss (bayesPredictiveMean s.model Q z.1) z.2).toENNReal ∂(dataLaw s)

/-- `ℝ`-valued population risk of the Bayes predictive-mean estimator. -/
def bayesPredictiveRealRisk [NormedAddCommGroup O] [NormedSpace ℝ O] [MeasurableSpace Θ]
    (s : Setup X Y O Θ U T D) (Q : Measure Θ) : ℝ :=
  ∫ z, (s.loss (bayesPredictiveMean s.model Q z.1) z.2).toReal ∂(dataLaw s)

/-- **Jensen separation**: for any loss convex and continuous in its output on a closed convex set
`C`, the population risk of the Bayes predictive-mean estimator is at most the posterior-averaged
Gibbs population risk. -/
theorem bayesPredictiveRealRisk_le_gibbsRealRisk
    [NormedAddCommGroup O] [NormedSpace ℝ O] [CompleteSpace O] [MeasurableSpace Θ]
    (s : Setup X Y O Θ U T D) (Q : Measure Θ) [IsProbabilityMeasure Q]
    [SFinite (dataLaw s)] {C : Set O} (hC : IsClosed C)
    (hconv : ∀ y, ConvexOn ℝ C (fun o => (s.loss o y).toReal))
    (hcont : ∀ y, ContinuousOn (fun o => (s.loss o y).toReal) C)
    (hmem : ∀ x, ∀ᵐ θ ∂Q, s.model θ x ∈ C)
    (hmod_int : ∀ x, Integrable (fun θ => s.model θ x) Q)
    (hjoint_int : Integrable (fun p : (X × Y) × Θ => pointLossReal s p.2 p.1)
      ((dataLaw s).prod Q))
    (hpred_int : Integrable (fun z => (s.loss (bayesPredictiveMean s.model Q z.1) z.2).toReal)
      (dataLaw s)) :
    bayesPredictiveRealRisk s Q ≤ gibbsRealRisk s Q := by
  have hpoint : ∀ᵐ z ∂(dataLaw s),
      (s.loss (bayesPredictiveMean s.model Q z.1) z.2).toReal ≤
        ∫ θ, pointLossReal s θ z ∂Q := by
    filter_upwards [hjoint_int.prod_right_ae] with z hz
    exact (hconv z.2).map_integral_le (hcont z.2) hC (hmem z.1) (hmod_int z.1) hz
  have hswap : ∫ z, (∫ θ, pointLossReal s θ z ∂Q) ∂(dataLaw s) = gibbsRealRisk s Q := by
    unfold gibbsRealRisk realRisk StatLean.StatisticalLearning.risk
    exact integral_integral_swap hjoint_int
  rw [← hswap]
  exact integral_mono_ae hpred_int hjoint_int.integral_prod_left hpoint

/-! ### Tier 0B: Fixed-Design In-Sample Denoising MSE (`S2-GAP-4`) -/

/-- In-sample denoising MSE `(1/n) ∑ᵢ (pred(xᵢ) - f*(xᵢ))²` on fixed design `xs : Fin n → X`. -/
def inSampleDenoisingMSE {X' : Type*} {n : ℕ}
    (xs : Fin n → X') (f_star pred : X' → ℝ) : ℝ :=
  if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, (pred (xs i) - f_star (xs i)) ^ 2

theorem inSampleDenoisingMSE_nonneg {X' : Type*} {n : ℕ}
    (xs : Fin n → X') (f_star pred : X' → ℝ) :
    0 ≤ inSampleDenoisingMSE xs f_star pred := by
  unfold inSampleDenoisingMSE
  split_ifs
  · exact le_rfl
  · positivity

/-- **Pythagorean excess-risk identity under mean-zero isotropic additive noise (`S2-GAP-4`)**:
for any fixed predictor `pred`, expected noisy empirical squared error over additive noise `ε ~ μ`
equals `inSampleDenoisingMSE xs f_star pred + σ²`. -/
theorem expected_noisy_empMSE_eq_denoising_add_var {X' : Type*} {n : ℕ}
    (hn : 0 < n) (xs : Fin n → X') (f_star pred : X' → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] (σ : ℝ)
    (hint1 : ∀ i : Fin n, Integrable (fun ε : EuclideanSpace ℝ (Fin n) => ε i) μ)
    (hmean : ∀ i : Fin n, ∫ ε, ε i ∂μ = 0)
    (hint2 : ∀ i : Fin n, Integrable (fun ε : EuclideanSpace ℝ (Fin n) => (ε i) ^ 2) μ)
    (hvar : ∀ i : Fin n, ∫ ε, (ε i) ^ 2 ∂μ = σ ^ 2) :
    ∫ ε, ((n : ℝ)⁻¹ * ∑ i : Fin n, (pred (xs i) - (f_star (xs i) + ε i)) ^ 2) ∂μ =
      inSampleDenoisingMSE xs f_star pred + σ ^ 2 := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hterm_eq : ∀ (i : Fin n) (ε : EuclideanSpace ℝ (Fin n)),
      (pred (xs i) - (f_star (xs i) + ε i)) ^ 2 =
        (pred (xs i) - f_star (xs i)) ^ 2 -
          (2 * (pred (xs i) - f_star (xs i))) * ε i + (ε i) ^ 2 := by
    intro i ε
    ring
  have hterm_int : ∀ i : Fin n,
      Integrable (fun ε : EuclideanSpace ℝ (Fin n) =>
        (pred (xs i) - (f_star (xs i) + ε i)) ^ 2) μ := by
    intro i
    have heq : (fun ε : EuclideanSpace ℝ (Fin n) =>
        (pred (xs i) - (f_star (xs i) + ε i)) ^ 2) =
        fun ε => ((pred (xs i) - f_star (xs i)) ^ 2 -
          (2 * (pred (xs i) - f_star (xs i))) * ε i) + (ε i) ^ 2 :=
      funext (hterm_eq i)
    rw [heq]
    exact ((integrable_const _).sub ((hint1 i).const_mul _)).add (hint2 i)
  have hterm_val : ∀ i : Fin n,
      ∫ ε, (pred (xs i) - (f_star (xs i) + ε i)) ^ 2 ∂μ =
        (pred (xs i) - f_star (xs i)) ^ 2 + σ ^ 2 := by
    intro i
    have heq : (fun ε : EuclideanSpace ℝ (Fin n) =>
        (pred (xs i) - (f_star (xs i) + ε i)) ^ 2) =
        fun ε => ((pred (xs i) - f_star (xs i)) ^ 2 -
          (2 * (pred (xs i) - f_star (xs i))) * ε i) + (ε i) ^ 2 :=
      funext (hterm_eq i)
    have h1int : Integrable (fun _ : EuclideanSpace ℝ (Fin n) =>
        (pred (xs i) - f_star (xs i)) ^ 2) μ := integrable_const _
    have h2int : Integrable (fun ε : EuclideanSpace ℝ (Fin n) =>
        (2 * (pred (xs i) - f_star (xs i))) * ε i) μ := (hint1 i).const_mul _
    have h12int : Integrable (fun ε : EuclideanSpace ℝ (Fin n) =>
        (pred (xs i) - f_star (xs i)) ^ 2 -
          (2 * (pred (xs i) - f_star (xs i))) * ε i) μ := h1int.sub h2int
    rw [heq, integral_add h12int (hint2 i), integral_sub h1int h2int,
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean i, mul_zero,
      sub_zero, hvar i]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hterm_int i)]
  simp_rw [hterm_val, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  simp only [inSampleDenoisingMSE, hn0, ↓reduceIte]
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

/-! ### Tier 0C: Online Regret & Empirical-Process Complexity Observables (`S2-GAP-11`) -/

/-- Realized `T`-round adversarial online regret on `AdvOnlineSetup`. -/
def seqRegret {X' Y' O' Θ' : Type*} (s : AdvOnlineSetup X' Y' O' Θ')
    (learner : (t : ℕ) → (Fin t → X' × Y') → Θ') (T' : ℕ) (seq : Fin T' → X' × Y') (θ : Θ') : ℝ :=
  (∑ t : Fin T',
    (s.loss (s.model (learner t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩))
      (seq t).1) (seq t).2).toReal) -
    ∑ t : Fin T', (s.loss (s.model θ (seq t).1) (seq t).2).toReal

/-- Worst-case `T`-round adversarial regret in `ℝ≥0∞`. -/
def worstCaseRegret {X' Y' O' Θ' : Type*} (s : AdvOnlineSetup X' Y' O' Θ')
    (learner : (t : ℕ) → (Fin t → X' × Y') → Θ') (T' : ℕ) : ℝ≥0∞ :=
  ⨆ (seq ∈ s.admissibleSeqs T') (θ ∈ s.comparatorClass),
    ENNReal.ofReal (seqRegret s learner T' seq θ)

/-- Minimax `T`-round adversarial regret over a learner class `𝒜`. -/
def minimaxRegret {X' Y' O' Θ' : Type*} (s : AdvOnlineSetup X' Y' O' Θ')
    (𝒜 : Set ((t : ℕ) → (Fin t → X' × Y') → Θ')) (T' : ℕ) : ℝ≥0∞ :=
  ⨅ A ∈ 𝒜, worstCaseRegret s A T'

theorem minimaxRegret_anti {X' Y' O' Θ' : Type*} (s : AdvOnlineSetup X' Y' O' Θ')
    {𝒜₁ 𝒜₂ : Set ((t : ℕ) → (Fin t → X' × Y') → Θ')} (hsub : 𝒜₁ ⊆ 𝒜₂) (T' : ℕ) :
    minimaxRegret s 𝒜₂ T' ≤ minimaxRegret s 𝒜₁ T' :=
  biInf_mono hsub

/-- Empirical Rademacher complexity of `s`'s loss class on dataset `d` (reusing `StatsMLlib`). -/
def empRademacher (s : Setup X Y O Θ U T D) {n : ℕ} (d : Fin n → X × Y) : ℝ :=
  empiricalRademacherComplexity n (pointLossReal s) d

/-- Truncated Dudley entropy integral of `s`'s empirical loss class on dataset `d` over `(α, D_rad]`
(reusing `StatsMLlib`'s `EmpiricalFunctionSpace` and `entropyIntegralTrunc`). -/
def dudleyIntegral (s : Setup X Y O Θ U T D) {n : ℕ} (d : Fin n → X × Y)
    (α D_rad : ℝ) : ℝ :=
  entropyIntegralTrunc
    (Set.univ : Set (EmpiricalProcess.FunctionClass.EmpiricalFunctionSpace (pointLossReal s) d))
    α D_rad

theorem dudleyIntegral_nonneg (s : Setup X Y O Θ U T D) {n : ℕ} (d : Fin n → X × Y)
    (α D_rad : ℝ) : 0 ≤ dudleyIntegral s d α D_rad :=
  ENNReal.toReal_nonneg

/-! ### Tier 0D: Input/Embedding Perturbation Threat Models & Certified Radius (`S2-GAP-8`) -/

/-- Pointwise input/embedding perturbation threat model `perturb : X → Set X` containing `x`. -/
structure ThreatModel (X' : Type*) where
  perturb : X' → Set X'
  self_mem : ∀ x, x ∈ perturb x

/-- Closed metric ball threat model `B̄_r(x)` in a `[PseudoMetricSpace X']`. -/
def ThreatModel.ball {X' : Type*} [PseudoMetricSpace X'] (r : ℝ) (hr : 0 ≤ r) :
    ThreatModel X' where
  perturb := fun x => Metric.closedBall x r
  self_mem := fun _ => Metric.mem_closedBall_self hr

/-- Closed extended-metric ball threat model `B̄_r(x)` in a `[PseudoEMetricSpace X']`. -/
def ThreatModel.eball {X' : Type*} [PseudoEMetricSpace X'] (r : ℝ≥0∞) :
    ThreatModel X' where
  perturb := fun x => Metric.closedEBall x r
  self_mem := fun _ => Metric.mem_closedEBall_self

/-- Adversarial worst-case pointwise loss under threat model `tm`. -/
def advPointLossENN (s : Setup X Y O Θ U T D) (tm : ThreatModel X) (θ : Θ) (z : X × Y) : ℝ≥0∞ :=
  ⨆ x' ∈ tm.perturb z.1, pointLossENN s θ (x', z.2)

/-- Population adversarial risk under threat model `tm`. -/
def advEnnRisk (s : Setup X Y O Θ U T D) (tm : ThreatModel X) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, advPointLossENN s tm θ z ∂(dataLaw s)

theorem pointLossENN_le_advPointLossENN (s : Setup X Y O Θ U T D) (tm : ThreatModel X)
    (θ : Θ) (z : X × Y) :
    pointLossENN s θ z ≤ advPointLossENN s tm θ z :=
  le_biSup (fun x' => pointLossENN s θ (x', z.2)) (tm.self_mem z.1)

/-- Standard population risk is always bounded above by adversarial population risk. -/
theorem ennRisk_le_advEnnRisk (s : Setup X Y O Θ U T D) (tm : ThreatModel X) (θ : Θ) :
    ennRisk s θ ≤ advEnnRisk s tm θ :=
  lintegral_mono fun z => pointLossENN_le_advPointLossENN s tm θ z

/-- Certified perturbation radius around `x` in any `[PseudoEMetricSpace X']`. -/
def certifiedRadius {X' O' Y' : Type*} [PseudoEMetricSpace X']
    (pred : X' → O') (correct : O' → Y' → Prop) (x : X') (y : Y') : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0∞) (_ : ∀ x' ∈ Metric.closedEBall x r, correct (pred x') y), r

theorem le_certifiedRadius {X' O' Y' : Type*} [PseudoEMetricSpace X']
    {pred : X' → O'} {correct : O' → Y' → Prop} {x : X'} {y : Y'} {r : ℝ≥0∞}
    (h : ∀ x' ∈ Metric.closedEBall x r, correct (pred x') y) :
    r ≤ certifiedRadius pred correct x y :=
  le_biSup (fun r' : ℝ≥0∞ => r') h

/-- Certified perturbation radius in an embedding space `E'` (supports discrete-token embedding
robustness such as modular-arithmetic embedding perturbations). -/
def embeddedCertifiedRadius {X' E' O' Y' : Type*} [PseudoEMetricSpace E']
    (embed : X' → E') (head : E' → O') (correct : O' → Y' → Prop) (x : X') (y : Y') : ℝ≥0∞ :=
  certifiedRadius head correct (embed x) y

end MeasureOnly

/-! ## Tier 1: Smooth & Clarke Subdifferential Calculus (Zero ReLU-Kink Junk `0`!) -/

section SmoothAndClarke

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Certified first-order gradient relation (`Mathlib.Analysis.Calculus.Gradient.Basic`). -/
abbrev HasParamGrad (L : E → ℝ) (g : E) (θ : E) : Prop :=
  HasGradientAt L g θ

/-- Anti-junk `Option`-valued gradient: returns `none` at non-differentiable kinks (such as ReLU
at `0`), NEVER silently returning Mathlib's junk `0`. -/
def paramGrad? (L : E → ℝ) (θ : E) : Option E :=
  by classical exact if DifferentiableAt ℝ L θ then some (gradient L θ) else none

theorem paramGrad?_eq_some_iff (L : E → ℝ) (θ g : E) :
    paramGrad? L θ = some g ↔ HasParamGrad L g θ := by
  classical
  unfold paramGrad?
  split_ifs with hd
  · constructor
    · intro h
      have hEq : gradient L θ = g := Option.some.inj h
      rw [← hEq]
      exact hd.hasGradientAt
    · intro hg
      exact congrArg some hg.gradient
  · constructor
    · intro h
      cases h
    · intro hg
      exact absurd hg.differentiableAt hd

theorem paramGrad?_eq_none_of_not_diff {L : E → ℝ} {θ : E} (h : ¬ DifferentiableAt ℝ L θ) :
    paramGrad? L θ = none := by
  classical
  simp [paramGrad?, h]

/-- Explicit anti-junk witness: ReLU at `0` yields `none`, NOT `some 0`. -/
theorem paramGrad?_relu_zero : paramGrad? (fun x : ℝ => max (0 : ℝ) x) 0 = none := by
  apply paramGrad?_eq_none_of_not_diff
  intro hd
  have hderiv : HasDerivAt (fun x : ℝ => max (0 : ℝ) x) (deriv (fun x : ℝ => max (0 : ℝ) x) 0) 0 :=
    hd.hasDerivAt
  have hright : HasDerivWithinAt (fun x : ℝ => max (0 : ℝ) x) 1 (Set.Ici (0 : ℝ)) 0 := by
    have h1 : HasDerivWithinAt (fun x : ℝ => x) 1 (Set.Ici (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
    refine h1.congr (fun x hx => ?_) (by simp)
    exact max_eq_right hx
  have hleft : HasDerivWithinAt (fun x : ℝ => max (0 : ℝ) x) 0 (Set.Iic (0 : ℝ)) 0 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic (0 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
    refine h0.congr (fun x hx => ?_) (by simp)
    exact max_eq_left hx
  have eq1 : deriv (fun x : ℝ => max (0 : ℝ) x) 0 = 1 :=
    (hderiv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  have eq0 : deriv (fun x : ℝ => max (0 : ℝ) x) 0 = 0 :=
    (hderiv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ)))
  linarith

/-- **Clarke generalized directional derivative** in `EReal` (unconditionally well-defined):
`L°(θ; v) := limsup_{y → θ, t ↓ 0} (L(y + t v) - L(y)) / t`. -/
def clarkeDirDeriv (L : E → ℝ) (θ v : E) : EReal :=
  Filter.limsup
    (fun p : E × ℝ => (((L (p.1 + p.2 • v) - L p.1) / p.2 : ℝ) : EReal))
    (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ))

/-- **Clarke subdifferential** `∂^C L(θ) = {g ∈ E | ∀ v, ⟨g, v⟩ ≤ L°(θ; v)}`. -/
def clarkeSubdiff (L : E → ℝ) (θ : E) : Set E :=
  {g : E | ∀ v : E, ((⟪g, v⟫_ℝ : ℝ) : EReal) ≤ clarkeDirDeriv L θ v}

/-- **Bouligand (limiting) subdifferential** via gradients at nearby differentiability points. -/
def bouligandSubdiff (L : E → ℝ) (θ : E) : Set E :=
  {g : E | ∃ u : ℕ → E,
    Tendsto u atTop (𝓝 θ) ∧
    (∀ k, DifferentiableAt ℝ L (u k)) ∧
    Tendsto (fun k => gradient L (u k)) atTop (𝓝 g)}

/-- Closed convex hull of Bouligand subdifferential (`∂^B_conv L(θ) ⊆ ∂^C L(θ)`). -/
def clarkeLimitingSubdiff (L : E → ℝ) (θ : E) : Set E :=
  closure (convexHull ℝ (bouligandSubdiff L θ))

/-- Clarke stationarity predicate `0 ∈ ∂^C L(θ)` (proper first-order optimality for ReLU nets). -/
def IsClarkeStationary (L : E → ℝ) (θ : E) : Prop :=
  (0 : E) ∈ clarkeSubdiff L θ

omit [CompleteSpace E] in
/-- Convexity of the Clarke subdifferential (unconditional for every `L : E → ℝ`). -/
theorem clarkeSubdiff_convex (L : E → ℝ) (θ : E) : Convex ℝ (clarkeSubdiff L θ) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab v
  have hlin : ⟪a • g₁ + b • g₂, v⟫_ℝ = a * ⟪g₁, v⟫_ℝ + b * ⟪g₂, v⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hlin]
  have hle : a * ⟪g₁, v⟫_ℝ + b * ⟪g₂, v⟫_ℝ ≤ max ⟪g₁, v⟫_ℝ ⟪g₂, v⟫_ℝ := by
    have h1 : a * ⟪g₁, v⟫_ℝ ≤ a * max ⟪g₁, v⟫_ℝ ⟪g₂, v⟫_ℝ :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : b * ⟪g₂, v⟫_ℝ ≤ b * max ⟪g₁, v⟫_ℝ ⟪g₂, v⟫_ℝ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    calc
      a * ⟪g₁, v⟫_ℝ + b * ⟪g₂, v⟫_ℝ
          ≤ a * max ⟪g₁, v⟫_ℝ ⟪g₂, v⟫_ℝ + b * max ⟪g₁, v⟫_ℝ ⟪g₂, v⟫_ℝ := add_le_add h1 h2
      _ = (a + b) * max ⟪g₁, v⟫_ℝ ⟪g₂, v⟫_ℝ := by ring
      _ = max ⟪g₁, v⟫_ℝ ⟪g₂, v⟫_ℝ := by rw [hab, one_mul]
  by_cases h12 : ⟪g₁, v⟫_ℝ ≤ ⟪g₂, v⟫_ℝ
  · rw [max_eq_right h12] at hle
    exact (EReal.coe_le_coe_iff.mpr hle).trans (hg₂ v)
  · rw [max_eq_left (le_of_not_ge h12)] at hle
    exact (EReal.coe_le_coe_iff.mpr hle).trans (hg₁ v)

omit [CompleteSpace E] in
/-- Closedness of the Clarke subdifferential (unconditional for every `L : E → ℝ`). -/
theorem clarkeSubdiff_isClosed (L : E → ℝ) (θ : E) : IsClosed (clarkeSubdiff L θ) := by
  have heq : clarkeSubdiff L θ =
      ⋂ v : E, {g : E | ((⟪g, v⟫_ℝ : ℝ) : EReal) ≤ clarkeDirDeriv L θ v} := by
    ext g
    simp [clarkeSubdiff]
  rw [heq]
  refine isClosed_iInter fun v => ?_
  have hcont : Continuous (fun g : E => ((⟪g, v⟫_ℝ : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_id.inner continuous_const)
  exact isClosed_le hcont continuous_const

/-- Every Fréchet gradient belongs to the Clarke subdifferential. -/
theorem mem_clarkeSubdiff_of_hasParamGrad {L : E → ℝ} {g θ : E} (h : HasParamGrad L g θ) :
    g ∈ clarkeSubdiff L θ := by
  intro v
  have hF : (pure θ ×ˢ 𝓝[>] (0 : ℝ)) ≤ (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) :=
    Filter.prod_mono (pure_le_nhds θ) le_rfl
  have hdir : HasDerivAt (fun t : ℝ => L (θ + t • v)) ⟪g, v⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
      have hsm : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const v
      simpa using hsm.const_add θ
    have hfu : HasFDerivAt L ((InnerProductSpace.toDual ℝ E) g) (θ + (0 : ℝ) • v) := by
      simpa using h.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => L (θ + t • v)) ((InnerProductSpace.toDual ℝ E) g v) 0 :=
      hfu.comp_hasDerivAt (0 : ℝ) hline
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have htend_real : Tendsto (fun t : ℝ => (L (θ + t • v) - L θ) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪g, v⟫_ℝ) := by
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (L (θ + (0 + t) • v) - L (θ + (0 : ℝ) • v)))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, v⟫_ℝ) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hdir).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht))
    simpa [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul] using hslope
  have htend_ereal : Tendsto
      (fun p : E × ℝ => (((L (p.1 + p.2 • v) - L p.1) / p.2 : ℝ) : EReal))
      (pure θ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ((⟪g, v⟫_ℝ : ℝ) : EReal)) := by
    have h1 : Tendsto (fun t : ℝ => (((L (θ + t • v) - L θ) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((⟪g, v⟫_ℝ : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp htend_real
    have hprod : (pure θ ×ˢ 𝓝[>] (0 : ℝ)) = Filter.map (Prod.mk θ) (𝓝[>] (0 : ℝ)) := by
      rw [Filter.pure_prod]
    rw [hprod, Filter.tendsto_map'_iff]
    exact h1
  have hlimsup_eq : Filter.limsup
      (fun p : E × ℝ => (((L (p.1 + p.2 • v) - L p.1) / p.2 : ℝ) : EReal))
      (pure θ ×ˢ 𝓝[>] (0 : ℝ)) = ((⟪g, v⟫_ℝ : ℝ) : EReal) :=
    htend_ereal.limsup_eq
  rw [← hlimsup_eq]
  exact Filter.limsup_le_limsup_of_le hF

/-- At any strictly differentiable point, the Clarke subdifferential collapses to `{g}`. -/
theorem clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt {L : E → ℝ} {g θ : E}
    (h : HasStrictFDerivAt L (InnerProductSpace.toDual ℝ E g) θ) :
    clarkeSubdiff L θ = {g} := by
  have hdir_eq : ∀ v : E, clarkeDirDeriv L θ v = ((⟪g, v⟫_ℝ : ℝ) : EReal) := by
    intro v
    have h_o : (fun p : E × ℝ => L (p.1 + p.2 • v) - L p.1 - ⟪g, p.2 • v⟫_ℝ) =o[𝓝 (θ, (0 : ℝ))]
        (fun p : E × ℝ => p.2 • v) := by
      have hmap : Tendsto (fun p : E × ℝ => (p.1 + p.2 • v, p.1)) (𝓝 (θ, (0 : ℝ))) (𝓝 (θ, θ)) := by
        have hc : Continuous (fun p : E × ℝ => (p.1 + p.2 • v, p.1)) :=
          (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
        simpa using (hc.continuousAt (x := (θ, (0 : ℝ)))).tendsto
      have hcomp := h.isLittleO.comp_tendsto hmap
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have htend_real : Tendsto (fun p : E × ℝ => (L (p.1 + p.2 • v) - L p.1) / p.2)
        (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ⟪g, v⟫_ℝ) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      by_cases hv : v = 0
      · subst hv
        filter_upwards [Filter.prod_mem_prod Filter.univ_mem self_mem_nhdsWithin] with p _
        simp [hε]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hsmall := h_o.bound (div_pos hε (mul_pos two_pos hv_pos))
        have hle_nhds : (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) ≤ 𝓝 (θ, (0 : ℝ)) := by
          rw [nhds_prod_eq]
          exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
        filter_upwards [hle_nhds hsmall,
          Filter.prod_mem_prod Filter.univ_mem self_mem_nhdsWithin] with p hp hpos
        have ht : 0 < p.2 := hpos.2
        have ht_ne : p.2 ≠ 0 := ne_of_gt ht
        rw [Real.dist_eq]
        have hdiff : (L (p.1 + p.2 • v) - L p.1) / p.2 - ⟪g, v⟫_ℝ =
            (L (p.1 + p.2 • v) - L p.1 - ⟪g, p.2 • v⟫_ℝ) / p.2 := by
          rw [real_inner_smul_right]
          field_simp [ht_ne]
        rw [hdiff, abs_div, abs_of_pos ht]
        have hnorm : ‖p.2 • v‖ = p.2 * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        rw [Real.norm_eq_abs, hnorm] at hp
        have hdiv : |L (p.1 + p.2 • v) - L p.1 - ⟪g, p.2 • v⟫_ℝ| / p.2 ≤ ε / 2 := by
          rw [div_le_iff₀ ht]
          calc
            |L (p.1 + p.2 • v) - L p.1 - ⟪g, p.2 • v⟫_ℝ|
                ≤ ε / (2 * ‖v‖) * (p.2 * ‖v‖) := hp
            _ = (ε / 2) * p.2 := by field_simp [ne_of_gt hv_pos]
        linarith
    exact ((continuous_coe_real_ereal.tendsto _).comp htend_real).limsup_eq
  ext g'
  simp only [clarkeSubdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, hdir_eq, EReal.coe_le_coe_iff]
  constructor
  · intro hle
    have hnorm0 : ⟪g' - g, g' - g⟫_ℝ ≤ 0 := by
      rw [inner_sub_left]
      linarith [hle (g' - g)]
    have hsq0 : ‖g' - g‖ ^ 2 ≤ 0 := by
      rwa [← real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
  · intro heq v
    rw [heq]

/-- Exact Clarke subdifferential of ReLU at its kink `0`: `∂^C ReLU(0) = [0, 1]`. -/
theorem clarkeSubdiff_relu_zero :
    clarkeSubdiff (fun x : ℝ => max (0 : ℝ) x) 0 = Set.Icc (0 : ℝ) 1 := by
  have hdir : ∀ v : ℝ,
      clarkeDirDeriv (fun x : ℝ => max (0 : ℝ) x) 0 v = ((max (0 : ℝ) v : ℝ) : EReal) := by
    intro v
    apply le_antisymm
    · -- Upper bound: for all `y` and `t > 0`, `(max 0 (y + t v) - max 0 y) / t ≤ max 0 v`.
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem self_mem_nhdsWithin] with p hp
      have ht : 0 < p.2 := hp.2
      rw [EReal.coe_le_coe_iff, div_le_iff₀ ht]
      have h1 : max (0 : ℝ) (p.1 + p.2 * v) ≤ max (0 : ℝ) p.1 + max (0 : ℝ) (p.2 * v) := by
        apply max_le
        · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
        · exact add_le_add (le_max_right _ _) (le_max_right _ _)
      have h2 : max (0 : ℝ) (p.2 * v) = p.2 * max (0 : ℝ) v := by
        by_cases hv : 0 ≤ v
        · rw [max_eq_right hv, max_eq_right (mul_nonneg ht.le hv)]
        · push Not at hv
          rw [max_eq_left hv.le, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht.le hv.le), mul_zero]
      simp only [smul_eq_mul]
      linarith
    · -- Lower bound: witness a concrete path inside `𝓝 0 ×ˢ 𝓝[>] 0` attaining `max 0 v`.
      let q : ℝ × ℝ → EReal :=
        fun p => (((max (0 : ℝ) (p.1 + p.2 • v) - max (0 : ℝ) p.1) / p.2 : ℝ) : EReal)
      change ((max (0 : ℝ) v : ℝ) : EReal) ≤ Filter.limsup q (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      by_cases hv : 0 ≤ v
      · have hmax : max (0 : ℝ) v = v := max_eq_right hv
        rw [hmax]
        have hmap : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk tendsto_id
        have hconst : (q ∘ fun t : ℝ => (t, t)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => ((v : ℝ) : EReal) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : (0 : ℝ) < t := ht
          have h1 : 0 ≤ t + t * v := by nlinarith
          simp only [q, Function.comp_apply, smul_eq_mul, max_eq_right h1, max_eq_right ht'.le]
          have hcalc : (t + t * v - t) / t = v := by
            field_simp [ne_of_gt ht']
            ring
          rw [hcalc]
        have htend : Tendsto (q ∘ fun t : ℝ => (t, t)) (𝓝[>] (0 : ℝ)) (𝓝 ((v : ℝ) : EReal)) :=
          tendsto_const_nhds.congr' (hconst.mono fun _ ht => ht.symm)
        exact htend.limsup_eq.symm.trans_le (hmap.limsup_comp_le_limsup (u := q))
      · push Not at hv
        have hmax : max (0 : ℝ) v = 0 := max_eq_left hv.le
        rw [hmax]
        have hmap : Tendsto (fun t : ℝ => (-t, t)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
          have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
            have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            simpa using hid.neg
          exact hneg.prodMk tendsto_id
        have hconst : (q ∘ fun t : ℝ => (-t, t)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => ((0 : ℝ) : EReal) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : (0 : ℝ) < t := ht
          have h1 : -t + t * v ≤ 0 := by nlinarith
          have h2 : -t ≤ 0 := by linarith
          simp only [q, Function.comp_apply, smul_eq_mul, max_eq_left h1, max_eq_left h2]
          simp
        have htend : Tendsto (q ∘ fun t : ℝ => (-t, t)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : EReal)) :=
          tendsto_const_nhds.congr' (hconst.mono fun _ ht => ht.symm)
        exact htend.limsup_eq.symm.trans_le (hmap.limsup_comp_le_limsup (u := q))
  ext g
  simp only [clarkeSubdiff, Set.mem_ofPred_eq, Set.mem_Icc, hdir, EReal.coe_le_coe_iff,
    RCLike.inner_apply, conj_trivial]
  constructor
  · intro hle
    have h1 := hle 1
    have hm1 := hle (-1)
    simp only [one_mul, max_eq_right zero_le_one] at h1
    have hneg : max (0 : ℝ) (-1) = 0 := max_eq_left (by norm_num)
    rw [hneg] at hm1
    constructor <;> linarith
  · rintro ⟨hg0, hg1⟩ v
    by_cases hv : 0 ≤ v
    · rw [max_eq_right hv]
      nlinarith
    · push Not at hv
      rw [max_eq_left hv.le]
      nlinarith

/-- Every Bouligand limiting subgradient belongs to the Clarke subdifferential (unconditional). -/
theorem bouligandSubdiff_subset_clarkeSubdiff (L : E → ℝ) (θ : E) :
    bouligandSubdiff L θ ⊆ clarkeSubdiff L θ := by
  rintro g ⟨u, hu_tend, hu_diff, hg_tend⟩ v
  have hchoice : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / (k + 1 : ℝ) ∧
      |(L (u k + t • v) - L (u k)) / t - ⟪gradient L (u k), v⟫_ℝ| < 1 / (k + 1 : ℝ) := by
    intro k
    have hdir : HasDerivAt (fun t : ℝ => L (u k + t • v)) ⟪gradient L (u k), v⟫_ℝ 0 := by
      have hline : HasDerivAt (fun t : ℝ => u k + t • v) v 0 := by
        have hsm : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const v
        simpa using hsm.const_add (u k)
      have hfu : HasFDerivAt L ((InnerProductSpace.toDual ℝ E) (gradient L (u k)))
          (u k + (0 : ℝ) • v) := by
        simpa using (hu_diff k).hasGradientAt.hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ => L (u k + t • v))
          ((InnerProductSpace.toDual ℝ E) (gradient L (u k)) v) 0 :=
        hfu.comp_hasDerivAt (0 : ℝ) hline
      rwa [InnerProductSpace.toDual_apply_apply] at hcomp
    have hslope : Tendsto (fun t : ℝ => (L (u k + t • v) - L (u k)) / t) (𝓝[>] (0 : ℝ))
        (𝓝 ⟪gradient L (u k), v⟫_ℝ) := by
      have hs : Tendsto (fun t : ℝ => t⁻¹ • (L (u k + (0 + t) • v) - L (u k + (0 : ℝ) • v)))
          (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient L (u k), v⟫_ℝ) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp hdir).mono_left
          (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht))
      simpa [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul] using hs
    have hε : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / (k + 1 : ℝ) :=
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |(L (u k + t • v) - L (u k)) / t - ⟪gradient L (u k), v⟫_ℝ| < 1 / (k + 1 : ℝ) := by
      have hm := (Metric.tendsto_nhds.mp hslope) (1 / (k + 1 : ℝ)) hε
      filter_upwards [hm] with t ht
      simpa [Real.dist_eq] using ht
    exact (h1.and (h2.and h3)).exists
  choose t ht_pos ht_lt ht_err using hchoice
  have ht_tend : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ht_pos⟩
    refine squeeze_zero (fun k => (ht_pos k).le) (fun k => (ht_lt k).le) ?_
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hpair_tend : Tendsto (fun k => (u k, t k)) atTop (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) :=
    hu_tend.prodMk ht_tend
  have hinner_tend : Tendsto (fun k => ⟪gradient L (u k), v⟫_ℝ) atTop (𝓝 ⟪g, v⟫_ℝ) :=
    hg_tend.inner tendsto_const_nhds
  have hquot_tend : Tendsto (fun k => (L (u k + t k • v) - L (u k)) / t k) atTop (𝓝 ⟪g, v⟫_ℝ) := by
    have hdiff_tend : Tendsto (fun k => (L (u k + t k • v) - L (u k)) / t k - ⟪gradient L (u k), v⟫_ℝ)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun k : ℕ => 1 / (k + 1 : ℝ))
        (fun k => norm_nonneg _) (fun k => ?_) ?_
      · rw [Real.norm_eq_abs]
        exact (ht_err k).le
      · simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hsum := hdiff_tend.add hinner_tend
    simpa using hsum
  let q : E × ℝ → EReal := fun p => (((L (p.1 + p.2 • v) - L p.1) / p.2 : ℝ) : EReal)
  change ((⟪g, v⟫_ℝ : ℝ) : EReal) ≤ Filter.limsup q (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ))
  have htend_q : Tendsto (q ∘ fun k => (u k, t k)) atTop (𝓝 ((⟪g, v⟫_ℝ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hquot_tend
  exact htend_q.limsup_eq.symm.trans_le (hpair_tend.limsup_comp_le_limsup (u := q))

/-- The closed convex hull of the Bouligand subdifferential sits inside the Clarke subdifferential. -/
theorem clarkeLimitingSubdiff_subset_clarkeSubdiff (L : E → ℝ) (θ : E) :
    clarkeLimitingSubdiff L θ ⊆ clarkeSubdiff L θ :=
  closure_minimal
    (convexHull_min (bouligandSubdiff_subset_clarkeSubdiff L θ) (clarkeSubdiff_convex L θ))
    (clarkeSubdiff_isClosed L θ)

/-- **Nonemptiness of the Bouligand (hence Clarke) subdifferential for EVERY globally Lipschitz
loss on a finite-dimensional real inner-product space** (proved via Mathlib Rademacher's theorem
`LipschitzWith.ae_differentiableAt` + Heine–Borel compactness of the closed ball `B̄_K(0)`). -/
theorem bouligandSubdiff_nonempty_of_lipschitz [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {K : ℝ≥0} {L : E → ℝ} (hL : LipschitzWith K L) (θ : E) :
    (bouligandSubdiff L θ).Nonempty := by
  let w := Module.Basis.ofVectorSpace ℝ E
  have hae : ∀ᵐ x ∂w.addHaar, DifferentiableAt ℝ L x := hL.ae_differentiableAt
  have hdense : Dense {x : E | DifferentiableAt ℝ L x} :=
    MeasureTheory.Measure.dense_of_ae hae
  have hex : ∀ k : ℕ, ∃ x : E, x ∈ Metric.ball θ (1 / (k + 1 : ℝ)) ∧ DifferentiableAt ℝ L x := by
    intro k
    have hopen : IsOpen (Metric.ball θ (1 / (k + 1 : ℝ))) := Metric.isOpen_ball
    have hne : (Metric.ball θ (1 / (k + 1 : ℝ))).Nonempty :=
      Metric.nonempty_ball.mpr (by positivity)
    exact hdense.inter_open_nonempty _ hopen hne
  choose u hu_ball hu_diff using hex
  have hu_tend : Tendsto u atTop (𝓝 θ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => (Metric.mem_ball.mp (hu_ball k)).le) ?_
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hgrad_mem : ∀ k : ℕ, gradient L (u k) ∈ Metric.closedBall (0 : E) (K : ℝ) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have hfderiv : ‖fderiv ℝ L (u k)‖ ≤ (K : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v => ?_
      have hdir : HasDerivAt (fun t : ℝ => L (u k + t • v)) (fderiv ℝ L (u k) v) 0 := by
        have hline : HasDerivAt (fun t : ℝ => u k + t • v) v 0 := by
          have hsm : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
            (hasDerivAt_id (0 : ℝ)).smul_const v
          simpa using hsm.const_add (u k)
        have hfu : HasFDerivAt L (fderiv ℝ L (u k)) (u k + (0 : ℝ) • v) := by
          simpa using (hu_diff k).hasFDerivAt
        exact hfu.comp_hasDerivAt (0 : ℝ) hline
      have hslope : Tendsto (fun t : ℝ => ‖(L (u k + t • v) - L (u k)) / t‖)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ L (u k) v‖) := by
        have hs : Tendsto (fun t : ℝ => t⁻¹ • (L (u k + (0 + t) • v) - L (u k + (0 : ℝ) • v)))
            (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ L (u k) v)) :=
          (hasDerivAt_iff_tendsto_slope_zero.mp hdir).mono_left
            (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht))
        exact (continuous_norm.tendsto _).comp
          (by simpa [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul] using hs)
      refine le_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht', div_le_iff₀ ht']
      have hlip := hL.dist_le_mul (u k + t • v) (u k)
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht'] at hlip
      linarith
    have hgrad_norm : ‖gradient L (u k)‖ = ‖fderiv ℝ L (u k)‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hgrad_norm]
    exact hfderiv
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : E) (K : ℝ)).tendsto_subseq hgrad_mem
  exact ⟨g, u ∘ φ, hu_tend.comp hφ_mono.tendsto_atTop, fun k => hu_diff (φ k), hφ_tend⟩

/-- Certified second-order Hessian operator `H : E →L[ℝ] E` (zero junk when non-`C²`). -/
def HasParamHessian (L : E → ℝ) (H : E →L[ℝ] E) (θ : E) : Prop :=
  DifferentiableAt ℝ L θ ∧ HasFDerivAt (gradient L) H θ

/-- Anti-junk `Option`-valued Hessian operator (`none` whenever `L` or `∇L` fails to be
differentiable at `θ`). -/
def paramHessian? (L : E → ℝ) (θ : E) : Option (E →L[ℝ] E) := by
  classical
  exact if DifferentiableAt ℝ L θ ∧ DifferentiableAt ℝ (gradient L) θ then
    some (fderiv ℝ (gradient L) θ)
  else none

theorem paramHessian?_eq_some_iff (L : E → ℝ) (θ : E) (H : E →L[ℝ] E) :
    paramHessian? L θ = some H ↔ HasParamHessian L H θ := by
  classical
  unfold paramHessian? HasParamHessian
  split_ifs with hd
  · constructor
    · intro h
      have hEq : fderiv ℝ (gradient L) θ = H := Option.some.inj h
      rw [← hEq]
      exact ⟨hd.1, hd.2.hasFDerivAt⟩
    · rintro ⟨_, hH⟩
      exact congrArg some hH.fderiv
  · constructor
    · intro h
      cases h
    · rintro ⟨hd1, hH⟩
      exact absurd ⟨hd1, hH.differentiableAt⟩ hd

/-- Schwarz symmetry of the certified Hessian for `C²` losses (via `ContDiffAt.isSymmSndFDerivAt`). -/
theorem hasParamHessian_isSymmetric {L : E → ℝ} {H : E →L[ℝ] E} {θ : E}
    (hC2 : ContDiffAt ℝ 2 L θ) (hH : HasParamHessian L H θ) :
    H.toLinearMap.IsSymmetric := by
  have hsym : IsSymmSndFDerivAt ℝ L θ := hC2.isSymmSndFDerivAt (by norm_num)
  have hfd_fderiv : DifferentiableAt ℝ (fderiv ℝ L) θ :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let dualInv : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt (gradient L) (dualInv.comp (fderiv ℝ (fderiv ℝ L) θ)) θ := by
    change HasFDerivAt (dualInv ∘ fderiv ℝ L) _ θ
    exact dualInv.hasFDerivAt.comp θ hfd_fderiv.hasFDerivAt
  have hHeq : H = dualInv.comp (fderiv ℝ (fderiv ℝ L) θ) :=
    hH.2.unique hcomp
  intro v w
  have hinner : ∀ x y : E, ⟪H x, y⟫_ℝ = fderiv ℝ (fderiv ℝ L) θ x y := by
    intro x y
    rw [hHeq, comp_apply]
    change (InnerProductSpace.toDual ℝ E) ((InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fderiv ℝ L) θ x)) y = _
    rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]
  change ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ
  rw [hinner v w, real_inner_comm, hinner w v]
  exact hsym v w

/-- Coordinate-free top Rayleigh quotient `λ_max(H) = sup_{‖v‖ = 1} ⟨H v, v⟩` in `EReal`. -/
def rayleighTop (H : E →L[ℝ] E) : EReal :=
  ⨆ (v : E) (_ : ‖v‖ = 1), ((⟪H v, v⟫_ℝ : ℝ) : EReal)

/-- Certified local sharpness `λ_max(∇² L(θ))` (`none` when Hessian does not exist). -/
def sharpness? (L : E → ℝ) (θ : E) : Option EReal :=
  (paramHessian? L θ).map rayleighTop

omit [CompleteSpace E] in
/-- Bridge to Mathlib's `LinearMap.IsSymmetric.eigenvalues` on finite-dimensional `E` (`dim > 0`):
the top Rayleigh quotient equals the largest eigenvalue `eigenvalues ⟨0, hn⟩`. -/
theorem rayleighTop_eq_topEigenvalue [FiniteDimensional ℝ E] {H : E →L[ℝ] E}
    (hSym : H.toLinearMap.IsSymmetric) (hn : 0 < Module.finrank ℝ E) :
    rayleighTop H = ((hSym.eigenvalues rfl ⟨0, hn⟩ : ℝ) : EReal) := by
  let b := hSym.eigenvectorBasis rfl
  let μ : Fin (Module.finrank ℝ E) → ℝ := hSym.eigenvalues rfl
  apply le_antisymm
  · refine iSup₂_le fun v hv => ?_
    rw [EReal.coe_le_coe_iff]
    have hv_sum : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
    have hHv : H v = ∑ i, (μ i * ⟪b i, v⟫_ℝ) • b i := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have happ : H (b i) = μ i • b i := hSym.apply_eigenvectorBasis rfl i
      rw [happ, smul_smul, mul_comm]
    have hinner : ⟪H v, v⟫_ℝ = ∑ i, μ i * ⟪b i, v⟫_ℝ ^ 2 := by
      conv_lhs => rw [hHv]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left]
      ring
    have hnorm_sq : ∑ i, ⟪b i, v⟫_ℝ ^ 2 = 1 := by
      have hparseval : ∑ i, ‖⟪b i, v⟫_ℝ‖ ^ 2 = ‖v‖ ^ 2 := b.sum_sq_norm_inner_right v
      simp_rw [Real.norm_eq_abs, sq_abs] at hparseval
      rw [hparseval, hv, one_pow]
    have hanti : ∀ i, μ i ≤ μ ⟨0, hn⟩ := fun i =>
      hSym.eigenvalues_antitone rfl (show (⟨0, hn⟩ : Fin (Module.finrank ℝ E)) ≤ i from Nat.zero_le _)
    calc
      ⟪H v, v⟫_ℝ = ∑ i, μ i * ⟪b i, v⟫_ℝ ^ 2 := hinner
      _ ≤ ∑ i, μ ⟨0, hn⟩ * ⟪b i, v⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hanti i) (sq_nonneg _)
      _ = μ ⟨0, hn⟩ * ∑ i, ⟪b i, v⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = μ ⟨0, hn⟩ := by rw [hnorm_sq, mul_one]
  · let v₀ : E := b ⟨0, hn⟩
    have hv₀ : ‖v₀‖ = 1 := b.orthonormal.norm_eq_one ⟨0, hn⟩
    have hval : ⟪H v₀, v₀⟫_ℝ = μ ⟨0, hn⟩ := by
      have happ : H v₀ = μ ⟨0, hn⟩ • v₀ := hSym.apply_eigenvectorBasis rfl ⟨0, hn⟩
      rw [happ, real_inner_smul_left, real_inner_self_eq_norm_sq, hv₀]
      ring
    change ((μ ⟨0, hn⟩ : ℝ) : EReal) ≤ rayleighTop H
    rw [← hval]
    exact le_biSup (fun v : E => ((⟪H v, v⟫_ℝ : ℝ) : EReal)) hv₀

/-- Certified scalar Neural Tangent Kernel `Θ_θ(x, x') = ⟨∇_θ f(θ, x), ∇_θ f(θ, x')⟩`
(`none` at any non-differentiable kink, NEVER silently returning junk `0`). -/
def ntk? {X' : Type*} (f : E → X' → ℝ) (θ : E) (x x' : X') : Option ℝ :=
  match paramGrad? (fun w => f w x) θ, paramGrad? (fun w => f w x') θ with
  | some g₁, some g₂ => some ⟪g₁, g₂⟫_ℝ
  | _, _ => none

/-- Multi-output operator NTK `J₁ J₂† : F →L[ℝ] F` using `ContinuousLinearMap.adjoint`. -/
def operatorNTK {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (J₁ J₂ : E →L[ℝ] F) : F →L[ℝ] F :=
  J₁.comp J₂.adjoint

/-- Certified empirical NTK Gram matrix `K_{ij} = ⟨∇_θ f(θ, x_i), ∇_θ f(θ, x_j)⟩`. -/
def ntkGram {X' : Type*} {n : ℕ} (f : E → X' → ℝ) (θ : E) (xs : Fin n → X')
    (_hdiff : ∀ i, DifferentiableAt ℝ (fun w => f w (xs i)) θ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪gradient (fun w => f w (xs i)) θ, gradient (fun w => f w (xs j)) θ⟫_ℝ

/-- The empirical NTK Gram matrix is always positive semidefinite. -/
theorem ntkGram_posSemidef {X' : Type*} {n : ℕ} (f : E → X' → ℝ) (θ : E) (xs : Fin n → X')
    (hdiff : ∀ i, DifferentiableAt ℝ (fun w => f w (xs i)) θ) :
    (ntkGram f θ xs hdiff).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    dsimp only [ntkGram, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact real_inner_comm _ _
  · intro v
    have hquad : star v ⬝ᵥ (ntkGram f θ xs hdiff).mulVec v =
        ⟪∑ i : Fin n, v i • gradient (fun w => f w (xs i)) θ,
         ∑ j : Fin n, v j • gradient (fun w => f w (xs j)) θ⟫_ℝ := by
      simp only [dotProduct, Matrix.mulVec, ntkGram, Matrix.of_apply, star_trivial,
        sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (gradient (fun w => f w (xs j)) θ)]
      ring
    rw [hquad, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- Specialization of `paramGrad?` to concrete neural parameter packs `TensorPack ℝ ps`
via `Objects.Architecture.EuclideanPack`. -/
abbrev packParamGrad? {ps : List Spec.Shape} (L : TorchLean.TensorPack ℝ ps → ℝ)
    (p : TorchLean.TensorPack ℝ ps) : Option (TorchLean.TensorPack ℝ ps) :=
  paramGrad? L p

/-- Specialization of `clarkeSubdiff` to concrete neural parameter packs `TensorPack ℝ ps`. -/
abbrev packClarkeSubdiff {ps : List Spec.Shape} (L : TorchLean.TensorPack ℝ ps → ℝ)
    (p : TorchLean.TensorPack ℝ ps) : Set (TorchLean.TensorPack ℝ ps) :=
  clarkeSubdiff L p

/-- Specialization of `paramHessian?` to concrete neural parameter packs `TensorPack ℝ ps`. -/
abbrev packParamHessian? {ps : List Spec.Shape} (L : TorchLean.TensorPack ℝ ps → ℝ)
    (p : TorchLean.TensorPack ℝ ps) :
    Option (TorchLean.TensorPack ℝ ps →L[ℝ] TorchLean.TensorPack ℝ ps) :=
  paramHessian? L p

/-- Specialization of `sharpness?` to concrete neural parameter packs `TensorPack ℝ ps`. -/
abbrev packSharpness? {ps : List Spec.Shape} (L : TorchLean.TensorPack ℝ ps → ℝ)
    (p : TorchLean.TensorPack ℝ ps) : Option EReal :=
  sharpness? L p

/-- Specialization of `ntk?` to concrete neural parameter packs `TensorPack ℝ ps`. -/
abbrev packNTK? {X' : Type*} {ps : List Spec.Shape} (f : TorchLean.TensorPack ℝ ps → X' → ℝ)
    (p : TorchLean.TensorPack ℝ ps) (x x' : X') : Option ℝ :=
  ntk? f p x x'

/-- Specialization of `ntkGram` to concrete neural parameter packs `TensorPack ℝ ps`. -/
abbrev packNTKGram {X' : Type*} {n : ℕ} {ps : List Spec.Shape}
    (f : TorchLean.TensorPack ℝ ps → X' → ℝ) (p : TorchLean.TensorPack ℝ ps) (xs : Fin n → X')
    (hdiff : ∀ i, DifferentiableAt ℝ (fun w => f w (xs i)) p) : Matrix (Fin n) (Fin n) ℝ :=
  ntkGram f p xs hdiff

/-! ### Tier 1A: Anisotropic Smoothness, Tangent Linearization & Empirical Kernel Smoother (`S2-GAP-2, S2-GAP-4`) -/

/-- Coordinatewise `ℓ₁` gradient norm governing `UpdateAtom.signGD` (`S2-GAP-2`). -/
def l1GradNorm {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ :=
  ∑ i, |g i|

/-- Coordinatewise `ℓ₁` sharpness `∑ i, S i` governing `UpdateAtom.signGD` (`S2-GAP-2`). -/
def sharpnessL1 {ι : Type*} [Fintype ι] (S : ι → ℝ) : ℝ :=
  ∑ i, S i

/-- Coordinatewise anisotropic quadratic upper bound with sharpness vector `S : ι → ℝ` (`S2-GAP-2`). -/
def AnisotropicSmoothAt {ι : Type*} [Fintype ι] (L : EuclideanSpace ℝ ι → ℝ)
    (u g : EuclideanSpace ℝ ι) (S : ι → ℝ) : Prop :=
  ∀ η : ι → ℝ,
    L (WithLp.toLp 2 (fun i => u i - η i * g i)) ≤
      L u - ∑ i, η i * (g i) ^ 2 + (1 / 2) * ∑ i, S i * (η i) ^ 2 * (g i) ^ 2

/-- Preconditioned Polyak–Łojasiewicz inequality `∑ (g i)² / S i ≥ 2 μ_P (L u - floor)` (`S2-GAP-2`). -/
def PreconditionedPL {ι : Type*} [Fintype ι] (L : EuclideanSpace ℝ ι → ℝ)
    (S : ι → ℝ) (μ_P floor : ℝ) : Prop :=
  ∀ u g : EuclideanSpace ℝ ι, HasParamGrad L g u →
    2 * μ_P * (L u - floor) ≤ ∑ i, (g i) ^ 2 / S i

/-- First-order tangent-linearized scalar predictor `f_lin(θ₀, Δθ)(x) = f(θ₀, x) + ⟨∇_θ f(θ₀, x), Δθ⟩`
(`S2-GAP-4`). -/
def tangentLinearizedPredictor {X' : Type*} (f : E → X' → ℝ) (θ₀ Δθ : E) (x : X') : ℝ :=
  f θ₀ x + ⟪gradient (fun w => f w x) θ₀, Δθ⟫_ℝ

/-- First-order tangent-linearized vector predictor `f(θ₀, x) + Df(θ₀, x) Δθ` (`S2-GAP-4`). -/
def tangentLinearizedMap {X' F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → X' → F) (θ₀ Δθ : E) (x : X') : F :=
  f θ₀ x + fderiv ℝ (fun w => f w x) θ₀ Δθ

/-- Empirical kernel operator `K = c A A*` on `EuclideanSpace ℝ (Fin n)` (`S2-GAP-4`). -/
def empiricalKernelOp [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  c • A.comp A.adjoint

/-- Regularized kernel operator `K + λ I` on `EuclideanSpace ℝ (Fin n)`. -/
def empiricalKernelHessian [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  empiricalKernelOp A c + lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))

theorem inner_empiricalKernelHessian [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪empiricalKernelHessian A c lam v, v⟫_ℝ = c * ‖A.adjoint v‖ ^ 2 + lam * ‖v‖ ^ 2 := by
  have hK : ⟪(A.comp A.adjoint) v, v⟫_ℝ = ‖A.adjoint v‖ ^ 2 := by
    rw [comp_apply, ← adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hsm : ⟪empiricalKernelOp A c v, v⟫_ℝ = c * ‖A.adjoint v‖ ^ 2 := by
    rw [empiricalKernelOp, smul_apply, real_inner_smul_left, hK]
  rw [empiricalKernelHessian, add_apply, inner_add_left, hsm, smul_apply, id_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq]

theorem empiricalKernelHessian_isSymmetric [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) :
    (empiricalKernelHessian A c lam).toLinearMap.IsSymmetric := by
  intro x y
  simp only [empiricalKernelHessian, empiricalKernelOp, toLinearMap_add, toLinearMap_smul,
    toLinearMap_comp, coe_id, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, coe_coe]
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

theorem empiricalKernelHessian_bijective [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam) :
    Function.Bijective (empiricalKernelHessian A c lam) := by
  have hi : Function.Injective (empiricalKernelHessian A c lam) := by
    apply (empiricalKernelHessian A c lam).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have he := inner_empiricalKernelHessian A c lam v
    change empiricalKernelHessian A c lam v = 0 at hv
    rw [hv, inner_zero_left] at he
    have hn : ‖v‖ ^ 2 = 0 := by
      nlinarith [mul_nonneg hc (sq_nonneg ‖A.adjoint v‖), sq_nonneg ‖v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- Linear equivalence `(K + λ I)` on `EuclideanSpace ℝ (Fin n)`. -/
def empiricalKernelEquiv [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let f := (empiricalKernelHessian A c lam).toLinearMap
  { f, Equiv.ofBijective f (empiricalKernelHessian_bijective A c lam hc hlam) with }

/-- Inverse `(K + λ I)⁻¹` on `EuclideanSpace ℝ (Fin n)`. -/
def empiricalKernelInv [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap (empiricalKernelEquiv A c lam hc hlam).symm.toLinearMap

theorem empiricalKernelHessian_apply_inv [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    empiricalKernelHessian A c lam (empiricalKernelInv A c lam hc hlam x) = x :=
  (empiricalKernelEquiv A c lam hc hlam).apply_symm_apply x

theorem empiricalKernelInv_apply_hessian [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    empiricalKernelInv A c lam hc hlam (empiricalKernelHessian A c lam x) = x :=
  (empiricalKernelEquiv A c lam hc hlam).symm_apply_apply x

/-- Ridge kernel smoother `(K + λ I)⁻¹ K = K (K + λ I)⁻¹` on `EuclideanSpace ℝ (Fin n)` (`S2-GAP-4`). -/
def empiricalKernelSmoother [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (empiricalKernelInv A c lam hc hlam).comp (empiricalKernelOp A c)

theorem empiricalKernelSmoother_comm_inv [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam)
    (v : EuclideanSpace ℝ (Fin n)) :
    empiricalKernelSmoother A c lam hc hlam v =
      empiricalKernelOp A c (empiricalKernelInv A c lam hc hlam v) := by
  apply (empiricalKernelHessian_bijective A c lam hc hlam).1
  have hL : empiricalKernelHessian A c lam (empiricalKernelSmoother A c lam hc hlam v) =
      empiricalKernelOp A c v :=
    empiricalKernelHessian_apply_inv A c lam hc hlam (empiricalKernelOp A c v)
  have hR : empiricalKernelHessian A c lam
      (empiricalKernelOp A c (empiricalKernelInv A c lam hc hlam v)) =
      empiricalKernelOp A c v := by
    let w := empiricalKernelInv A c lam hc hlam v
    have hw : empiricalKernelOp A c w + lam • w = v :=
      empiricalKernelHessian_apply_inv A c lam hc hlam v
    calc
      empiricalKernelHessian A c lam (empiricalKernelOp A c w)
          = empiricalKernelOp A c (empiricalKernelOp A c w) +
              lam • empiricalKernelOp A c w := rfl
      _ = empiricalKernelOp A c (empiricalKernelOp A c w + lam • w) := by
          rw [map_add, map_smul]
      _ = empiricalKernelOp A c v := by rw [hw]
  rw [hL, hR]

theorem empiricalKernelSmoother_isSymmetric [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam) :
    (empiricalKernelSmoother A c lam hc hlam).toLinearMap.IsSymmetric := by
  have hInvSym : ∀ x y : EuclideanSpace ℝ (Fin n),
      ⟪empiricalKernelInv A c lam hc hlam x, y⟫_ℝ =
        ⟪x, empiricalKernelInv A c lam hc hlam y⟫_ℝ := by
    intro x y
    calc
      ⟪empiricalKernelInv A c lam hc hlam x, y⟫_ℝ
          = ⟪empiricalKernelInv A c lam hc hlam x,
              empiricalKernelHessian A c lam (empiricalKernelInv A c lam hc hlam y)⟫_ℝ := by
            rw [empiricalKernelHessian_apply_inv]
      _ = ⟪empiricalKernelHessian A c lam (empiricalKernelInv A c lam hc hlam x),
            empiricalKernelInv A c lam hc hlam y⟫_ℝ :=
          (empiricalKernelHessian_isSymmetric A c lam _ _).symm
      _ = ⟪x, empiricalKernelInv A c lam hc hlam y⟫_ℝ := by
          rw [empiricalKernelHessian_apply_inv]
  have hKSym : ∀ x y : EuclideanSpace ℝ (Fin n),
      ⟪empiricalKernelOp A c x, y⟫_ℝ = ⟪x, empiricalKernelOp A c y⟫_ℝ := by
    intro x y
    simp only [empiricalKernelOp, smul_apply, comp_apply, real_inner_smul_left,
      real_inner_smul_right]
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  intro x y
  change ⟪empiricalKernelSmoother A c lam hc hlam x, y⟫_ℝ =
    ⟪x, empiricalKernelSmoother A c lam hc hlam y⟫_ℝ
  calc
    ⟪empiricalKernelSmoother A c lam hc hlam x, y⟫_ℝ
        = ⟪empiricalKernelInv A c lam hc hlam (empiricalKernelOp A c x), y⟫_ℝ := rfl
    _ = ⟪empiricalKernelOp A c x, empiricalKernelInv A c lam hc hlam y⟫_ℝ := hInvSym _ _
    _ = ⟪x, empiricalKernelOp A c (empiricalKernelInv A c lam hc hlam y)⟫_ℝ := hKSym _ _
    _ = ⟪x, empiricalKernelSmoother A c lam hc hlam y⟫_ℝ := by
        rw [empiricalKernelSmoother_comm_inv]

theorem empiricalKernelSmoother_quadratic [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪empiricalKernelSmoother A c lam hc hlam v, v⟫_ℝ ∧
      ⟪empiricalKernelSmoother A c lam hc hlam v, v⟫_ℝ ≤ ‖v‖ ^ 2 := by
  let w := empiricalKernelInv A c lam hc hlam v
  have hw : empiricalKernelOp A c w + lam • w = v :=
    empiricalKernelHessian_apply_inv A c lam hc hlam v
  have hS : empiricalKernelSmoother A c lam hc hlam v = empiricalKernelOp A c w :=
    empiricalKernelSmoother_comm_inv A c lam hc hlam v
  have hK_nn : ∀ u, 0 ≤ ⟪empiricalKernelOp A c u, u⟫_ℝ := by
    intro u
    rw [empiricalKernelOp, smul_apply, comp_apply, real_inner_smul_left,
      ← adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact mul_nonneg hc (sq_nonneg _)
  have h1 : ⟪empiricalKernelOp A c w, v⟫_ℝ =
      ‖empiricalKernelOp A c w‖ ^ 2 + lam * ⟪empiricalKernelOp A c w, w⟫_ℝ := by
    conv_lhs => rw [← hw]
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  have h2 : ‖v‖ ^ 2 - ⟪empiricalKernelOp A c w, v⟫_ℝ =
      lam * ⟪w, v⟫_ℝ := by
    have hv_eq : ‖v‖ ^ 2 = ⟪empiricalKernelOp A c w, v⟫_ℝ + lam * ⟪w, v⟫_ℝ := by
      calc
        ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
        _ = ⟪empiricalKernelOp A c w + lam • w, v⟫_ℝ := by rw [hw]
        _ = ⟪empiricalKernelOp A c w, v⟫_ℝ + lam * ⟪w, v⟫_ℝ := by
            rw [inner_add_left, real_inner_smul_left]
    linarith
  have h3 : ⟪w, v⟫_ℝ = ⟪empiricalKernelOp A c w, w⟫_ℝ + lam * ‖w‖ ^ 2 := by
    conv_lhs => rw [← hw]
    rw [inner_add_right, real_inner_comm w (empiricalKernelOp A c w),
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hS]
  constructor
  · rw [h1]
    nlinarith [sq_nonneg ‖empiricalKernelOp A c w‖, hK_nn w]
  · have h4 : 0 ≤ lam * ⟪w, v⟫_ℝ := by
      rw [h3]
      exact mul_nonneg hlam.le (add_nonneg (hK_nn w) (mul_nonneg hlam.le (sq_nonneg _)))
    linarith

private theorem finrank_euclideanFin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

/-- Effective ridge degrees of freedom `df(A, c, λ) = tr(K (K + λ I)⁻¹)` (`S2-GAP-4`). -/
def ridgeDegreesOfFreedom [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) : ℝ :=
  ∑ i : Fin n,
    (empiricalKernelSmoother_isSymmetric A c lam hc.le hlam).eigenvalues (finrank_euclideanFin n) i

theorem ridgeDegreesOfFreedom_nonneg [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    0 ≤ ridgeDegreesOfFreedom A c lam hc hlam := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hSym := empiricalKernelSmoother_isSymmetric A c lam hc.le hlam
  let b := hSym.eigenvectorBasis (finrank_euclideanFin n)
  have happ : empiricalKernelSmoother A c lam hc.le hlam (b i) =
      hSym.eigenvalues (finrank_euclideanFin n) i • b i :=
    hSym.apply_eigenvectorBasis (finrank_euclideanFin n) i
  have hinner : ⟪empiricalKernelSmoother A c lam hc.le hlam (b i), b i⟫_ℝ =
      hSym.eigenvalues (finrank_euclideanFin n) i := by
    rw [happ, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i]
    ring
  rw [← hinner]
  exact (empiricalKernelSmoother_quadratic A c lam hc.le hlam (b i)).1

/-- Effective degrees of freedom are bounded above by `rank(A)` (independent of ambient dimension
`dim E`!). -/
theorem ridgeDegreesOfFreedom_le_rank [FiniteDimensional ℝ E] {n : ℕ}
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    ridgeDegreesOfFreedom A c lam hc hlam ≤
      (Module.finrank ℝ (LinearMap.range A.toLinearMap) : ℝ) := by
  classical
  let T := (empiricalKernelSmoother A c lam hc.le hlam).toLinearMap
  have hT : T.IsSymmetric := empiricalKernelSmoother_isSymmetric A c lam hc.le hlam
  let μ : Fin n → ℝ := hT.eigenvalues (finrank_euclideanFin n)
  let b := hT.eigenvectorBasis (finrank_euclideanFin n)
  have hIcc : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1 := by
    intro i
    have happ : empiricalKernelSmoother A c lam hc.le hlam (b i) = μ i • b i :=
      hT.apply_eigenvectorBasis (finrank_euclideanFin n) i
    have hnorm : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    have hinner : ⟪empiricalKernelSmoother A c lam hc.le hlam (b i), b i⟫_ℝ = μ i := by
      rw [happ, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm]
      ring
    have hquad := empiricalKernelSmoother_quadratic A c lam hc.le hlam (b i)
    rw [hinner, hnorm, one_pow] at hquad
    exact hquad
  let zeros := Finset.univ.filter fun i : Fin n => μ i = 0
  let nonzeros := Finset.univ.filter fun i : Fin n => ¬ μ i = 0
  have hcard : zeros.card + nonzeros.card = n := by
    simpa [zeros, nonzeros, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : Fin n => μ i = 0)
  have hzero_card : zeros.card = Module.finrank ℝ (LinearMap.ker T) := by
    have hcount := hT.card_filter_eigenvalues_eq (finrank_euclideanFin n) (0 : ℝ)
    rw [Module.End.eigenspace_zero T] at hcount
    simpa [zeros, μ] using hcount
  have horth : (LinearMap.range A.toLinearMap)ᗮ ≤ LinearMap.ker T := by
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have hAd : A.adjoint v = 0 := by
      have hinner : ⟪A (A.adjoint v), v⟫_ℝ = 0 :=
        hv _ (LinearMap.mem_range_self A.toLinearMap (A.adjoint v))
      rw [← adjoint_inner_right] at hinner
      exact inner_self_eq_zero.mp hinner
    change empiricalKernelSmoother A c lam hc.le hlam v = 0
    simp [empiricalKernelSmoother, empiricalKernelOp, hAd]
  have horth_le : Module.finrank ℝ (LinearMap.range A.toLinearMap)ᗮ ≤ zeros.card := by
    rw [hzero_card]
    exact LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective horth)
  have hdim := Submodule.finrank_add_finrank_orthogonal (K := LinearMap.range A.toLinearMap)
  rw [finrank_euclideanFin] at hdim
  have hnz : nonzeros.card ≤ Module.finrank ℝ (LinearMap.range A.toLinearMap) := by
    omega
  have hsum : ridgeDegreesOfFreedom A c lam hc hlam = ∑ i ∈ nonzeros, μ i := by
    unfold ridgeDegreesOfFreedom
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => μ i = 0) μ).symm
    have hzeros_sum : ∑ i ∈ zeros, μ i = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    change ∑ i : Fin n, μ i = ∑ i ∈ nonzeros, μ i
    rw [hsplit, hzeros_sum, zero_add]
  calc
    ridgeDegreesOfFreedom A c lam hc hlam = ∑ i ∈ nonzeros, μ i := hsum
    _ ≤ ∑ _i ∈ nonzeros, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hIcc i).2
    _ = (nonzeros.card : ℝ) := by simp
    _ ≤ (Module.finrank ℝ (LinearMap.range A.toLinearMap) : ℝ) := Nat.cast_le.mpr hnz

end SmoothAndClarke

/-! ## Tier 2: Real-Analytic + Prior (Singular Learning Theory & Bayesian Posterior) -/

section SingularAndBayesian

/-- Zeta integral `∫⁻ K(w)^{-z} φ(w) dμ(w)` in `ℝ≥0∞`. -/
def zetaIntegral {E : Type*} [MeasurableSpace E] (K φ : E → ℝ) (μ : Measure E) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (K w) ^ (-z) * ENNReal.ofReal (φ w) ∂μ

/-- Real log canonical threshold (RLCT) `λ`: `∫ K^{-z} φ < ∞ ↔ z < λ` for all `z ≥ 0`. -/
def IsRLCT {E : Type*} [MeasurableSpace E] (K φ : E → ℝ) (μ : Measure E) (lam : ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ z → (zetaIntegral K φ μ z < ⊤ ↔ z < lam)

/-- Uniqueness of the nonneg RLCT `λ`. -/
theorem IsRLCT.unique {E : Type*} [MeasurableSpace E] {K φ : E → ℝ} {μ : Measure E}
    {lam₁ lam₂ : ℝ} (h₁ : IsRLCT K φ μ lam₁) (h₂ : IsRLCT K φ μ lam₂)
    (h10 : 0 ≤ lam₁) (h20 : 0 ≤ lam₂) : lam₁ = lam₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz0 : 0 ≤ (lam₁ + lam₂) / 2 := by linarith
    have hz1 : ¬ (lam₁ + lam₂) / 2 < lam₁ := by linarith
    have hz2 : (lam₁ + lam₂) / 2 < lam₂ := by linarith
    exact hz1 ((h₁ _ hz0).mp ((h₂ _ hz0).mpr hz2))
  · have hz0 : 0 ≤ (lam₁ + lam₂) / 2 := by linarith
    have hz1 : (lam₁ + lam₂) / 2 < lam₁ := by linarith
    have hz2 : ¬ (lam₁ + lam₂) / 2 < lam₂ := by linarith
    exact hz2 ((h₂ _ hz0).mp ((h₁ _ hz0).mpr hz1))

/-- RLCT `(λ, m)` with Watanabe asymptotic multiplicity `m ≥ 1` governing the partition function
`Z_n = ∫ exp(-n K(w)) φ(w) dμ(w) ≍ n^{-λ} (log n)^{m - 1}`. -/
def IsRLCTWithMult {E : Type*} [MeasurableSpace E] (K φ : E → ℝ) (μ : Measure E)
    (lam : ℝ) (m : ℕ) : Prop :=
  IsRLCT K φ μ lam ∧ 0 < m ∧
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
    ∀ᶠ n : ℕ in atTop,
      let Z : ℝ := (∫⁻ w, ENNReal.ofReal (Real.exp (-(n : ℝ) * K w) * φ w) ∂μ).toReal
      c₁ * (n : ℝ) ^ (-lam) * (Real.log n) ^ (m - 1) ≤ Z ∧
      Z ≤ c₂ * (n : ℝ) ^ (-lam) * (Real.log n) ^ (m - 1)

/-- Gibbs posterior `π_β(dw) ∝ exp(-β K(w)) π(dw)` via Mathlib `Measure.tilted`.
Natively supports σ-finite improper priors (`S2-GAP-5`) as soon as `IsProperPosterior K prior β`
holds! -/
def gibbsPosterior {E : Type*} [MeasurableSpace E]
    (K : E → ℝ) (prior : Measure E) (β : ℝ) : Measure E :=
  prior.tilted (fun w => -β * K w)

/-- Explicit guard sealing Mathlib's `tilted_of_not_integrable = 0` junk on improper priors:
certifies that the tilted posterior is a genuine probability measure (`0 < Z(β) < ⊤`). -/
def IsProperPosterior {E : Type*} [MeasurableSpace E]
    (K : E → ℝ) (prior : Measure E) (β : ℝ) : Prop :=
  NeZero prior ∧ Integrable (fun w => Real.exp (-β * K w)) prior

/-- Every `IsProperPosterior` produces a genuine probability measure (even for improper σ-finite
priors, without requiring `[IsProbabilityMeasure prior]`!). -/
theorem isProbabilityMeasure_gibbsPosterior {E : Type*} [MeasurableSpace E]
    {K : E → ℝ} {prior : Measure E} {β : ℝ} (h : IsProperPosterior K prior β) :
    IsProbabilityMeasure (gibbsPosterior K prior β) :=
  letI : NeZero prior := h.1
  MeasureTheory.isProbabilityMeasure_tilted h.2

/-- Partition function `Z(β) = ∫⁻ exp(-β K(w)) dπ` in `ℝ≥0∞`. -/
def partitionFn {E : Type*} [MeasurableSpace E]
    (K : E → ℝ) (prior : Measure E) (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (Real.exp (-β * K w)) ∂prior

theorem partitionFn_lt_top_of_isProperPosterior {E : Type*} [MeasurableSpace E]
    {K : E → ℝ} {prior : Measure E} {β : ℝ} (h : IsProperPosterior K prior β) :
    partitionFn K prior β < ⊤ := by
  unfold partitionFn
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h.2
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

theorem partitionFn_pos_of_isProperPosterior {E : Type*} [MeasurableSpace E]
    {K : E → ℝ} {prior : Measure E} {β : ℝ} (h : IsProperPosterior K prior β) :
    0 < partitionFn K prior β := by
  have : NeZero prior := h.1
  unfold partitionFn
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h.2
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_pos.mpr (MeasureTheory.integral_exp_pos h.2)

/-- Bayesian free energy `F(β) = -log Z(β)` in `EReal` (`⊤` when `Z = 0`, `⊥` when `Z = ⊤`). -/
def freeEnergy {E : Type*} [MeasurableSpace E]
    (K : E → ℝ) (prior : Measure E) (β : ℝ) : EReal :=
  let Z := partitionFn K prior β
  if Z = 0 then ⊤ else if Z = ⊤ then ⊥ else ((-Real.log Z.toReal : ℝ) : EReal)

theorem freeEnergy_eq_neg_log_of_isProperPosterior {E : Type*} [MeasurableSpace E]
    {K : E → ℝ} {prior : Measure E} {β : ℝ} (h : IsProperPosterior K prior β) :
    freeEnergy K prior β = ((-Real.log (partitionFn K prior β).toReal : ℝ) : EReal) := by
  have hpos : partitionFn K prior β ≠ 0 := ne_of_gt (partitionFn_pos_of_isProperPosterior h)
  have hfin : partitionFn K prior β ≠ ⊤ := ne_of_lt (partitionFn_lt_top_of_isProperPosterior h)
  simp [freeEnergy, hpos, hfin]

end SingularAndBayesian

/-! ## Tier 3: Grammar-Cut Representations, Circuit Ablations & Linear Safety Probes (`S2-GAP-8, S2-GAP-9`) -/

section RepresentationsAndSafety

open OpenTheory.Objects.Architecture

/-- Linear unsafe-subspace safety probe `P_unsafe : F →L[ℝ] F` with safety threshold `τ_safe`
(`S2-GAP-8`, evaluating either on output space `O = F` or cut activations `h_ℓ(θ, x)`). -/
structure SafetyProbe (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  proj : F →L[ℝ] F
  threshold : ℝ
  hthreshold : 0 ≤ threshold

/-- Unsafe projection score `‖P_unsafe h‖`. -/
def SafetyProbe.unsafeScore {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : SafetyProbe F) (h : F) : ℝ :=
  ‖p.proj h‖

/-- Safety compliance predicate `‖P_unsafe h‖ ≤ τ_safe`. -/
def SafetyProbe.IsSafe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : SafetyProbe F) (h : F) : Prop :=
  p.unsafeScore h ≤ p.threshold

theorem SafetyProbe.unsafeScore_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : SafetyProbe F) (h : F) : 0 ≤ p.unsafeScore h :=
  norm_nonneg _

theorem SafetyProbe.isSafe_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : SafetyProbe F) : p.IsSafe 0 := by
  simp [SafetyProbe.IsSafe, SafetyProbe.unsafeScore, p.hthreshold]

/-- Population risk after intervening with `interv` at an `ArchCut` of a grammar architecture `t`. -/
def archCutAblatedEnnRisk {Y U T D : Type*} [Zero T]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {ps ins outs : List Spec.Shape} {t : Arch ps ins outs}
    (s : Setup (TorchLean.TensorPack ℝ ins) Y (TorchLean.TensorPack ℝ outs)
      (TorchLean.TensorPack ℝ ps) U T D)
    (c : ArchCut t) (interv : TorchLean.TensorPack ℝ c.mid → TorchLean.TensorPack ℝ c.mid)
    (p : TorchLean.TensorPack ℝ ps) : ℝ≥0∞ :=
  ∫⁻ z, (s.loss (c.ablate interv p z.1) z.2).toENNReal ∂(dataLaw s)

/-- Identity ablation at any `ArchCut` recovers the exact unablated population risk. -/
theorem archCutAblatedEnnRisk_id {Y U T D : Type*} [Zero T]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {ps ins outs : List Spec.Shape} {t : Arch ps ins outs}
    (s : Setup (TorchLean.TensorPack ℝ ins) Y (TorchLean.TensorPack ℝ outs)
      (TorchLean.TensorPack ℝ ps) U T D)
    (hmodel : s.model = t.eval)
    (c : ArchCut t) (p : TorchLean.TensorPack ℝ ps) :
    archCutAblatedEnnRisk s c id p = ennRisk s p := by
  unfold archCutAblatedEnnRisk ennRisk pointLossENN pointLoss
  congr 1
  funext z
  rw [hmodel, c.ablate_id]

/-- Population risk after intervening with `interv` on a non-grammar `RepFactorization`. -/
def repFactorIntervenedEnnRisk {X Y O Θ H U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (rep : RepFactorization Θ X H O s.model)
    (interv : H → H) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, (s.loss (rep.intervene interv θ z.1) z.2).toENNReal ∂(dataLaw s)

/-- Identity intervention on any `RepFactorization` recovers the exact unablated population risk. -/
theorem repFactorIntervenedEnnRisk_id {X Y O Θ H U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (rep : RepFactorization Θ X H O s.model) (θ : Θ) :
    repFactorIntervenedEnnRisk s rep id θ = ennRisk s θ := by
  unfold repFactorIntervenedEnnRisk ennRisk pointLossENN pointLoss
  congr 1
  funext z
  rw [rep.intervene_id]

/-- Population safety violation rate at an `ArchCut` under a linear `SafetyProbe`. -/
def archCutUnsafeRate {Y U T D : Type*} [Zero T]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {ps ins outs : List Spec.Shape} {t : Arch ps ins outs}
    (s : Setup (TorchLean.TensorPack ℝ ins) Y (TorchLean.TensorPack ℝ outs)
      (TorchLean.TensorPack ℝ ps) U T D)
    (c : ArchCut t) (probe : SafetyProbe (TorchLean.TensorPack ℝ c.mid))
    (p : TorchLean.TensorPack ℝ ps) : ℝ≥0∞ :=
  (dataLaw s) {z | ¬ probe.IsSafe (c.activation p z.1)}

/-- Population feature shift at an `ArchCut` between parameters `p_t` and `p_0`. -/
def archCutExpectedFeatureShift {Y U T D : Type*} [Zero T]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {ps ins outs : List Spec.Shape} {t : Arch ps ins outs}
    (s : Setup (TorchLean.TensorPack ℝ ins) Y (TorchLean.TensorPack ℝ outs)
      (TorchLean.TensorPack ℝ ps) U T D)
    (c : ArchCut t) (p_t p_0 : TorchLean.TensorPack ℝ ps) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (c.featureShift p_t p_0 z.1) ∂(dataLaw s)

end RepresentationsAndSafety

end OpenTheory.Objects.Derived
