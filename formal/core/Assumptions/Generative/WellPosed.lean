import Assumptions.Basic
import Assumptions.Sampling
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Junk-value fencing for `Assumptions.Setting`: `WellPosedSetting` and `ℝ≥0∞` Lebesgue risks

Preserves locked `Assumptions.Basic` untouched while fencing Bochner `0`-integrals, `ℝ`-valued
`sInf ∅ = 0`, unmeasurable `Algorithm.step`/`params`, `Real.log 0 = 0`, and `WithoutReplacement`
degeneracy when `n > Nat.card X` (`MS-3`, `MS-4`, `MS-9`).
-/

namespace OpenTheory.Generative

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions
open scoped ENNReal

/-- Explicit well-posedness bundle guarding probabilistic theorems over `Assumptions.Setting`. -/
structure WellPosedSetting {X Y O Θ U : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    (s : Setting X Y O Θ U n) : Prop where
  prob_population : IsProbabilityMeasure s.population
  markov_task : IsMarkovKernel s.task
  prob_sampling : IsProbabilityMeasure s.sampling
  prob_init : IsProbabilityMeasure s.algorithm.init
  meas_step : ∀ t : ℕ, Measurable (fun p : (Fin n → X × Y) × U => s.algorithm.step t p.1 p.2)
  prob_step : ∀ (t : ℕ) (d : Fin n → X × Y) (u : U), IsProbabilityMeasure (s.algorithm.step t d u)
  meas_params : Measurable s.algorithm.params
  nonempty_params : Nonempty Θ
  meas_pointLoss : Measurable (fun p : Θ × (X × Y) => s.pointLoss p.1 p.2)

/-- Fiberwise measurability of `s.algorithm.step t d` in the state `u`, derived from joint
measurability in `(d, u)`. -/
theorem WellPosedSetting.meas_step_fiber {X Y O Θ U : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    {s : Setting X Y O Θ U n} (h : WellPosedSetting s) (t : ℕ) (d : Fin n → X × Y) :
    Measurable (s.algorithm.step t d) :=
  (h.meas_step t).comp (measurable_const.prodMk measurable_id)

/-- Fiberwise measurability of `s.pointLoss θ` in the example `z`, derived from joint
measurability in `(θ, z)`. -/
theorem WellPosedSetting.meas_pointLoss_fiber {X Y O Θ U : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    {s : Setting X Y O Θ U n} (h : WellPosedSetting s) (θ : Θ) :
    Measurable (s.pointLoss θ) :=
  h.meas_pointLoss.comp (measurable_const.prodMk measurable_id)

/-- `ℝ≥0∞`-valued Lebesgue population risk for nonnegative losses: non-integrability evaluates to
`∞` rather than Mathlib's Bochner `0`-junk (`MS-4`). -/
noncomputable def ennRisk {X Y O Θ U : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (s : Setting X Y O Θ U n) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (s.pointLoss θ z) ∂s.law

/-- `ℝ≥0∞`-valued best class risk: `⨅` over empty `Θ` is `⊤` (never `0`). -/
noncomputable def ennClassRisk {X Y O Θ U : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (s : Setting X Y O Θ U n) : ℝ≥0∞ :=
  ⨅ θ : Θ, ennRisk s θ

/-- `ℝ≥0∞`-valued Bayes risk over measurable predictors `X → O`. -/
noncomputable def ennBayesRisk {X Y O Θ U : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace O]
    (s : Setting X Y O Θ U n) : ℝ≥0∞ :=
  ⨅ f : {f : X → O // Measurable f},
    ∫⁻ z, ENNReal.ofReal (s.loss (f.val z.1) z.2) ∂s.law

/-- Agreement of `ennRisk` with `ENNReal.ofReal (s.risk θ)` whenever the point loss is nonnegative
and integrable. -/
theorem ennRisk_eq_ofReal_risk {X Y O Θ U : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (s : Setting X Y O Θ U n) (θ : Θ)
    (hnn : ∀ z, 0 ≤ s.pointLoss θ z)
    (hint : Integrable (s.pointLoss θ) s.law) :
    ennRisk s θ = ENNReal.ofReal (s.risk θ) := by
  unfold ennRisk Setting.risk StatLean.StatisticalLearning.risk
  exact (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)).symm

/-- `ennClassRisk` is always bounded above by any parameter's `ennRisk` (even without boundedness
or integrability hypotheses). -/
theorem ennClassRisk_le_ennRisk {X Y O Θ U : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (s : Setting X Y O Θ U n) (θ : Θ) :
    ennClassRisk s ≤ ennRisk s θ :=
  iInf_le (ennRisk s) θ

/-- Properly typed `ℝ≥0∞`-valued cross-entropy loss on probability mass functions: assigns `+∞`
when `p y = 0` instead of Mathlib's `-Real.log 0 = 0` (`MS-4`). -/
noncomputable def pmfCrossEntropy {Y : Type*} (p : PMF Y) (y : Y) : ℝ≥0∞ :=
  if p y = 0 then ⊤ else ENNReal.ofReal (-Real.log (p y).toReal)

theorem pmfCrossEntropy_zero {Y : Type*} (p : PMF Y) (y : Y) (h : p y = 0) :
    pmfCrossEntropy p y = ⊤ := by
  simp [pmfCrossEntropy, h]

theorem pmfCrossEntropy_one {Y : Type*} (p : PMF Y) (y : Y) (h : p y = 1) :
    pmfCrossEntropy p y = 0 := by
  simp [pmfCrossEntropy, h]

/-- Non-degeneracy guard for `Sampling.WithoutReplacement` (`MS-3`): ensures `{x : Fin n → X | Injective x}`
is nonempty and finite so `uniformOn` is a genuine probability measure (never the zero measure). -/
theorem injective_fin_nonempty_of_le_card {X : Type*} [Fintype X] {n : ℕ}
    (h : n ≤ Fintype.card X) :
    ({x : Fin n → X | Function.Injective x}).Nonempty := by
  let e := Fintype.equivFin X
  refine ⟨fun i => e.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩, ?_⟩
  intro i j hij
  have h1 := e.symm.injective hij
  exact Fin.ext (Fin.mk.inj h1)

end OpenTheory.Generative

