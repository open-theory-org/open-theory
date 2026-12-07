import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Unified Training Algorithms and Operational Stopping Rules

Provides the Layer 2 (`Objects.Optimizer`) unified time-domain-parameterized training algorithm
interface `Algorithm T D U Θ`, covering:
* discrete-time iterative algorithms (`DiscreteAlgorithm`, `T = ℕ`),
* continuous-time deterministic flows (`FlowAlgorithm`, `T = ℝ≥0`, covering gradient flow,
  balanced flow, Clarke differential inclusions, and plateau ODEs),
* continuous-time stochastic Markov semigroups (`MarkovFlowAlgorithm`, `T = ℝ≥0`, covering
  Langevin diffusion and continuous-time SGD SDEs),
* operational data-driven stopping rules (`StoppingRule`, `HitsThreshold`, `hitTime`,
  `scaledHitTime`, and `FlowAlgorithm.stoppedParamLaw`) guarded against empty-set `sInf ∅ = 0`
  junk.

This module sits strictly in Layer 2 (`Objects/`), importing only Mathlib so `check_layers.py`
respects `Foundations → Models → Objects → Assumptions → Problems → Theory → Bridge → Atlas`.
Bidirectional compatibility adapters with legacy `Assumptions.Algorithm` live in Layer 3.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OpenTheory.Objects.Optimizer

/-! ## Unified Time-Domain Algorithm -/

/-- Unified training algorithm over an arbitrary time domain `T` (`ℕ` for discrete steps,
`ℝ≥0` for continuous-time gradient flow / Langevin SDE), dataset space `D`, optimizer state space
`U`, and parameter space `Θ`. -/
structure Algorithm (T D U Θ : Type*) [Zero T] [MeasurableSpace U] where
  init : Measure U
  stateLaw : D → T → Measure U
  stateLaw_zero : ∀ d, stateLaw d 0 = init
  params : U → Θ

namespace Algorithm

variable {T D U Θ : Type*} [Zero T] [MeasurableSpace U]

/-- Parameter law at time `t : T` given dataset `d : D`. -/
def paramLaw [MeasurableSpace Θ] (A : Algorithm T D U Θ) (d : D) (t : T) : Measure Θ :=
  (A.stateLaw d t).map A.params

@[simp]
theorem paramLaw_zero [MeasurableSpace Θ] (A : Algorithm T D U Θ) (d : D) :
    A.paramLaw d 0 = A.init.map A.params := by
  unfold paramLaw
  rw [A.stateLaw_zero]

/-- If the state law at `(d, t)` is a probability measure and `params` is measurable, then the
induced parameter law is a probability measure. -/
theorem isProbabilityMeasure_paramLaw [MeasurableSpace Θ] (A : Algorithm T D U Θ) (d : D) (t : T)
    [IsProbabilityMeasure (A.stateLaw d t)] (hmeas : Measurable A.params) :
    IsProbabilityMeasure (A.paramLaw d t) :=
  (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

end Algorithm

/-! ## Discrete-Time Iterative Algorithms (`T = ℕ`) -/

/-- Discrete-time iterative algorithm (`T = ℕ`), structurally aligned with `Assumptions.Algorithm`. -/
structure DiscreteAlgorithm (D U Θ : Type*) [MeasurableSpace U] where
  init : Measure U
  step : ℕ → D → U → Measure U
  params : U → Θ

namespace DiscreteAlgorithm

variable {D U Θ : Type*} [MeasurableSpace U]

/-- State law after `t` discrete updates on dataset `d`. -/
def stateLaw (A : DiscreteAlgorithm D U Θ) (d : D) : ℕ → Measure U
  | 0 => A.init
  | t + 1 => (A.stateLaw d t).bind (A.step t d)

@[simp]
theorem stateLaw_zero (A : DiscreteAlgorithm D U Θ) (d : D) :
    A.stateLaw d 0 = A.init := rfl

theorem stateLaw_succ (A : DiscreteAlgorithm D U Θ) (d : D) (t : ℕ) :
    A.stateLaw d (t + 1) = (A.stateLaw d t).bind (A.step t d) := rfl

/-- Parameter law after `t` discrete updates on dataset `d`. -/
def paramLaw [MeasurableSpace Θ] (A : DiscreteAlgorithm D U Θ) (d : D) (t : ℕ) : Measure Θ :=
  (A.stateLaw d t).map A.params

/-- Canonical lossless embedding into unified `Algorithm ℕ D U Θ`. -/
def toAlgorithm (A : DiscreteAlgorithm D U Θ) : Algorithm ℕ D U Θ where
  init := A.init
  stateLaw := A.stateLaw
  stateLaw_zero := fun _ => rfl
  params := A.params

@[simp]
theorem toAlgorithm_init (A : DiscreteAlgorithm D U Θ) :
    A.toAlgorithm.init = A.init := rfl

@[simp]
theorem toAlgorithm_stateLaw (A : DiscreteAlgorithm D U Θ) (d : D) (t : ℕ) :
    A.toAlgorithm.stateLaw d t = A.stateLaw d t := rfl

@[simp]
theorem toAlgorithm_params (A : DiscreteAlgorithm D U Θ) :
    A.toAlgorithm.params = A.params := rfl

@[simp]
theorem toAlgorithm_paramLaw [MeasurableSpace Θ] (A : DiscreteAlgorithm D U Θ) (d : D) (t : ℕ) :
    A.toAlgorithm.paramLaw d t = A.paramLaw d t := rfl

/-- Under probability initialization and measurable probability step transitions, every iterate's
state law is a probability measure. -/
theorem isProbabilityMeasure_stateLaw (A : DiscreteAlgorithm D U Θ) (d : D)
    [IsProbabilityMeasure A.init]
    (hmeas : ∀ t, Measurable (A.step t d))
    (hprob : ∀ t u, IsProbabilityMeasure (A.step t d u)) :
    ∀ t : ℕ, IsProbabilityMeasure (A.stateLaw d t) := by
  intro t
  induction t with
  | zero =>
    rw [stateLaw_zero]
    infer_instance
  | succ t ih =>
    rw [stateLaw_succ]
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (hmeas t).aemeasurable]
    have huniv : ∀ u : U, A.step t d u Set.univ = 1 := fun u => (hprob t u).measure_univ
    simp_rw [huniv]
    rw [lintegral_const, one_mul, ih.measure_univ]

/-- Deterministic trajectory helper for discrete updates. -/
def detIterate (upd : ℕ → D → U → U) (d : D) (u₀ : U) : ℕ → U
  | 0 => u₀
  | t + 1 => upd t d (detIterate upd d u₀ t)

/-- A deterministic initialization with measurable Dirac step transitions induces Dirac state laws
tracking `detIterate`. -/
theorem stateLaw_eq_dirac_of_deterministic (A : DiscreteAlgorithm D U Θ) (d : D)
    (u₀ : U) (upd : ℕ → D → U → U)
    (hinit : A.init = Measure.dirac u₀)
    (hstep : ∀ t u, A.step t d u = Measure.dirac (upd t d u))
    (hmeas : ∀ t, Measurable (A.step t d)) :
    ∀ t : ℕ, A.stateLaw d t = Measure.dirac (detIterate upd d u₀ t) := by
  intro t
  induction t with
  | zero =>
    simpa [stateLaw_zero, detIterate] using hinit
  | succ t ih =>
    rw [stateLaw_succ, ih, Measure.dirac_bind (hmeas t), hstep t]
    rfl

end DiscreteAlgorithm

/-! ## Continuous-Time Deterministic Flow Algorithms (`T = ℝ≥0`) -/

/-- Continuous-time deterministic flow algorithm (`T = ℝ≥0`, covering gradient flow, balanced flow,
Clarke differential inclusions, and plateau ODEs). -/
structure FlowAlgorithm (D U Θ : Type*) [MeasurableSpace U] where
  init : Measure U
  traj : D → ℝ≥0 → U → U
  traj_zero : ∀ d u, traj d 0 u = u
  params : U → Θ

namespace FlowAlgorithm

variable {D U Θ : Type*} [MeasurableSpace U]

/-- Canonical embedding into unified `Algorithm ℝ≥0 D U Θ` (uses `Measure.map_id`, zero
measurability friction). -/
def toAlgorithm (F : FlowAlgorithm D U Θ) : Algorithm ℝ≥0 D U Θ where
  init := F.init
  stateLaw := fun d t => F.init.map (F.traj d t)
  stateLaw_zero := fun d => by
    have h : F.traj d 0 = id := funext (F.traj_zero d)
    rw [h, Measure.map_id]
  params := F.params

@[simp]
theorem toAlgorithm_init (F : FlowAlgorithm D U Θ) :
    F.toAlgorithm.init = F.init := rfl

@[simp]
theorem toAlgorithm_stateLaw (F : FlowAlgorithm D U Θ) (d : D) (t : ℝ≥0) :
    F.toAlgorithm.stateLaw d t = F.init.map (F.traj d t) := rfl

@[simp]
theorem toAlgorithm_params (F : FlowAlgorithm D U Θ) :
    F.toAlgorithm.params = F.params := rfl

/-- If the flow map at `(d, t)` is measurable and `F.init` is a probability measure, then the
flow state law at time `t` is a probability measure. -/
theorem isProbabilityMeasure_stateLaw (F : FlowAlgorithm D U Θ) (d : D) (t : ℝ≥0)
    [IsProbabilityMeasure F.init] (hmeas : Measurable (F.traj d t)) :
    IsProbabilityMeasure (F.toAlgorithm.stateLaw d t) :=
  (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

end FlowAlgorithm

/-! ## Operational Data-Driven Stopping Times (`S2-GAP-2`) -/

/-- Operational stopping rule mapping dataset `d` and trajectory `traj : T → U` to a stopping
time in `T` (discrete `ℕ` or continuous `ℝ≥0`). -/
abbrev StoppingRule (D U T : Type*) := D → (T → U) → T

/-- Guard predicate certifying that a continuous-time trajectory actually reaches the loss
threshold `ρ` (preventing empty-set `sInf ∅ = 0` junk from passing silently). -/
def HitsThreshold {D U : Type*} (loss : D → U → ℝ) (ρ : ℝ) (d : D) (traj : ℝ≥0 → U) : Prop :=
  ∃ t : ℝ≥0, loss d (traj t) ≤ ρ

/-- First hitting time `t̂ = sInf {t ≥ 0 | loss d (traj t) ≤ ρ}` in `ℝ≥0` (intended to be paired
with `HitsThreshold loss ρ d traj`). -/
def hitTime {D U : Type*} (loss : D → U → ℝ) (ρ : ℝ) : StoppingRule D U ℝ≥0 :=
  fun d traj => sInf {t : ℝ≥0 | loss d (traj t) ≤ ρ}

/-- Scaled hitting time `c · t̂` (grounding scaled plateau stopping rules such as `(3/2) * hitTime`). -/
def scaledHitTime {D U : Type*} (c : ℝ≥0) (loss : D → U → ℝ) (ρ : ℝ) :
    StoppingRule D U ℝ≥0 :=
  fun d traj => c * hitTime loss ρ d traj

/-- Any time `t` achieving `loss d (traj t) ≤ ρ` bounds `hitTime` from above. -/
theorem hitTime_le_of_le {D U : Type*} {loss : D → U → ℝ} {ρ : ℝ} {d : D} {traj : ℝ≥0 → U}
    {t : ℝ≥0} (ht : loss d (traj t) ≤ ρ) :
    hitTime loss ρ d traj ≤ t :=
  csInf_le (OrderBot.bddBelow _) ht

/-- If `HitsThreshold` holds and `hitTime < t`, some strictly earlier time `s < t` hits `ρ`. -/
theorem exists_lt_of_hitTime_lt {D U : Type*} {loss : D → U → ℝ} {ρ : ℝ} {d : D}
    {traj : ℝ≥0 → U} (hhit : HitsThreshold loss ρ d traj) {t : ℝ≥0}
    (hlt : hitTime loss ρ d traj < t) :
    ∃ s : ℝ≥0, s < t ∧ loss d (traj s) ≤ ρ := by
  have hne : ({s : ℝ≥0 | loss d (traj s) ≤ ρ}).Nonempty := hhit
  obtain ⟨s, hs_mem, hs_lt⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).mp hlt
  exact ⟨s, hs_lt, hs_mem⟩

/-- If `HitsThreshold` holds and the loss stays strictly above `ρ` before time `t`, then
`t ≤ hitTime`. -/
theorem le_hitTime_of_forall_gt {D U : Type*} {loss : D → U → ℝ} {ρ : ℝ} {d : D}
    {traj : ℝ≥0 → U} (hhit : HitsThreshold loss ρ d traj) {t : ℝ≥0}
    (hgt : ∀ s : ℝ≥0, s < t → ρ < loss d (traj s)) :
    t ≤ hitTime loss ρ d traj := by
  refine le_csInf hhit fun s hs => ?_
  by_contra hlt
  exact absurd (hgt s (lt_of_not_ge hlt)) (not_lt.mpr hs)

/-- Raising the loss threshold can only decrease the hitting time (under `HitsThreshold` at the
tighter threshold `ρ₁`). -/
theorem hitTime_anti_threshold {D U : Type*} {loss : D → U → ℝ} {ρ₁ ρ₂ : ℝ} {d : D}
    {traj : ℝ≥0 → U} (hρ : ρ₁ ≤ ρ₂) (hhit : HitsThreshold loss ρ₁ d traj) :
    hitTime loss ρ₂ d traj ≤ hitTime loss ρ₁ d traj :=
  csInf_le_csInf (OrderBot.bddBelow _) hhit (fun _ ht => le_trans ht hρ)

@[simp]
theorem scaledHitTime_one {D U : Type*} (loss : D → U → ℝ) (ρ : ℝ) (d : D) (traj : ℝ≥0 → U) :
    scaledHitTime 1 loss ρ d traj = hitTime loss ρ d traj :=
  one_mul _

/-- Stopped parameter law produced by running a `FlowAlgorithm` up to an operational
`StoppingRule`. -/
def FlowAlgorithm.stoppedParamLaw {D U Θ : Type*}
    [MeasurableSpace U] [MeasurableSpace Θ]
    (F : FlowAlgorithm D U Θ) (rule : StoppingRule D U ℝ≥0) (d : D) : Measure Θ :=
  F.init.map fun u₀ => F.params (F.traj d (rule d (fun t => F.traj d t u₀)) u₀)

/-- Stopping at a fixed constant time `t` recovers the flow algorithm's parameter law at `t`. -/
theorem FlowAlgorithm.stoppedParamLaw_const {D U Θ : Type*}
    [MeasurableSpace U] [MeasurableSpace Θ]
    (F : FlowAlgorithm D U Θ) (d : D) (t : ℝ≥0)
    (hparams : Measurable F.params) (htraj : Measurable (F.traj d t)) :
    F.stoppedParamLaw (fun _ _ => t) d = F.toAlgorithm.paramLaw d t := by
  unfold FlowAlgorithm.stoppedParamLaw Algorithm.paramLaw
  rw [FlowAlgorithm.toAlgorithm_stateLaw, FlowAlgorithm.toAlgorithm_params,
    Measure.map_map hparams htraj]
  rfl

/-- Under probability initialization and measurability of the stopped parameter map, the stopped
parameter law is a probability measure. -/
theorem FlowAlgorithm.isProbabilityMeasure_stoppedParamLaw {D U Θ : Type*}
    [MeasurableSpace U] [MeasurableSpace Θ]
    (F : FlowAlgorithm D U Θ) (rule : StoppingRule D U ℝ≥0) (d : D)
    [IsProbabilityMeasure F.init]
    (hmeas : Measurable fun u₀ => F.params (F.traj d (rule d (fun t => F.traj d t u₀)) u₀)) :
    IsProbabilityMeasure (F.stoppedParamLaw rule d) :=
  (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-! ## Continuous-Time Stochastic Markov Semigroup Algorithms (`T = ℝ≥0`) -/

/-- Continuous-time stochastic Markov semigroup algorithm (`T = ℝ≥0`, covering Langevin diffusion
and continuous-time SGD SDEs). -/
structure MarkovFlowAlgorithm (D U Θ : Type*) [MeasurableSpace U] where
  init : Measure U
  kernel : D → ℝ≥0 → Kernel U U
  kernel_zero : ∀ d, kernel d 0 = Kernel.id
  params : U → Θ

namespace MarkovFlowAlgorithm

variable {D U Θ : Type*} [MeasurableSpace U]

/-- Canonical embedding into unified `Algorithm ℝ≥0 D U Θ` (uses Mathlib `Measure.id_comp`). -/
def toAlgorithm (M : MarkovFlowAlgorithm D U Θ) : Algorithm ℝ≥0 D U Θ where
  init := M.init
  stateLaw := fun d t => (M.kernel d t) ∘ₘ M.init
  stateLaw_zero := fun d => by
    rw [M.kernel_zero d, Measure.id_comp]
  params := M.params

@[simp]
theorem toAlgorithm_init (M : MarkovFlowAlgorithm D U Θ) :
    M.toAlgorithm.init = M.init := rfl

@[simp]
theorem toAlgorithm_stateLaw (M : MarkovFlowAlgorithm D U Θ) (d : D) (t : ℝ≥0) :
    M.toAlgorithm.stateLaw d t = (M.kernel d t) ∘ₘ M.init := rfl

@[simp]
theorem toAlgorithm_params (M : MarkovFlowAlgorithm D U Θ) :
    M.toAlgorithm.params = M.params := rfl

/-- Under probability initialization and Markov transition kernels, every state law of a
`MarkovFlowAlgorithm` is a probability measure. -/
theorem isProbabilityMeasure_stateLaw (M : MarkovFlowAlgorithm D U Θ) (d : D) (t : ℝ≥0)
    [IsProbabilityMeasure M.init] [IsMarkovKernel (M.kernel d t)] :
    IsProbabilityMeasure (M.toAlgorithm.stateLaw d t) := by
  rw [toAlgorithm_stateLaw]
  infer_instance

end MarkovFlowAlgorithm

end OpenTheory.Objects.Optimizer
