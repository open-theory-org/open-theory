import Foundations.Optimization.Optimizers
import Assumptions.Algorithm
import Assumptions.Basic

/-! # TorchLean first-order optimizer adapters for `Assumptions.Algorithm` and `Assumptions.Setting`

Wraps TorchLean's verified per-tensor first-order optimizer state machines (`Optim.SGD`,
`Optim.MomentumSGD`, `Optim.Adam`, `Optim.AdamW`, already anchored in
`Foundations.Optimization.Optimizers`) directly into `OpenTheory.Assumptions.Algorithm`,
without re-implementing update equations or silently injecting `MeasurableSpace` instances.

Proves:
* Deterministic transition predicates (`sgdAlgorithm_step_deterministic`,
  `momentumAlgorithm_step_deterministic`, `adamAlgorithm_step_deterministic`,
  `adamWAlgorithm_step_deterministic`) and deterministic initialization lemmas;
* Exact agreement of `sgdStep` parameters with Hilbert-space `Optim.GD.step`
  (`sgdAlgorithm_step_eq_gd`, via `OpenTheory.Optimizer.sgd_eq_step`);
* Exact bias-correction step counters after one step and after `k` iterated steps for Adam and
  AdamW (`adamAlgorithm_first_step_count`, `adamAlgorithm_iter_stepCount`,
  `adamWAlgorithm_first_step_count`, `adamWAlgorithm_iter_stepCount`);
* Zero weight-decay equivalence between AdamW and Adam (`adamWAlgorithm_zero_wd_eq_adam_params`);
* General deterministic trajectory-to-Dirac law theorem (`deterministic_stateLaw_eq_dirac`)
  and `Setting.withAlgorithm` integration (`setting_with_sgdAlgorithm_law`).
-/

noncomputable section

open MeasureTheory TorchLean Spec OpenTheory.Assumptions

namespace OpenTheory.Generative

/-! ## State-space abbreviations -/

/-- Combined parameter + optimizer state for TorchLean `Optim.SGD` over `ℝ`. -/
abbrev SGDState (s : Shape) := Optim.Step ℝ s (Optim.SGD.State ℝ s)

/-- Combined parameter + optimizer state for TorchLean `Optim.MomentumSGD` over `ℝ`. -/
abbrev MomentumState (s : Shape) := Optim.Step ℝ s (Optim.MomentumSGD.State ℝ s)

/-- Combined parameter + optimizer state for TorchLean `Optim.Adam` over `ℝ`. -/
abbrev AdamState (s : Shape) := Optim.Step ℝ s (Optim.Adam.State ℝ s)

/-- Combined parameter + optimizer state for TorchLean `Optim.AdamW` over `ℝ`. -/
abbrev AdamWState (s : Shape) := Optim.Step ℝ s (Optim.AdamW.State ℝ s)

/-! ## Deterministic one-step transitions and iterated trajectories -/

/-- One deterministic SGD state transition given a caller-supplied gradient oracle `grad`. -/
def sgdStep {D : Type*} {s : Shape} (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s)
    (t : ℕ) (d : D) (u : SGDState s) : SGDState s :=
  Optim.SGD.update u.optimizerState u.parameters (grad t d u.parameters)

/-- One deterministic Momentum-SGD state transition given a gradient oracle `grad`. -/
def momentumStep {D : Type*} {s : Shape} (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s)
    (t : ℕ) (d : D) (u : MomentumState s) : MomentumState s :=
  Optim.MomentumSGD.update u.optimizerState u.parameters (grad t d u.parameters)

/-- One deterministic Adam state transition given a gradient oracle `grad`. -/
def adamStep {D : Type*} {s : Shape} (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s)
    (t : ℕ) (d : D) (u : AdamState s) : AdamState s :=
  Optim.Adam.update u.optimizerState u.parameters (grad t d u.parameters)

/-- One deterministic AdamW state transition given a gradient oracle `grad`. -/
def adamWStep {D : Type*} {s : Shape} (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s)
    (t : ℕ) (d : D) (u : AdamWState s) : AdamWState s :=
  Optim.AdamW.update u.optimizerState u.parameters (grad t d u.parameters)

/-- Iterated deterministic state trajectory `u₀, u₁, …, u_k` under transition rule `upd`. -/
def iterStep {D U : Type*} (upd : ℕ → D → U → U) (u₀ : U) (d : D) : ℕ → U
  | 0 => u₀
  | t + 1 => upd t d (iterStep upd u₀ d t)

/-! ## `Assumptions.Algorithm` adapters for TorchLean optimizers -/

/-- Wrap TorchLean's `Optim.SGD` as an `Assumptions.Algorithm` initialized at `p₀`. -/
def sgdAlgorithm {D : Type*} {s : Shape} [MeasurableSpace (SGDState s)]
    (lr : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm D (SGDState s) (Tensor ℝ s) where
  init := Measure.dirac ⟨Optim.SGD.init lr p₀, p₀⟩
  step := fun t d u => Measure.dirac (sgdStep grad t d u)
  params := Optim.Step.parameters

/-- Wrap TorchLean's `Optim.MomentumSGD` as an `Assumptions.Algorithm` initialized at `p₀`. -/
def momentumAlgorithm {D : Type*} {s : Shape} [MeasurableSpace (MomentumState s)]
    (lr momentum : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm D (MomentumState s) (Tensor ℝ s) where
  init := Measure.dirac ⟨Optim.MomentumSGD.init lr momentum p₀, p₀⟩
  step := fun t d u => Measure.dirac (momentumStep grad t d u)
  params := Optim.Step.parameters

/-- Wrap TorchLean's `Optim.Adam` as an `Assumptions.Algorithm` initialized at `p₀`. -/
def adamAlgorithm {D : Type*} {s : Shape} [MeasurableSpace (AdamState s)]
    (lr b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm D (AdamState s) (Tensor ℝ s) where
  init := Measure.dirac ⟨Optim.Adam.init lr b₁ b₂ ε p₀, p₀⟩
  step := fun t d u => Measure.dirac (adamStep grad t d u)
  params := Optim.Step.parameters

/-- Wrap TorchLean's `Optim.AdamW` as an `Assumptions.Algorithm` initialized at `p₀`. -/
def adamWAlgorithm {D : Type*} {s : Shape} [MeasurableSpace (AdamWState s)]
    (lr wd b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm D (AdamWState s) (Tensor ℝ s) where
  init := Measure.dirac ⟨Optim.AdamW.init lr wd b₁ b₂ ε p₀, p₀⟩
  step := fun t d u => Measure.dirac (adamWStep grad t d u)
  params := Optim.Step.parameters

/-! ## Determinism, initialization, and TorchLean optimizer transition theorems -/

/-- `sgdAlgorithm` has deterministic transitions governed by `sgdStep`. -/
theorem sgdAlgorithm_step_deterministic {D : Type*} {s : Shape} [MeasurableSpace (SGDState s)]
    (lr : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm.Deterministic (sgdAlgorithm lr p₀ grad) (sgdStep grad) :=
  fun _ _ _ => rfl

/-- `momentumAlgorithm` has deterministic transitions governed by `momentumStep`. -/
theorem momentumAlgorithm_step_deterministic {D : Type*} {s : Shape}
    [MeasurableSpace (MomentumState s)] (lr momentum : ℝ) (p₀ : Tensor ℝ s)
    (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm.Deterministic (momentumAlgorithm lr momentum p₀ grad) (momentumStep grad) :=
  fun _ _ _ => rfl

/-- `adamAlgorithm` has deterministic transitions governed by `adamStep`. -/
theorem adamAlgorithm_step_deterministic {D : Type*} {s : Shape} [MeasurableSpace (AdamState s)]
    (lr b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm.Deterministic (adamAlgorithm lr b₁ b₂ ε p₀ grad) (adamStep grad) :=
  fun _ _ _ => rfl

/-- `adamWAlgorithm` has deterministic transitions governed by `adamWStep`. -/
theorem adamWAlgorithm_step_deterministic {D : Type*} {s : Shape} [MeasurableSpace (AdamWState s)]
    (lr wd b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm.Deterministic (adamWAlgorithm lr wd b₁ b₂ ε p₀ grad) (adamWStep grad) :=
  fun _ _ _ => rfl

/-- `sgdAlgorithm` starts at the deterministic initial state `⟨Optim.SGD.init lr p₀, p₀⟩`. -/
theorem sgdAlgorithm_deterministicInit {D : Type*} {s : Shape} [MeasurableSpace (SGDState s)]
    (lr : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm.DeterministicInit (sgdAlgorithm lr p₀ grad) ⟨Optim.SGD.init lr p₀, p₀⟩ :=
  rfl

/-- `adamAlgorithm` starts at the deterministic initial state with zero moments and step count `0`. -/
theorem adamAlgorithm_deterministicInit {D : Type*} {s : Shape} [MeasurableSpace (AdamState s)]
    (lr b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) :
    Algorithm.DeterministicInit (adamAlgorithm lr b₁ b₂ ε p₀ grad)
      ⟨Optim.Adam.init lr b₁ b₂ ε p₀, p₀⟩ :=
  rfl

/-- One `sgdStep` updates parameters identically to Hilbert-space `Optim.GD.step`
(reusing `OpenTheory.Optimizer.sgd_eq_step`). -/
theorem sgdAlgorithm_step_eq_gd {D : Type*} {s : Shape}
    (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) (t : ℕ) (d : D) (u : SGDState s) :
    (sgdStep grad t d u).parameters =
      Optim.GD.step u.optimizerState.learningRate (fun _ => grad t d u.parameters) u.parameters :=
  OpenTheory.Optimizer.sgd_eq_step u.optimizerState u.parameters (grad t d u.parameters)

/-- After one `adamStep` from initialization, the Adam bias-correction step counter equals `1`
(reusing `OpenTheory.Optimizer.adam_first_step`). -/
theorem adamAlgorithm_first_step_count {D : Type*} {s : Shape}
    (lr b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) (d : D) :
    (adamStep grad 0 d ⟨Optim.Adam.init lr b₁ b₂ ε p₀, p₀⟩).optimizerState.stepCount = 1 :=
  OpenTheory.Optimizer.adam_first_step lr b₁ b₂ ε p₀ (grad 0 d p₀)

/-- After `k` iterated `adamStep` updates from initialization, the Adam step counter equals `k`. -/
theorem adamAlgorithm_iter_stepCount {D : Type*} {s : Shape}
    (lr b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s)
    (d : D) (k : ℕ) :
    (iterStep (adamStep grad) ⟨Optim.Adam.init lr b₁ b₂ ε p₀, p₀⟩ d k).optimizerState.stepCount =
      k := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp only [iterStep, adamStep, Optim.Adam.update_stepCount, ih]

/-- After one `adamWStep` from initialization, the AdamW step counter equals `1`. -/
theorem adamWAlgorithm_first_step_count {D : Type*} {s : Shape}
    (lr wd b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) (d : D) :
    (adamWStep grad 0 d ⟨Optim.AdamW.init lr wd b₁ b₂ ε p₀, p₀⟩).optimizerState.stepCount = 1 := by
  simp [adamWStep, Optim.AdamW.init]

/-- After `k` iterated `adamWStep` updates from initialization, the AdamW step counter equals `k`. -/
theorem adamWAlgorithm_iter_stepCount {D : Type*} {s : Shape}
    (lr wd b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s)
    (d : D) (k : ℕ) :
    (iterStep (adamWStep grad) ⟨Optim.AdamW.init lr wd b₁ b₂ ε p₀, p₀⟩ d k).optimizerState.stepCount =
      k := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp only [iterStep, adamWStep, Optim.AdamW.update_stepCount, ih]

/-- When weight decay is zero, one `adamWStep` produces the exact same updated parameters as
`adamStep` on the corresponding Adam state (reusing TorchLean's
`Optim.AdamW.update_weight_decay_zero_parameters_eq_adam_real`). -/
theorem adamWAlgorithm_zero_wd_eq_adam_params {D : Type*} {s : Shape}
    (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) (t : ℕ) (d : D) (u : AdamWState s)
    (hwd : u.optimizerState.weightDecay = 0) :
    (adamWStep grad t d u).parameters =
      (adamStep grad t d
        ⟨{ learningRate := u.optimizerState.learningRate
           beta1 := u.optimizerState.beta1
           beta2 := u.optimizerState.beta2
           epsilon := u.optimizerState.epsilon
           firstMoment := u.optimizerState.firstMoment
           secondMoment := u.optimizerState.secondMoment
           stepCount := u.optimizerState.stepCount }, u.parameters⟩).parameters :=
  Optim.AdamW.update_weight_decay_zero_parameters_eq_adam_real
    u.optimizerState u.parameters (grad t d u.parameters) hwd

/-- For any deterministic `Assumptions.Algorithm` with deterministic initialization `u₀` and
measurable step kernels, the state law after `t` steps is the Dirac mass at `iterStep upd u₀ d t`. -/
theorem deterministic_stateLaw_eq_dirac {D U Θ : Type*} [MeasurableSpace U]
    {A : Algorithm D U Θ} {u₀ : U} {upd : ℕ → D → U → U}
    (hinit : Algorithm.DeterministicInit A u₀)
    (hdet : Algorithm.Deterministic A upd)
    (hmeas : ∀ t d, Measurable (A.step t d))
    (d : D) (t : ℕ) :
    A.stateLaw d t = Measure.dirac (iterStep upd u₀ d t) := by
  induction t with
  | zero =>
    exact hinit
  | succ t ih =>
    rw [Algorithm.stateLaw, ih, Measure.dirac_bind (hmeas t d), hdet t d]
    rfl

/-- Linking `sgdAlgorithm` into an `Assumptions.Setting` via `Setting.withAlgorithm` preserves
the data law and yields deterministic `sgdStep` dynamics. -/
theorem setting_with_sgdAlgorithm_deterministic {X Y O : Type*} {n : ℕ} {s : Shape}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace (SGDState s)]
    (base : Setting X Y O (Tensor ℝ s) (SGDState s) n)
    (lr : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → (Fin n → X × Y) → Tensor ℝ s → Tensor ℝ s) :
    (base.withAlgorithm (sgdAlgorithm lr p₀ grad)).law = base.law ∧
      Algorithm.Deterministic (base.withAlgorithm (sgdAlgorithm lr p₀ grad)).algorithm (sgdStep grad) :=
  ⟨rfl, sgdAlgorithm_step_deterministic lr p₀ grad⟩

end OpenTheory.Generative
