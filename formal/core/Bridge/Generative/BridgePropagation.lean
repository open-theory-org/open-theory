import Bridge.Generative.Rules
import Bridge.Limits
import Bridge.Invariance
import Bridge.Transfer
import Bridge.Generative.GroupLawTester
import Bridge.Generative.FoldedModTester
import Models.Basic
import Foundations.Probability.Wasserstein
import Foundations.Probability.Pinsker
import Assumptions.Generative.Contexts
import Assumptions.Generative.ContextCanonical
import Assumptions.Generative.Guarded
import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Theory.Training.Dynamics.MLPContractive
import Theory.Training.Dynamics.MLPLocalSharpness
import Theory.Training.Dynamics.PreconditionedDescent
import Theory.Learning.TrajectoryGeneralization
import Theory.Learning.RidgeRisk
import Theory.Learning.TrainedRidge
import Theory.Generative.ContinuousFeatureLearning
import Theory.Generative.DepthSeparationAndHierarchy
import Theory.Generative.SequenceArchSeparation
import Theory.Generative.MeasureStabilityTransfer
import Theory.Generative.ExpandedAssumptionsTheory
import Mathlib.Analysis.Analytic.Basic

/-! # Systematic Quantitative Bridge Lattice Propagation (`Bridge/Generative/BridgePropagation.lean`)

Establishes reusable **lattice-level Bridge classification and propagation theorems** across the
three exhaustive Bridge regimes (`FOUNDATIONS.md §5.4`):

1. **Computable White-Box Checkability Propagation (`ε = 0, δ = 0`):**
   - `bridge_whitebox_conjunction` & `bridge_whitebox_weaken`: structural closure of white-box
     checkability under conjunction and logical weakening.
   - `bridge_whitebox_nat_costVector_budget` & `bridge_whitebox_costVector_add`: executable `ℕ`
     (`NatCostBudget`, `checkNatCostBudget`) certification of multi-resource `CostVector` budgets
     and additive composition.
   - `bridge_whitebox_rat_twoLayerNet_hyperparams` & `bridge_whitebox_rat_trajectoryBall`:
     executable `ℚ` (`checkRatMLPContractive`, `checkRatTrajectoryBall`) certification of
     `TwoLayerNet` weight bounds, contraction rate (`nonlinearRate < 1`), and trajectory-ball
     containment (`u ∈ trajectoryBall p rad`).
   - `bridge_whitebox_rat_preconditioned_curvature`: executable `ℚ` (`checkRatAnisotropicCurvature`)
     certification of anisotropic sharpness positivity (`∀ i, 0 < S i`) and domination.
   - `bridge_whitebox_finite_class_card`: executable `Nat.decLe` certification of
     `Architecture.FiniteClass` and `Fintype.card Θ ≤ K`.
2. **Black-Box Testability & Transfer Propagation:**
   - `bridge_testable_superset_inherit`: lattice inheritance of `LocalToGlobal` and `Near`
     localization from a stronger target set `T₁ ⊆ T₂` to any weaker target set `T₂`.
   - `bridge_testable_cyclic_shift_invariance`: instantiates `Bridge.Invariance.locate_invariance`
     for additive cyclic-shift groups (`ZMod d` / CNN translation invariance), proving black-box
     query testability with constant `1`.
   - `bridge_whitebox_plus_blackbox_coupled`: combining an exact white-box check (`ε = 0, δ = 0`)
     with an independent black-box localization test (`δ_loc`) and training generalization bound
     (`δ_train`) on a coupled product space yields failure probability `≤ δ_loc + δ_train`.
3. **Provable Untestability Propagation (`Bridge.Limits`):**
   - `bridge_untestable_iid_subfamily`: downward propagation of `mixtureOfIID_undetectable'` to
     ANY subfamily `laws' ⊆ laws` — proving that single-dataset sample testing cannot separate
     `Sampling.IID` from `Sampling.MixtureOfIID` on any assumption class in the lattice!
   - `bridge_untestable_ae_noninvariant_property`: general sample-access no-go theorem for ANY
     target property `P : (X → Y) → Prop` that is not invariant under `μ`-a.e. equality
     (simultaneously covering pointwise continuity, Lipschitzness, smoothness, and everywhere
     margin on atomless populations).
   - `bridge_untestable_fixed_design_outside_support`: proves that under fixed-design sampling
     `Sampling.labelled`, any target property differing solely outside the observed design inputs
     `Set.range x` yields the exact same dataset distribution and is provably untestable.

Zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`.
-/

open MeasureTheory ProbabilityTheory OpenTheory OpenTheory.Assumptions OpenTheory.Bridge
open OpenTheory.Generative
open scoped ENNReal NNReal

namespace OpenTheory.Bridge.Generative.BridgePropagation

/-! ## 1. Computable Executable White-Box Checkers & Lattice Propagation -/

/-- Computable natural-number 5-axis resource vector (`NatCostBudget`), embedding directly into
`CostVector` over `ℝ≥0∞` without `Classical.choice`. -/
structure NatCostBudget where
  params : ℕ
  flops : ℕ
  memory : ℕ
  latency : ℕ
  queries : ℕ
  deriving DecidableEq, Repr

/-- Exact embedding of a finite natural-number resource count into `CostVector`. -/
def NatCostBudget.toCostVector (c : NatCostBudget) : CostVector where
  params := c.params
  flops := c.flops
  memory := c.memory
  latency := c.latency
  queries := c.queries

/-- Executable `Bool` checker for 5-axis natural-number resource budgets (`NatCostBudget`). -/
def checkNatCostBudget (c B : NatCostBudget) : Bool :=
  decide (c.params ≤ B.params) && decide (c.flops ≤ B.flops) &&
  decide (c.memory ≤ B.memory) && decide (c.latency ≤ B.latency) &&
  decide (c.queries ≤ B.queries)

/-- Executable `Bool` checker for rational `TwoLayerNet` contractive hyperparameters and readout
weight bounds (`ℚ` arithmetic, zero `Classical.choice`). -/
def checkRatMLPContractive (m n : ℕ) (η lam A L E : ℚ) (w2 : Fin m → ℚ) : Bool :=
  decide (0 < n) && decide (0 < η) && decide (0 < lam) &&
  decide (0 ≤ A) && decide (0 ≤ L) && decide (0 ≤ E) &&
  decide (η * lam ≤ 1) && decide (((m : ℚ) ^ 2) * A ^ 2 * L ^ 2 * E < lam) &&
  decide (∀ i : Fin m, |w2 i| ≤ A)

/-- Executable `Bool` checker for rational parameter-vector containment in an `ℓ₂` trajectory ball. -/
def checkRatTrajectoryBall (p : ℕ) (u : Fin p → ℚ) (rad : ℚ) : Bool :=
  decide (0 ≤ rad) && decide ((∑ i : Fin p, (u i) ^ 2) ≤ rad ^ 2)

/-- Executable `Bool` checker for rational anisotropic sharpness positivity and upper domination. -/
def checkRatAnisotropicCurvature (p : ℕ) (S : Fin p → ℚ) (S_max : ℚ) : Bool :=
  decide (0 < S_max) && decide (∀ i : Fin p, 0 < S i ∧ S i ≤ S_max)

/-- **White-box conjunction closure**: if `P₁` and `P₂` are each certified by decidable white-box
boolean checks `b₁, b₂`, their conjunction `P₁ ∧ P₂` is white-box certified by `b₁ && b₂`. -/
theorem bridge_whitebox_conjunction {P₁ P₂ : Prop} {b₁ b₂ : Bool}
    (h₁ : b₁ = true → P₁) (h₂ : b₂ = true → P₂)
    (hchk : (b₁ && b₂) = true) : P₁ ∧ P₂ := by
  simp only [Bool.and_eq_true] at hchk
  exact ⟨h₁ hchk.1, h₂ hchk.2⟩

/-- **White-box weakening propagation**: if a stronger assumption `P` is white-box certified and
entails `Q`, then `Q` is automatically white-box certified by the exact same checker. -/
theorem bridge_whitebox_weaken {P Q : Prop} {b : Bool}
    (himp : P → Q) (hP : b = true → P) (hchk : b = true) : Q :=
  himp (hP hchk)

/-- **Executable white-box `CostVector` budget check**: the checker `checkNatCostBudget` runs
purely in computable `ℕ` arithmetic (zero `Classical.choice` in the executable checker) and
certifies all five `ℝ≥0∞` coordinates of `c.toCostVector ≤ B.toCostVector`. -/
theorem bridge_whitebox_nat_costVector_budget (c B : NatCostBudget)
    (hchk : checkNatCostBudget c B = true) :
    c.toCostVector ≤ B.toCostVector := by
  unfold checkNatCostBudget at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact ⟨Nat.cast_le.mpr hchk.1.1.1.1, Nat.cast_le.mpr hchk.1.1.1.2, Nat.cast_le.mpr hchk.1.1.2,
    Nat.cast_le.mpr hchk.1.2, Nat.cast_le.mpr hchk.2⟩

/-- **White-box compositional `CostVector` additivity**: if two component models satisfy white-box
resource budgets `c₁ ≤ B₁` and `c₂ ≤ B₂`, their composed cost satisfies `c₁ + c₂ ≤ B₁ + B₂`. -/
theorem bridge_whitebox_costVector_add {c₁ c₂ B₁ B₂ : CostVector}
    (h₁ : c₁ ≤ B₁) (h₂ : c₂ ≤ B₂) : c₁ + c₂ ≤ B₁ + B₂ :=
  ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2.1 h₂.2.1, add_le_add h₁.2.2.1 h₂.2.2.1,
   add_le_add h₁.2.2.2.1 h₂.2.2.2.1, add_le_add h₁.2.2.2.2 h₂.2.2.2.2⟩

/-- Natural-number arithmetic specification for pure `ℕ` order, primality, divisibility, and
nonzero white-box checks (computable, zero `Classical.choice`). -/
structure NatArithSpec where
  pMod : ℕ
  qMod : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

/-- Natural-number triple `(pMod, qMod, nSample)` for the folded modular-addition sample-size
threshold check. -/
structure FoldedRatioSpec where
  pMod : ℕ
  qMod : ℕ
  nSample : ℕ
  deriving DecidableEq, Repr

/-- Executable `Bool` checker for pure natural-number order, primality, divisibility, and
nonzero constraints (`ℕ` arithmetic, zero `Classical.choice`). -/
def checkNatArithGuard (spec : NatArithSpec) : Bool :=
  decide (spec.pMod ≠ 0) && decide (Nat.Prime spec.pMod) && decide (¬ spec.qMod ∣ spec.pMod) &&
    decide (spec.lo ≤ spec.hi) && decide (spec.qMod < spec.pMod)

/-- Executable `Bool` checker for the exact integer form of the folded modular-addition sample-size
threshold `(n : ℝ) ≤ (p : ℝ) * (p : ℝ) / (8 * (q : ℝ))`. -/
def checkNatFoldedSampleRatio (spec : FoldedRatioSpec) : Bool :=
  decide (if spec.qMod = 0 then spec.nSample = 0 else 8 * spec.qMod * spec.nSample ≤ spec.pMod * spec.pMod)

/-- Executable `Bool` checker for single-row agreement of two relabelled modular-addition targets
over finite `ZMod p`. -/
def checkRelabelRowAgreement (p : ℕ) [NeZero p]
    (π₁ π₂ : Equiv.Perm (ZMod p)) (a : ZMod p) : Bool :=
  decide (a ≠ π₁ 0) &&
    decide (∀ b : ZMod p, b ≠ π₁ 0 →
      π₁ (π₁.symm a + π₁.symm b) = π₂ (π₂.symm a + π₂.symm b))

/-- Executable `Bool` checker for realizability of a finite labeled sequence by some
relabelled modular-addition target over `ZMod p`. -/
def checkRelabelRealizable (p T : ℕ) [NeZero p]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod p) : Bool :=
  decide (∃ π : Equiv.Perm (ZMod p),
    ∀ t : Fin T, π (π.symm (seq t).1.1 + π.symm (seq t).1.2) = (seq t).2)

/-- Executable `Bool` checker for realizability of a finite labeled sequence by some
folded modular-addition target over `ZMod p × ZMod p → ZMod qMod`. -/
def checkFoldedRealizable (p qMod T : ℕ) [NeZero p] [NeZero qMod]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod qMod) : Bool :=
  decide (∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)),
    ∀ t : Fin T,
      π_out ((((π_in.symm (seq t).1.1 + π_in.symm (seq t).1.2).val : ℕ) : ZMod qMod)) = (seq t).2)

/-- Computable state-transition fold for finite-state causal recurrent models on `Fin K`. -/
def execCausalRecurrentPred {K M : ℕ} {S : Type*}
    (init : S) (step : S → Fin K → S) (readout : S → Fin K → Fin K)
    (keys vals : Fin M → Fin K) (queryIdx : Fin M) : Fin K :=
  let st := Fin.foldl (2 * M) (fun s (i : Fin (2 * M)) =>
    let tok := if i.val % 2 = 0 then keys ⟨i.val / 2, by omega⟩ else vals ⟨i.val / 2, by omega⟩
    step s tok) init
  readout st (keys queryIdx)

/-- Executable `Bool` checker verifying that a finite-state causal recurrent model solves
Associative Recall on EVERY distinct-key prompt of length `M` over alphabet `Fin K` (`M ≤ K`). -/
def checkFiniteStateAR (K M : ℕ) {S : Type*}
    (init : S) (step : S → Fin K → S) (readout : S → Fin K → Fin K) : Bool :=
  decide (M ≤ K) &&
    decide (∀ (keys : Fin M → Fin K) (vals : Fin M → Fin K) (qIdx : Fin M),
      Function.Injective keys →
        execCausalRecurrentPred init step readout keys vals qIdx = vals qIdx)

/-- **Executable white-box pure-`ℕ` arithmetic guard certification**: `checkNatArithGuard` runs
purely in computable `ℕ` arithmetic (zero `Classical.choice`) and certifies `NeZero spec.pMod`,
`Nat.Prime spec.pMod`, `¬ spec.qMod ∣ spec.pMod`, `spec.lo ≤ spec.hi`, and `spec.qMod < spec.pMod`. -/
theorem bridge_whitebox_nat_arith_decidable (spec : NatArithSpec)
    (hchk : checkNatArithGuard spec = true) :
    NeZero spec.pMod ∧ Nat.Prime spec.pMod ∧ ¬ spec.qMod ∣ spec.pMod ∧
      spec.lo ≤ spec.hi ∧ spec.qMod < spec.pMod := by
  unfold checkNatArithGuard at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hp0, hprime⟩, hndvd⟩, hab⟩, hqp⟩
  exact ⟨⟨hp0⟩, hprime, hndvd, hab, hqp⟩

/-- **Executable white-box finite `ZMod p` row-agreement check**: `checkRelabelRowAgreement`
certifies `a ≠ π₁ 0` and full row agreement across `ZMod p` in finite decidable arithmetic. -/
theorem bridge_whitebox_zmod_row_agreement (p : ℕ) [NeZero p]
    (π₁ π₂ : Equiv.Perm (ZMod p)) (a : ZMod p)
    (hchk : checkRelabelRowAgreement p π₁ π₂ a = true) :
    a ≠ π₁ 0 ∧
      ∀ b : ZMod p, b ≠ π₁ 0 →
        Assumptions.Instances.RelabelledModularAddition.relabelTarget π₁ (a, b) =
          Assumptions.Instances.RelabelledModularAddition.relabelTarget π₂ (a, b) := by
  unfold checkRelabelRowAgreement at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨hchk.1, fun b hb => ?_⟩
  exact hchk.2 b hb

/-- **Executable white-box finite `ZMod p` realizability check**: `checkRelabelRealizable`
decides realizability of a finite trace by `RelabelledModularAddition.hypothesisClass p`. -/
theorem bridge_whitebox_relabel_realizable (p T : ℕ) [NeZero p]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod p)
    (hchk : checkRelabelRealizable p T seq = true) :
    ∃ f ∈ Assumptions.Instances.RelabelledModularAddition.hypothesisClass p,
      ∀ t : Fin T, f (seq t).1 = (seq t).2 := by
  unfold checkRelabelRealizable at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨π, hπ⟩
  exact ⟨Assumptions.Instances.RelabelledModularAddition.relabelTarget π, ⟨π, rfl⟩, hπ⟩

/-- **Executable white-box finite folded-mod realizability check**: `checkFoldedRealizable`
decides realizability of a finite trace by `FoldedModularAddition.foldedHypothesisClass p qMod`. -/
theorem bridge_whitebox_folded_realizable (p qMod T : ℕ) [NeZero p] [NeZero qMod]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod qMod)
    (hchk : checkFoldedRealizable p qMod T seq = true) :
    ∃ f ∈ Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass p qMod,
      ∀ t : Fin T, f (seq t).1 = (seq t).2 := by
  unfold checkFoldedRealizable at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨π_in, π_out, hπ⟩
  refine ⟨Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out,
    ⟨(π_in, π_out), rfl⟩, fun t => ?_⟩
  exact hπ t

noncomputable section

/-- **Executable white-box `TwoLayerNet` contractive-hyperparameter check**: `checkRatMLPContractive`
runs purely in computable `ℚ` arithmetic and certifies real-valued positivity `(η, lam)`,
contraction rate `MLPContractive.nonlinearRate < 1`, and readout bounds `|net.W₂ 0 i| ≤ A`. -/
theorem bridge_whitebox_rat_twoLayerNet_hyperparams {d m n : ℕ}
    (net : TwoLayerNet d m) (η lam A L E : ℚ) (w2 : Fin m → ℚ)
    (hw2 : ∀ i : Fin m, net.W₂ 0 i = (w2 i : ℝ))
    (hchk : checkRatMLPContractive m n η lam A L E w2 = true) :
    0 < (η : ℝ) ∧ 0 < (lam : ℝ) ∧
      MLPContractive.nonlinearRate m n (η : ℝ) (lam : ℝ) (A : ℝ) (L : ℝ) (E : ℝ) < 1 ∧
      (∀ i : Fin m, |net.W₂ 0 i| ≤ (A : ℝ)) := by
  unfold checkRatMLPContractive at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hn, hηq⟩, hlamq⟩, hAq⟩, hLq⟩, hEq⟩, hηlamq⟩, hdomq⟩, hwbq⟩
  have hη : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hηq
  have hlam : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlamq
  have hA : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAq
  have hL : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLq
  have hE : (0 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hEq
  have hηlam : (η : ℝ) * (lam : ℝ) ≤ 1 := by exact_mod_cast hηlamq
  have hdom : ((m : ℝ) ^ 2) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) < (lam : ℝ) := by
    exact_mod_cast hdomq
  have hsqrt_m : Real.sqrt (m : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsm : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp
      · have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
        have hsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (m : ℝ) := Real.sqrt_sq hm_nn
    nlinarith
  have hterm_le :
      Real.sqrt (m : ℝ) * (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) ≤
        ((m : ℝ) ^ 2) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) := by
    have hfac : 0 ≤ (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsqrt_m hfac
    linarith
  have hlt_lam :
      Real.sqrt (m : ℝ) * (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) < (lam : ℝ) :=
    lt_of_le_of_lt hterm_le hdom
  have hrate :
      MLPContractive.nonlinearRate m n (η : ℝ) (lam : ℝ) (A : ℝ) (L : ℝ) (E : ℝ) < 1 := by
    apply MLPContractive.nonlinearRate_lt_one_of_lt_lam hn hη hηlam hE
    linarith [hlt_lam]
  refine ⟨hη, hlam, hrate, fun i => ?_⟩
  rw [hw2 i]
  exact_mod_cast hwbq i

/-- **Executable white-box trajectory-ball containment check**: `checkRatTrajectoryBall` runs
purely in computable `ℚ` arithmetic and certifies membership in `TrajectoryGeneralization.trajectoryBall`. -/
theorem bridge_whitebox_rat_trajectoryBall {p : ℕ} (u : Fin p → ℚ) (rad : ℚ)
    (hchk : checkRatTrajectoryBall p u rad = true) :
    (WithLp.toLp 2 (fun i : Fin p => (u i : ℝ)) : Parameters p) ∈
      TrajectoryGeneralization.trajectoryBall p (rad : ℝ) := by
  unfold checkRatTrajectoryBall at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [TrajectoryGeneralization.mem_trajectoryBall]
  have hrad : (0 : ℝ) ≤ (rad : ℝ) := by exact_mod_cast hchk.1
  have hsum : (∑ i : Fin p, ((u i : ℝ)) ^ 2) ≤ (rad : ℝ) ^ 2 := by
    exact_mod_cast hchk.2
  rw [EuclideanSpace.norm_eq]
  have hnorm_sq : ∑ i : Fin p, ‖(u i : ℝ)‖ ^ 2 = ∑ i : Fin p, ((u i : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq]
  calc Real.sqrt (∑ i : Fin p, ((u i : ℝ)) ^ 2)
      ≤ Real.sqrt ((rad : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (rad : ℝ) := Real.sqrt_sq hrad

/-- **Executable white-box anisotropic curvature check**: `checkRatAnisotropicCurvature` runs
purely in computable `ℚ` arithmetic and certifies the coordinate sharpness preconditions of
`PreconditionedDescent`. -/
theorem bridge_whitebox_rat_preconditioned_curvature {p : ℕ} (S : Fin p → ℚ) (S_max : ℚ)
    (hchk : checkRatAnisotropicCurvature p S S_max = true) :
    0 < (S_max : ℝ) ∧ (∀ i : Fin p, 0 < (S i : ℝ)) ∧ (∀ i : Fin p, (S i : ℝ) ≤ (S_max : ℝ)) := by
  unfold checkRatAnisotropicCurvature at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨by exact_mod_cast hchk.1, fun i => by exact_mod_cast (hchk.2 i).1,
    fun i => by exact_mod_cast (hchk.2 i).2⟩

/-- **White-box finite hypothesis class cardinality check**: certifying `Fintype.card Θ ≤ K`
implies both `Architecture.FiniteClass` and `Architecture.CountableClass` (purely computable `Nat.decLe`). -/
theorem bridge_whitebox_finite_class_card {Θ : Type*} [Fintype Θ] (K : ℕ)
    (hchk : decide (Fintype.card Θ ≤ K) = true) :
    Fintype.card Θ ≤ K ∧ Finite Θ ∧ Countable Θ :=
  ⟨of_decide_eq_true hchk, inferInstance, inferInstance⟩

/-! ## 2. Black-Box Testability & Coupled Multi-Axis Transfer Propagation -/

/-- **Lattice inheritance of `LocalToGlobal` property testers**: if a local check satisfies
`LocalToGlobal P Q check T₁ c` for a stronger target class `T₁ ⊆ T₂`, it automatically satisfies
`LocalToGlobal P Q check T₂ c` for every weaker target class `T₂`. -/
theorem bridge_testable_superset_inherit {X Y 𝒬 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒬]
    {P : Measure X} {Q : Measure 𝒬} {check : (X → Y) → 𝒬 → Prop}
    {T₁ T₂ : Set (X → Y)} {c : ℝ≥0∞}
    (hsub : T₁ ⊆ T₂) (hL : LocalToGlobal P Q check T₁ c) :
    LocalToGlobal P Q check T₂ c := by
  intro f
  exact (distToSet_anti (P := P) (f := f) hsub).trans (hL f)

/-- **Black-box query testability of group-invariant / CNN shift-invariant targets**:
direct wrapper around `Bridge.Invariance.locate_invariance` certifying that any finite-group
invariant target class (including cyclic shift invariance for CNNs under `G = Multiplicative (ZMod d)`)
is black-box query-testable with `LocalToGlobal` constant `1` and Hoeffding tail `exp(-2 m t²)`. -/
theorem bridge_testable_group_shift_invariance {X Y G : Type*}
    [Group G] [Fintype G] [MulAction G X]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableConstSMul G X] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Measure X) [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
    {f : X → Y} (hf : Measurable f) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    StatLean.StatisticalLearning.sampleLaw (Bridge.Invariance.queryLaw (G := G) P) m
        {qs | Accepts (Bridge.invarianceCheck fun (g : G) (x : X) => g • x) f τ qs ∧
          ENNReal.ofReal (τ + t) < distToSet P f (Bridge.Invariance.invariantSet G)} ≤
      ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * t ^ 2)) :=
  Bridge.Invariance.locate_invariance (G := G) (τ := τ) P hf ht m

/-- **White-box + Black-box + Training coupled end-to-end composition**:
when a white-box property `WB` holds deterministically (`hwb : b = true → WB`), an independent
black-box tester fails with probability `≤ δ_loc`, and training/evaluation fails with probability
`≤ δ_train`, any end-to-end bad event covered by the union of localization failure and training
failure (given `WB`) has coupled probability `≤ δ_loc + δ_train` — white-box checks add ZERO
statistical failure probability. -/
theorem bridge_whitebox_plus_blackbox_coupled
    {Ω_loc Ω_train : Type*} [MeasurableSpace Ω_loc] [MeasurableSpace Ω_train]
    {μ_loc : Measure Ω_loc} {μ_train : Measure Ω_train}
    [IsProbabilityMeasure μ_loc] [IsProbabilityMeasure μ_train]
    {WB : Prop} {b : Bool} (hwb : b = true → WB) (hchk : b = true)
    {Bad_loc : Set Ω_loc} {Bad_train : Set Ω_train} {Bad_e2e : Set (Ω_loc × Ω_train)}
    {δ_loc δ_train : ℝ≥0∞}
    (hloc : μ_loc Bad_loc ≤ δ_loc) (htrain : μ_train Bad_train ≤ δ_train)
    (hcov : WB → Bad_e2e ⊆ (Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :
    (μ_loc.prod μ_train) Bad_e2e ≤ δ_loc + δ_train := by
  calc (μ_loc.prod μ_train) Bad_e2e
      ≤ (μ_loc.prod μ_train) ((Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :=
        measure_mono (hcov (hwb hchk))
    _ ≤ (μ_loc.prod μ_train) (Bad_loc ×ˢ Set.univ) +
          (μ_loc.prod μ_train) (Set.univ ×ˢ Bad_train) :=
        measure_union_le _ _
    _ = μ_loc Bad_loc * μ_train Set.univ + μ_loc Set.univ * μ_train Bad_train := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = μ_loc Bad_loc + μ_train Bad_train := by
        rw [measure_univ, measure_univ, mul_one, one_mul]
    _ ≤ δ_loc + δ_train := add_le_add hloc htrain

/-! ## 3. Provable Untestability Lattice Propagation (`Bridge.Limits`) -/

/-- **Downward untestability propagation for `Sampling.IID` vs. `Sampling.MixtureOfIID`**:
for ANY subfamily `laws' ⊆ laws` of probability laws (any task/population/architecture/DRO/MLP
assumption region assuming IID sampling), every measurable level-`α` single-dataset test on
`laws` has power at most `α` against every mixture supported on `laws'`. -/
theorem bridge_untestable_iid_subfamily
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {laws' laws : Set (Measure (X × Y))} (hsub : laws' ⊆ laws)
    {M : Measure (Measure (X × Y))} [IsProbabilityMeasure M]
    {S : Measure (Fin n → X × Y)}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws' ∧ IsProbabilityMeasure ρ)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → X × Y) → ℝ≥0∞} (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ →
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw ρ n) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α :=
  Bridge.Limits.mixtureOfIID_undetectable'
    (hM.mono fun _ h => ⟨hsub h.1, h.2⟩) hS hφ hφ_one hLevel

/-- **General sample-access untestability of `P`-a.e.-non-invariant target properties**:
for ANY target property `PropF : (X → Y) → Prop` that fails to be preserved by `P`-a.e. equality
(there exist measurable `f, g` with `f =ᵐ[P] g`, `PropF f`, and `¬ PropF g`), any measurable
`n`-sample IID test with rejection rate `≤ α` on `PropF` has rejection rate `≤ α` on the
counter-target `g` (`¬ PropF g`). Simultaneously classifies pointwise continuity, Lipschitzness,
differentiability, and everywhere margin on atomless populations as `provably-untestable`. -/
theorem bridge_untestable_ae_noninvariant_property
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {PropF : (X → Y) → Prop} {n : ℕ}
    (hnoninv : ∃ f g : X → Y, Measurable f ∧ Measurable g ∧ f =ᵐ[P] g ∧ PropF f ∧ ¬ PropF g)
    {φ : (Fin n → X × Y) → ℝ≥0∞} {α : ℝ≥0∞}
    (hLevel : ∀ f : X → Y, (hf : Measurable f) → PropF f →
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
        (dataLaw P (Kernel.deterministic f hf)) n) ≤ α) :
    ∃ (g : X → Y) (hg : Measurable g), ¬ PropF g ∧
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
        (dataLaw P (Kernel.deterministic g hg)) n) ≤ α := by
  obtain ⟨f, g, hf, hg, hfg, hPf, hnotPg⟩ := hnoninv
  refine ⟨g, hg, hnotPg, ?_⟩
  rw [← Bridge.Limits.untestable_of_ae_eq hf hg hfg n]
  exact hLevel f hf hPf

/-- **Fixed-design out-of-support untestability**: under fixed-design sampling `Sampling.labelled`
at design points `x : Fin n → X`, ANY target property `PropF` for which two measurable targets
agree on all design points (`∀ i, f (x i) = g (x i)`) while `PropF f ∧ ¬ PropF g` is provably
untestable (every level-`α` measurable test on `PropF` has power `≤ α` on `g`). -/
theorem bridge_untestable_fixed_design_outside_support
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {x : Fin n → X} {PropF : (X → Y) → Prop}
    (hextrap : ∃ f g : X → Y, Measurable f ∧ Measurable g ∧
      (∀ i, f (x i) = g (x i)) ∧ PropF f ∧ ¬ PropF g)
    {φ : (Fin n → X × Y) → ℝ≥0∞} {α : ℝ≥0∞}
    (hLevel : ∀ f : X → Y, (hf : Measurable f) → PropF f →
      (∫⁻ d, φ d ∂Sampling.labelled (Kernel.deterministic f hf) x) ≤ α) :
    ∃ (g : X → Y) (hg : Measurable g), ¬ PropF g ∧
      (∫⁻ d, φ d ∂Sampling.labelled (Kernel.deterministic g hg) x) ≤ α := by
  obtain ⟨f, g, hf, hg, heqOn, hPf, hnotPg⟩ := hextrap
  refine ⟨g, hg, hnotPg, ?_⟩
  rw [← Bridge.Limits.labelled_eq_of_eqOn hf hg heqOn]
  exact hLevel f hf hPf

/-! ## 4. Domain-Matched Non-Vacuity Witnesses for Bridge Propagation Rules -/

/-- **Domain-matched witness for computable white-box Bridge checkers**: exhibits concrete inputs
passing `checkNatCostBudget`, `checkRatMLPContractive`, `checkRatTrajectoryBall`,
`checkRatAnisotropicCurvature`, and `Fintype.card Bool ≤ 2` via executable boolean evaluation. -/
theorem witness_bridgeProp_computable_whitebox :
    ∃ (c B : NatCostBudget) (w2 : Fin 1 → ℚ) (u : Fin 1 → ℚ) (S : Fin 2 → ℚ),
      checkNatCostBudget c B = true ∧
      c.toCostVector ≤ B.toCostVector ∧
      checkRatMLPContractive 1 1 (1 / 4) 2 1 1 1 w2 = true ∧
      checkRatTrajectoryBall 1 u 1 = true ∧
      checkRatAnisotropicCurvature 2 S 10 = true ∧
      decide (Fintype.card Bool ≤ 2) = true := by
  let c : NatCostBudget := { params := 1, flops := 2, memory := 3, latency := 4, queries := 5 }
  let B : NatCostBudget := { params := 10, flops := 20, memory := 30, latency := 40, queries := 50 }
  let w2 : Fin 1 → ℚ := fun _ => 1
  let u : Fin 1 → ℚ := fun _ => 0
  let S : Fin 2 → ℚ := ![1, 10]
  have hcost : checkNatCostBudget c B = true := by decide
  have hmlp : checkRatMLPContractive 1 1 (1 / 4) 2 1 1 1 w2 = true := by
    simp [checkRatMLPContractive, w2]
    norm_num
  have hball : checkRatTrajectoryBall 1 u 1 = true := by
    simp [checkRatTrajectoryBall, u]
  have hcurv : checkRatAnisotropicCurvature 2 S 10 = true := by
    simp only [checkRatAnisotropicCurvature, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by norm_num, fun i => ?_⟩
    fin_cases i <;> norm_num [S]
  exact ⟨c, B, w2, u, S, hcost, bridge_whitebox_nat_costVector_budget c B hcost,
    hmlp, hball, hcurv, by decide⟩

/-- **Domain-matched witness for black-box group shift-invariance testability**: exhibits the
trivial-group probability population on `Bool` satisfying `SMulInvariantMeasure` and exact
`Bridge.Invariance.invariance_localToGlobal` with constant `1`. -/
theorem witness_bridgeProp_shift_invariance :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (_ : SMulInvariantMeasure Unit Bool P)
      (f : Bool → Bool),
      Measurable f ∧
      Bridge.LocalToGlobal P (Bridge.Invariance.queryLaw (G := Unit) P)
        (Bridge.invarianceCheck fun (g : Unit) (x : Bool) => g • x)
        (Bridge.Invariance.invariantSet (Y := Bool) Unit) 1 := by
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  have hprob : IsProbabilityMeasure P := Population.Uniform.probability (rfl : Population.Uniform P)
  have hinv : SMulInvariantMeasure Unit Bool P := by
    refine ⟨fun _ _ _ => ?_⟩
    simp
  have : MeasurableConstSMul Unit Bool := ⟨fun _ => measurable_of_countable _⟩
  exact ⟨P, hprob, hinv, id, measurable_id, Bridge.Invariance.invariance_localToGlobal (G := Unit) P⟩

/-- **Domain-matched witness for a.e.-non-invariant target untestability**:
exhibits `f = 0` vs `g = indicator {0} 1` on `(ℝ, volume)` (`f =ᵐ[volume] g`, `Continuous f`,
`¬ Continuous g`). -/
theorem witness_bridgeProp_ae_noninvariant :
    ∃ (f g : ℝ → ℝ),
      Measurable f ∧ Measurable g ∧ f =ᵐ[MeasureTheory.volume] g ∧
      Continuous f ∧ ¬ Continuous g := by
  let f : ℝ → ℝ := fun _ => 0
  let g : ℝ → ℝ := Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ))
  have hfg : f =ᵐ[MeasureTheory.volume] g := by
    have hnull : MeasureTheory.volume ({0} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hx' : x ≠ 0 := by simpa using hx
    simp [f, g, hx']
  have hnot : ¬ Continuous g := by
    intro hcont
    have hopen : IsOpen (g ⁻¹' Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi.preimage hcont
    have hpre : g ⁻¹' Set.Ioi (1 / 2 : ℝ) = {0} := by
      ext x
      by_cases hx : x = 0
      · subst hx
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, g, Set.indicator_singleton]
        norm_num
      · simp [g, hx]
    rw [hpre] at hopen
    have hnhds : ({0} : Set ℝ) ∈ nhds (0 : ℝ) := hopen.mem_nhds rfl
    rw [Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε, hball⟩
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hzero : ε / 2 = 0 := by simpa using hball hmem
    linarith
  exact ⟨f, g, measurable_const, measurable_const.indicator (measurableSet_singleton 0),
    hfg, continuous_const, hnot⟩

/-- **Domain-matched witness for fixed-design off-support untestability**:
exhibits fixed-design `x : Fin 1 → Bool := fun _ => false` with two measurable targets agreeing on
`x 0` while differing at `true`. -/
theorem witness_bridgeProp_fixedDesign_offSupport :
    ∃ (x : Fin 1 → Bool) (f g : Bool → Bool),
      Measurable f ∧ Measurable g ∧
      (∀ i, f (x i) = g (x i)) ∧ (∀ b, f b = false) ∧ ¬ (∀ b, g b = false) := by
  let x : Fin 1 → Bool := fun _ => false
  let f : Bool → Bool := fun _ => false
  let g : Bool → Bool := id
  have hagree : ∀ i : Fin 1, f (x i) = g (x i) := fun _ => rfl
  have hf_all : ∀ b : Bool, f b = false := fun _ => rfl
  have hg_not : ¬ (∀ b : Bool, g b = false) := by
    intro h
    have htrue := h true
    simp [g] at htrue
  exact ⟨x, f, g, measurable_const, measurable_id, hagree, hf_all, hg_not⟩

/-- **Domain-matched witness for coupled white-box + black-box + training union bound**:
exhibits concrete Dirac probability measures on `Unit × Unit`, a passing executable
`checkNatCostBudget` check, and verifies `bridge_whitebox_plus_blackbox_coupled` directly. -/
theorem witness_bridgeProp_wb_bb_coupled :
    ∃ (μ_loc μ_train : Measure Unit) (_ : IsProbabilityMeasure μ_loc) (_ : IsProbabilityMeasure μ_train)
      (c B : NatCostBudget),
      checkNatCostBudget c B = true ∧
      (μ_loc.prod μ_train) (∅ : Set (Unit × Unit)) ≤ 0 + 0 := by
  let μ : Measure Unit := Measure.dirac ()
  let c : NatCostBudget := { params := 1, flops := 1, memory := 1, latency := 1, queries := 1 }
  let B : NatCostBudget := { params := 2, flops := 2, memory := 2, latency := 2, queries := 2 }
  have hchk : checkNatCostBudget c B = true := by decide
  have hbound := bridge_whitebox_plus_blackbox_coupled
    (μ_loc := μ) (μ_train := μ)
    (hwb := bridge_whitebox_nat_costVector_budget c B) (hchk := hchk)
    (Bad_loc := ∅) (Bad_train := ∅) (Bad_e2e := ∅) (δ_loc := 0) (δ_train := 0)
    (by simp) (by simp) (fun _ => Set.empty_subset _)
  exact ⟨μ, μ, inferInstance, inferInstance, c, B, hchk, hbound⟩

/-! ## 5. Extended White-Box, Bernoulli Heavy-Tail, Mixture, & Query-Access Bridge Theorems -/

/-- **Executable white-box folded sample-ratio check**: `checkNatFoldedSampleRatio spec`
runs purely in computable `ℕ` arithmetic and is equivalent to
`(spec.nSample : ℝ) ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (8 * (spec.qMod : ℝ))`. -/
theorem bridge_whitebox_nat_folded_sample_ratio (spec : FoldedRatioSpec) :
    checkNatFoldedSampleRatio spec = true ↔
      (spec.nSample : ℝ) ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (8 * (spec.qMod : ℝ)) := by
  unfold checkNatFoldedSampleRatio
  rw [decide_eq_true_eq]
  by_cases hq : spec.qMod = 0
  · simp only [hq, ↓reduceIte, Nat.cast_zero, mul_zero, div_zero]
    constructor
    · intro hn; simp [hn]
    · intro h
      have h0 : (spec.nSample : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg spec.nSample)
      exact Nat.cast_eq_zero.mp h0
  · simp only [hq, ↓reduceIte]
    have hq_pos : (0 : ℝ) < 8 * (spec.qMod : ℝ) := by
      have hqp : 0 < spec.qMod := Nat.pos_of_ne_zero hq
      positivity
    rw [le_div_iff₀ hq_pos]
    constructor
    · intro h
      have hr : ((8 * spec.qMod * spec.nSample : ℕ) : ℝ) ≤ ((spec.pMod * spec.pMod : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hr
      linarith
    · intro h
      have hr : ((8 * spec.qMod * spec.nSample : ℕ) : ℝ) ≤ ((spec.pMod * spec.pMod : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hr

/-- **Executable white-box finite-state associative-recall check**: `checkFiniteStateAR`
runs purely in computable finite arithmetic and certifies that a finite-state causal recurrent
model solves every `AssociativeRecallPrompt K M` with `M ≤ K`. -/
theorem bridge_whitebox_finiteState_ar {K M : ℕ} {S : Type*}
    (m : SequenceArchSeparation.CausalRecurrentModel K S)
    (hchk : checkFiniteStateAR K M m.init m.step m.readout = true) :
    M ≤ K ∧ ∀ p : SequenceArchSeparation.AssociativeRecallPrompt K M,
      SequenceArchSeparation.causalRecurrentPred m
        (SequenceArchSeparation.arPromptSeq p.toUniqueQuery) =
        SequenceArchSeparation.arTarget p.toUniqueQuery := by
  unfold checkFiniteStateAR at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨hchk.1, fun p => ?_⟩
  have heval := hchk.2 p.keys p.vals p.queryIdx p.keys_injective
  unfold SequenceArchSeparation.arTarget
  change SequenceArchSeparation.causalRecurrentPred m
      (SequenceArchSeparation.arPromptSeq p.toUniqueQuery) = p.vals p.queryIdx
  rw [← heval]
  unfold SequenceArchSeparation.causalRecurrentPred SequenceArchSeparation.runCausalState
    SequenceArchSeparation.arPromptSeq SequenceArchSeparation.arSeqOf
    SequenceArchSeparation.kvPrefix execCausalRecurrentPred
  have hlast : ¬ (Fin.last (2 * M)).val < 2 * M := by simp
  simp only [hlast, ↓reduceDIte]
  congr 1
  congr 1
  funext s i
  have hi : i.val < 2 * M := i.isLt
  simp [hi]
  rfl

/-! ### 5A. Bernoulli Contamination & Heavy-Tail Untestability Engine (`samples` access) -/

/-- Auxiliary product-of-Diracs lemma: `Measure.pi (fun i => dirac (x i)) = dirac x`. -/
private lemma pi_dirac_eq {Z : Type*} [MeasurableSpace Z] {n : ℕ} (x : Fin n → Z) :
    Measure.pi (fun i : Fin n => Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq (μ := fun i : Fin n => Measure.dirac (x i)) fun s hs => ?_
  rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs)]
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Measure.dirac_apply' (x i) (hs i), Set.indicator_of_mem (hx i (Set.mem_univ i)), Pi.one_apply]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
    rcases hx with ⟨i, hi⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Measure.dirac_apply' (x i) (hs i), Set.indicator_of_notMem hi]

/-- Auxiliary elementary Bernoulli inequality: `1 - (1 - η)^n ≤ n * η` for `η ∈ [0, 1]`. -/
private lemma one_sub_pow_le_nat_mul {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ) :
    1 - (1 - η) ^ n ≤ (n : ℝ) * η := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow_nonneg : 0 ≤ (1 - η) ^ k := pow_nonneg (by linarith) k
    have hpow_le : (1 - η) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    push_cast
    rw [pow_succ]
    nlinarith

/-- Concrete heavy-tail probability distribution on `ℝ`:
`∑' k, (1/2)^(k+1) • dirac (2^(k+1))`, which is a genuine probability measure with infinite
first and second moments. -/
def heavyTailReal : Measure ℝ :=
  Measure.sum fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ (k + 1))

private lemma tsum_inv_two_pow_succ :
    (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1))) = 1 := by
  have hgeom : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ k)) = 2 := by
    rw [ENNReal.tsum_geometric]
    norm_num
  have hshift : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1))) =
      (2 : ℝ≥0∞)⁻¹ * (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ k)) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ']
  rw [hshift, hgeom, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem isProbabilityMeasure_heavyTailReal : IsProbabilityMeasure heavyTailReal := by
  constructor
  rw [heavyTailReal, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact tsum_inv_two_pow_succ

theorem lintegral_abs_heavyTailReal_eq_top :
    (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂heavyTailReal) = ⊤ := by
  rw [heavyTailReal, lintegral_sum_measure]
  have hterm : ∀ k : ℕ,
      (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂(((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ (k + 1)))) = 1 := by
    intro k
    rw [lintegral_smul_measure, lintegral_dirac' _ (continuous_abs.measurable.ennreal_ofReal)]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]
    have hpow : ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) = (2 : ℝ≥0∞) ^ (k + 1) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [smul_eq_mul, hpow, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem lintegral_sq_heavyTailReal_eq_top :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂heavyTailReal) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← lintegral_abs_heavyTailReal_eq_top]
  rw [heavyTailReal, lintegral_sum_measure, lintegral_sum_measure]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (continuous_abs.measurable.ennreal_ofReal),
    lintegral_dirac' _ ((continuous_pow 2).measurable.ennreal_ofReal)]
  gcongr
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  rw [abs_of_nonneg (by positivity)]
  nlinarith

/-- **Bernoulli ε-contamination single-sample test power bound**: for any probability measure `ν`,
point `z₀`, and `η ∈ (0, 1)`, the contaminated law `ρ₁ = (1 - η) • dirac z₀ + η • ν` is a
probability measure whose `n`-sample IID rejection probability exceeds that of `dirac z₀` by at
most `n * η`. -/
theorem bernoulli_contamination_power_le
    {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (z₀ : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (n : ℕ)
    {φ : (Fin n → Z) → ℝ≥0∞} (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n) ≤ α) :
    let ρ₁ : Measure Z := ENNReal.ofReal (1 - η) • Measure.dirac z₀ + ENNReal.ofReal η • ν
    IsProbabilityMeasure ρ₁ ∧
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw ρ₁ n) ≤
        α + ENNReal.ofReal ((n : ℝ) * η) := by
  intro ρ₁
  have hprob : IsProbabilityMeasure ρ₁ := by
    constructor
    simp only [ρ₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hη0.le]
    norm_num
  refine ⟨hprob, ?_⟩
  let c₀ : Fin n → Z := fun _ => z₀
  have hS0 : StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n = Measure.dirac c₀ :=
    pi_dirac_eq c₀
  have hφ0 : φ c₀ ≤ α := by
    rw [hS0] at hLevel
    calc φ c₀ = ∫⁻ d, φ d ∂Measure.dirac c₀ := (lintegral_dirac c₀ φ).symm
      _ ≤ α := hLevel
  have hmeas_sing : MeasurableSet ({c₀} : Set (Fin n → Z)) := measurableSet_singleton c₀
  let S₁ := StatLean.StatisticalLearning.sampleLaw ρ₁ n
  have hprob_S₁ : IsProbabilityMeasure S₁ := by
    unfold S₁ StatLean.StatisticalLearning.sampleLaw
    infer_instance
  have hsplit : (∫⁻ d, φ d ∂S₁) = (∫⁻ d in ({c₀} : Set (Fin n → Z)), φ d ∂S₁) +
      (∫⁻ d in ({c₀} : Set (Fin n → Z))ᶜ, φ d ∂S₁) := by
    rw [← lintegral_add_compl φ hmeas_sing]
  have hpart1 : (∫⁻ d in ({c₀} : Set (Fin n → Z)), φ d ∂S₁) ≤ α := by
    have hcongr : (∫⁻ d in ({c₀} : Set (Fin n → Z)), φ d ∂S₁) =
        ∫⁻ _ in ({c₀} : Set (Fin n → Z)), φ c₀ ∂S₁ :=
      setLIntegral_congr_fun hmeas_sing (fun d hd => by rw [Set.mem_singleton_iff.mp hd])
    rw [hcongr, setLIntegral_const]
    calc φ c₀ * S₁ {c₀} ≤ φ c₀ * 1 := by
          gcongr
          calc S₁ {c₀} ≤ S₁ Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
      _ = φ c₀ := mul_one _
      _ ≤ α := hφ0
  have hsing_ge : ENNReal.ofReal ((1 - η) ^ n) ≤ S₁ {c₀} := by
    have heq_pi : ({c₀} : Set (Fin n → Z)) = Set.univ.pi (fun _ : Fin n => ({z₀} : Set Z)) := by
      ext d
      simp [c₀, funext_iff]
    rw [heq_pi]
    unfold S₁ StatLean.StatisticalLearning.sampleLaw
    rw [Measure.pi_pi]
    rw [ENNReal.ofReal_pow (by linarith)]
    calc ENNReal.ofReal (1 - η) ^ n = ∏ _i : Fin n, ENNReal.ofReal (1 - η) := by simp
      _ ≤ ∏ _i : Fin n, ρ₁ {z₀} := by
        refine Finset.prod_le_prod fun _ _ => ?_
        simp only [ρ₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton z₀), Set.indicator_of_mem (Set.mem_singleton z₀),
          Pi.one_apply, mul_one]
        exact le_self_add
  have hcompl_le : S₁ ({c₀} : Set (Fin n → Z))ᶜ ≤ ENNReal.ofReal ((n : ℝ) * η) := by
    rw [measure_compl hmeas_sing (measure_ne_top S₁ _), measure_univ]
    calc 1 - S₁ {c₀} ≤ 1 - ENNReal.ofReal ((1 - η) ^ n) := tsub_le_tsub_left hsing_ge 1
      _ = ENNReal.ofReal (1 - (1 - η) ^ n) := by
        rw [ENNReal.ofReal_sub _ (pow_nonneg (by linarith) n), ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal ((n : ℝ) * η) :=
        ENNReal.ofReal_le_ofReal (one_sub_pow_le_nat_mul hη0.le hη1.le n)
  have hpart2 : (∫⁻ d in ({c₀} : Set (Fin n → Z))ᶜ, φ d ∂S₁) ≤ ENNReal.ofReal ((n : ℝ) * η) := by
    calc (∫⁻ d in ({c₀} : Set (Fin n → Z))ᶜ, φ d ∂S₁)
        ≤ ∫⁻ _ in ({c₀} : Set (Fin n → Z))ᶜ, (1 : ℝ≥0∞) ∂S₁ :=
          setLIntegral_mono' hmeas_sing.compl fun d _ => hφ_one d
      _ = S₁ ({c₀} : Set (Fin n → Z))ᶜ := by simp
      _ ≤ ENNReal.ofReal ((n : ℝ) * η) := hcompl_le
  rw [hsplit]
  exact add_le_add hpart1 hpart2

/-- **Bernoulli ε-contamination two-sample test power bound**: lifting
`bernoulli_contamination_power_le` to paired `(sampleLaw ρ₁ n).prod (sampleLaw (dirac z₀) n)`. -/
theorem bernoulli_contamination_twoSample_power_le
    {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (z₀ : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (n : ℕ)
    {φ : (Fin n → Z) × (Fin n → Z) → ℝ≥0∞} (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : (∫⁻ p, φ p ∂((StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n).prod
      (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n))) ≤ α) :
    let ρ₁ : Measure Z := ENNReal.ofReal (1 - η) • Measure.dirac z₀ + ENNReal.ofReal η • ν
    IsProbabilityMeasure ρ₁ ∧
      (∫⁻ p, φ p ∂((StatLean.StatisticalLearning.sampleLaw ρ₁ n).prod
        (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n))) ≤
        α + ENNReal.ofReal ((n : ℝ) * η) := by
  intro ρ₁
  have hprob : IsProbabilityMeasure ρ₁ := by
    constructor
    simp only [ρ₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hη0.le]
    norm_num
  refine ⟨hprob, ?_⟩
  let c₀ : Fin n → Z := fun _ => z₀
  have hS0 : StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n = Measure.dirac c₀ :=
    pi_dirac_eq c₀
  have hrew : ∀ (μ : Measure (Fin n → Z)) [IsProbabilityMeasure μ],
      (∫⁻ p, φ p ∂(μ.prod (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n))) =
        ∫⁻ d, φ (d, c₀) ∂μ := by
    intro μ _
    rw [hS0, lintegral_prod _ hφ.aemeasurable]
    refine lintegral_congr fun d => ?_
    exact lintegral_dirac' c₀ (hφ.comp (measurable_const.prodMk measurable_id))
  rw [hrew] at hLevel ⊢
  exact (bernoulli_contamination_power_le z₀ ν hη0 hη1 n (fun d => hφ_one (d, c₀)) hLevel).2

/-- **Provable two-sample untestability of `klDiv ρ ρ' ≠ ⊤` and `klDiv ρ ρ' ≤ ENNReal.ofReal ε`**:
for ANY `ε : ℝ`, `n : ℕ`, `γ > 0`, and ANY measurable two-sample test `φ ≤ 1` with level `α` on
`klDiv ρ ρ' = 0` (hence on `klDiv ≠ ⊤` and `klDiv ≤ ofReal ε`), there exist probability measures
`(ρ₁, ρ')` on `Bool` with `InformationTheory.klDiv ρ₁ ρ' = ⊤` whose rejection probability is at
most `α + ENNReal.ofReal γ`. -/
theorem bridge_untestable_klDiv_finite_or_bounded
    (n : ℕ) (ε : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {φ : (Fin n → Bool) × (Fin n → Bool) → ℝ≥0∞} (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ρ' : Measure Bool, IsProbabilityMeasure ρ → IsProbabilityMeasure ρ' →
      InformationTheory.klDiv ρ ρ' = 0 →
        (∫⁻ p, φ p ∂((StatLean.StatisticalLearning.sampleLaw ρ n).prod
          (StatLean.StatisticalLearning.sampleLaw ρ' n))) ≤ α) :
    ∃ (ρ₁ ρ' : Measure Bool), IsProbabilityMeasure ρ₁ ∧ IsProbabilityMeasure ρ' ∧
      InformationTheory.klDiv ρ₁ ρ' = ⊤ ∧
      InformationTheory.klDiv ρ₁ ρ' ≠ ENNReal.ofReal ε ∧
      (∫⁻ p, φ p ∂((StatLean.StatisticalLearning.sampleLaw ρ₁ n).prod
        (StatLean.StatisticalLearning.sampleLaw ρ' n))) ≤ α + ENNReal.ofReal γ := by
  let η : ℝ := min (1 / 2) (γ / ((n : ℝ) + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ρ₁ : Measure Bool :=
    ENNReal.ofReal (1 - η) • Measure.dirac false + ENNReal.ofReal η • Measure.dirac true
  let ρ' : Measure Bool := Measure.dirac false
  have hbase := bernoulli_contamination_twoSample_power_le false (Measure.dirac true)
    hη0 hη1 n hφ hφ_one (hLevel ρ' ρ' inferInstance inferInstance (by simp [ρ']))
  have hnotac : ¬ (ρ₁ ≪ ρ') := by
    intro hac
    have h0 : ρ' ({true} : Set Bool) = 0 := by simp [ρ']
    have h1 : ρ₁ ({true} : Set Bool) = 0 := hac h0
    simp only [ρ₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton true)] at h1
    have hpos : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη0).ne'
    simp [hpos] at h1
  have hkl : InformationTheory.klDiv ρ₁ ρ' = ⊤ := InformationTheory.klDiv_of_not_ac hnotac
  have hne_eps : InformationTheory.klDiv ρ₁ ρ' ≠ ENNReal.ofReal ε := by
    rw [hkl]; exact ENNReal.top_ne_ofReal
  have hnη : (n : ℝ) * η ≤ γ := by
    have hle : η ≤ γ / ((n : ℝ) + 1) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * η ≤ (n : ℝ) * (γ / ((n : ℝ) + 1)) := by gcongr
      _ ≤ ((n : ℝ) + 1) * (γ / ((n : ℝ) + 1)) := by
        gcongr; linarith
      _ = γ := mul_div_cancel₀ γ hpos.ne'
  refine ⟨ρ₁, ρ', hbase.1, inferInstance, hkl, hne_eps, ?_⟩
  exact hbase.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hnη))

/-- **Provable two-sample untestability of `wasserstein1 ρ ρ' ≠ ⊤`**:
using the heavy-tail contamination `(1 - η) • dirac 0 + η • heavyTailReal` on `ℝ`, any measurable
two-sample test `φ ≤ 1` with level `α` on `wasserstein1 = 0` has rejection probability at most
`α + ENNReal.ofReal γ` against a pair `(ρ₁, dirac 0)` with `wasserstein1 ρ₁ (dirac 0) = ⊤`. -/
theorem bridge_untestable_wasserstein1_finite
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ρ' : Measure ℝ, IsProbabilityMeasure ρ → IsProbabilityMeasure ρ' →
      OpenTheory.Probability.wasserstein1 ρ ρ' = 0 →
        (∫⁻ p, φ p ∂((StatLean.StatisticalLearning.sampleLaw ρ n).prod
          (StatLean.StatisticalLearning.sampleLaw ρ' n))) ≤ α) :
    ∃ (ρ₁ ρ' : Measure ℝ), IsProbabilityMeasure ρ₁ ∧ IsProbabilityMeasure ρ' ∧
      OpenTheory.Probability.wasserstein1 ρ₁ ρ' = ⊤ ∧
      (∫⁻ p, φ p ∂((StatLean.StatisticalLearning.sampleLaw ρ₁ n).prod
        (StatLean.StatisticalLearning.sampleLaw ρ' n))) ≤ α + ENNReal.ofReal γ := by
  have hht : IsProbabilityMeasure heavyTailReal := isProbabilityMeasure_heavyTailReal
  let η : ℝ := min (1 / 2) (γ / ((n : ℝ) + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ρ₁ : Measure ℝ :=
    ENNReal.ofReal (1 - η) • Measure.dirac (0 : ℝ) + ENNReal.ofReal η • heavyTailReal
  let ρ' : Measure ℝ := Measure.dirac (0 : ℝ)
  have hbase := bernoulli_contamination_twoSample_power_le (0 : ℝ) heavyTailReal
    hη0 hη1 n hφ hφ_one (hLevel ρ' ρ' inferInstance inferInstance (Probability.wasserstein1_self ρ'))
  have hw1 : OpenTheory.Probability.wasserstein1 ρ₁ ρ' = ⊤ := by
    unfold OpenTheory.Probability.wasserstein1
    rw [eq_top_iff]
    refine le_iInf₂ fun γc hγc => ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂γc, p.2 = 0 := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬ p.2 = 0} = Prod.snd ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
      rw [hset, ← Measure.map_apply measurable_snd (measurableSet_singleton (0 : ℝ)).compl,
        hγc.2]
      simp [ρ']
    have hEq : (∫⁻ p, edist p.1 p.2 ∂γc) = ∫⁻ p, edist p.1 (0 : ℝ) ∂γc := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with p hp
      rw [hp]
    rw [hEq]
    have hmap : (∫⁻ x : ℝ, edist x (0 : ℝ) ∂ρ₁) = ∫⁻ p, edist p.1 (0 : ℝ) ∂γc := by
      rw [← hγc.1]
      exact lintegral_map (continuous_id.edist continuous_const).measurable measurable_fst
    rw [← hmap]
    have hge : ENNReal.ofReal η * (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂heavyTailReal) ≤
        ∫⁻ x : ℝ, edist x (0 : ℝ) ∂ρ₁ := by
      simp only [ρ₁, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      refine le_trans ?_ le_add_self
      refine mul_le_mul_right (lintegral_mono fun x => ?_) _
      rw [edist_dist, Real.dist_eq, sub_zero]
    rw [lintegral_abs_heavyTailReal_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hη0).ne'] at hge
    exact hge
  have hnη : (n : ℝ) * η ≤ γ := by
    have hle : η ≤ γ / ((n : ℝ) + 1) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * η ≤ (n : ℝ) * (γ / ((n : ℝ) + 1)) := by gcongr
      _ ≤ ((n : ℝ) + 1) * (γ / ((n : ℝ) + 1)) := by gcongr; linarith
      _ = γ := mul_div_cancel₀ γ hpos.ne'
  refine ⟨ρ₁, ρ', hbase.1, inferInstance, hw1, ?_⟩
  exact hbase.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hnη))

/-- **Bahadur–Savage heavy-tail untestability of unbounded integrability (`Integrable`)**:
no finite-sample IID test on `ℝ` can separate integrable distributions (like `dirac 0`) from
non-integrable heavy-tail distributions with `∫⁻ |x| = ⊤` and `∫⁻ x^2 = ⊤`. -/
theorem bridge_untestable_integrable_unbounded
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {φ : (Fin n → ℝ) → ℝ≥0∞} (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      Integrable (fun x : ℝ => x) μ → Integrable (fun x : ℝ => x ^ 2) μ →
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw μ n) ≤ α) :
    ∃ (ρ₁ : Measure ℝ), IsProbabilityMeasure ρ₁ ∧
      ¬ Integrable (fun x : ℝ => x) ρ₁ ∧
      ¬ Integrable (fun x : ℝ => x ^ 2) ρ₁ ∧
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw ρ₁ n) ≤ α + ENNReal.ofReal γ := by
  have hht : IsProbabilityMeasure heavyTailReal := isProbabilityMeasure_heavyTailReal
  let η : ℝ := min (1 / 2) (γ / ((n : ℝ) + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ρ₁ : Measure ℝ :=
    ENNReal.ofReal (1 - η) • Measure.dirac (0 : ℝ) + ENNReal.ofReal η • heavyTailReal
  have hbase := bernoulli_contamination_power_le (0 : ℝ) heavyTailReal hη0 hη1 n hφ_one
    (hLevel (Measure.dirac 0) inferInstance (integrable_dirac (by simp)) (integrable_dirac (by simp)))
  have hnot1 : ¬ Integrable (fun x : ℝ => x) ρ₁ := by
    intro hint
    have hlt := hint.2
    have htop : (∫⁻ x : ℝ, ‖x‖ₑ ∂ρ₁) = ⊤ := by
      rw [eq_top_iff]
      simp only [ρ₁, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      refine le_trans ?_ le_add_self
      have heq : (∫⁻ x : ℝ, ‖x‖ₑ ∂heavyTailReal) = ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂heavyTailReal := by
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_eq_ofReal_abs]
      rw [heq, lintegral_abs_heavyTailReal_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hη0).ne']
    rw [HasFiniteIntegral, htop] at hlt
    exact lt_irrefl ⊤ hlt
  have hnot2 : ¬ Integrable (fun x : ℝ => x ^ 2) ρ₁ := by
    intro hint
    have hlt := hint.2
    have htop : (∫⁻ x : ℝ, ‖x ^ 2‖ₑ ∂ρ₁) = ⊤ := by
      rw [eq_top_iff]
      simp only [ρ₁, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      refine le_trans ?_ le_add_self
      have heq : (∫⁻ x : ℝ, ‖x ^ 2‖ₑ ∂heavyTailReal) = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂heavyTailReal := by
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_eq_ofReal (sq_nonneg x)]
      rw [heq, lintegral_sq_heavyTailReal_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hη0).ne']
    rw [HasFiniteIntegral, htop] at hlt
    exact lt_irrefl ⊤ hlt
  have hnη : (n : ℝ) * η ≤ γ := by
    have hle : η ≤ γ / ((n : ℝ) + 1) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * η ≤ (n : ℝ) * (γ / ((n : ℝ) + 1)) := by gcongr
      _ ≤ ((n : ℝ) + 1) * (γ / ((n : ℝ) + 1)) := by gcongr; linarith
      _ = γ := mul_div_cancel₀ γ hpos.ne'
  refine ⟨ρ₁, hbase.1, hnot1, hnot2, ?_⟩
  exact hbase.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hnη))

/-- **Provable untestability of `RidgeRisk.LabelNoise μ σ` (`0 < d`)**:
contaminating the Dirac-zero noise distribution on `Parameters d` along coordinate `0` with
`heavyTailReal` destroys `LabelNoise.integrable_id` (for EVERY `σ : ℝ`) while keeping `n`-sample
test rejection probability within `α + ENNReal.ofReal γ`. -/
theorem bridge_untestable_ridgeRisk_labelNoise
    {d : ℕ} (hd : 0 < d) (σ : ℝ) (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {φ : (Fin n → Parameters d) → ℝ≥0∞} (hφ_one : ∀ s, φ s ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : (∫⁻ s, φ s ∂StatLean.StatisticalLearning.sampleLaw (Measure.dirac (0 : Parameters d)) n) ≤ α) :
    ∃ (μ₁ : Measure (Parameters d)), IsProbabilityMeasure μ₁ ∧
      ¬ RidgeRisk.LabelNoise μ₁ σ ∧
      (∫⁻ s, φ s ∂StatLean.StatisticalLearning.sampleLaw μ₁ n) ≤ α + ENNReal.ofReal γ := by
  have hht : IsProbabilityMeasure heavyTailReal := isProbabilityMeasure_heavyTailReal
  let emb : ℝ → Parameters d := fun x => WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then x else 0)
  have hemb_cont : Continuous emb := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    rw [continuous_pi_iff]
    intro i
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]; exact continuous_id
    · simp only [hi, ↓reduceIte]; exact continuous_const
  let ν : Measure (Parameters d) := heavyTailReal.map emb
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hemb_cont.measurable.aemeasurable).mpr hht
  let η : ℝ := min (1 / 2) (γ / ((n : ℝ) + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let μ₁ : Measure (Parameters d) :=
    ENNReal.ofReal (1 - η) • Measure.dirac (0 : Parameters d) + ENNReal.ofReal η • ν
  have hbase := bernoulli_contamination_power_le (0 : Parameters d) ν hη0 hη1 n hφ_one hLevel
  have hnot : ¬ RidgeRisk.LabelNoise μ₁ σ := by
    intro hln
    have hint := hln.integrable_id
    have hlt := hint.2
    have htop : (∫⁻ z : Parameters d, ‖z‖ₑ ∂μ₁) = ⊤ := by
      rw [eq_top_iff]
      simp only [μ₁, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      refine le_trans ?_ le_add_self
      have hmap : (∫⁻ z : Parameters d, ‖z‖ₑ ∂ν) = ∫⁻ x : ℝ, ‖emb x‖ₑ ∂heavyTailReal :=
        lintegral_map continuous_enorm.measurable hemb_cont.measurable
      rw [hmap]
      have hge : (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂heavyTailReal) ≤
          ∫⁻ x : ℝ, ‖emb x‖ₑ ∂heavyTailReal := by
        refine lintegral_mono fun x => ?_
        have hcoord : ‖(emb x).ofLp ⟨0, hd⟩‖ ≤ ‖emb x‖ :=
          PiLp.norm_apply_le (emb x) ⟨0, hd⟩
        have hval : (emb x).ofLp ⟨0, hd⟩ = x := by simp [emb]
        rw [hval, Real.norm_eq_abs] at hcoord
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hcoord
      have hνtop : (∫⁻ x : ℝ, ‖emb x‖ₑ ∂heavyTailReal) = ⊤ :=
        eq_top_iff.mpr (lintegral_abs_heavyTailReal_eq_top ▸ hge)
      rw [hνtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hη0).ne']
    rw [HasFiniteIntegral, htop] at hlt
    exact lt_irrefl ⊤ hlt
  have hnη : (n : ℝ) * η ≤ γ := by
    have hle : η ≤ γ / ((n : ℝ) + 1) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * η ≤ (n : ℝ) * (γ / ((n : ℝ) + 1)) := by gcongr
      _ ≤ ((n : ℝ) + 1) * (γ / ((n : ℝ) + 1)) := by gcongr; linarith
      _ = γ := mul_div_cancel₀ γ hpos.ne'
  refine ⟨μ₁, hbase.1, hnot, ?_⟩
  exact hbase.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hnη))

/-- **Provable untestability of `ContinuousFeatureLearning.IsIsotropicPop` (`0 < d`)**:
contaminating a distribution on `Fin d → ℝ` along coordinate `0` with `heavyTailReal` destroys
second-moment integrability (`IsIsotropicPop`) while moving `n`-sample test power by at most `γ`. -/
theorem bridge_untestable_isotropic_moment
    {d : ℕ} (hd : 0 < d) (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {φ : (Fin n → Fin d → ℝ) → ℝ≥0∞} (hφ_one : ∀ s, φ s ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : (∫⁻ s, φ s ∂StatLean.StatisticalLearning.sampleLaw (Measure.dirac (0 : Fin d → ℝ)) n) ≤ α) :
    ∃ (P₁ : Measure (Fin d → ℝ)), IsProbabilityMeasure P₁ ∧
      ¬ ContinuousFeatureLearning.IsIsotropicPop P₁ ∧
      (∫⁻ s, φ s ∂StatLean.StatisticalLearning.sampleLaw P₁ n) ≤ α + ENNReal.ofReal γ := by
  have hht : IsProbabilityMeasure heavyTailReal := isProbabilityMeasure_heavyTailReal
  let emb : ℝ → Fin d → ℝ := fun x i => if i.val = 0 then x else 0
  have hemb_meas : Measurable emb := by
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i.val = 0
    · simp only [emb, hi, ↓reduceIte]; exact measurable_id
    · simp only [emb, hi, ↓reduceIte]; exact measurable_const
  let ν : Measure (Fin d → ℝ) := heavyTailReal.map emb
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hemb_meas.aemeasurable).mpr hht
  let η : ℝ := min (1 / 2) (γ / ((n : ℝ) + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let P₁ : Measure (Fin d → ℝ) :=
    ENNReal.ofReal (1 - η) • Measure.dirac (0 : Fin d → ℝ) + ENNReal.ofReal η • ν
  have hbase := bernoulli_contamination_power_le (0 : Fin d → ℝ) ν hη0 hη1 n hφ_one hLevel
  have hnot : ¬ ContinuousFeatureLearning.IsIsotropicPop P₁ := by
    intro hiso
    let idx0 : Fin d := ⟨0, hd⟩
    have hint := hiso.1 idx0
    have hlt := hint.2
    have htop : (∫⁻ x : Fin d → ℝ, ‖x idx0 ^ 2‖ₑ ∂P₁) = ⊤ := by
      rw [eq_top_iff]
      simp only [P₁, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      refine le_trans ?_ le_add_self
      have hmeas_sq : Measurable (fun x : Fin d → ℝ => ‖x idx0 ^ 2‖ₑ) :=
        (((continuous_apply idx0).pow 2).comp continuous_id).enorm.measurable
      have hmap : (∫⁻ x : Fin d → ℝ, ‖x idx0 ^ 2‖ₑ ∂ν) =
          ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂heavyTailReal := by
        rw [lintegral_map hmeas_sq hemb_meas]
        refine lintegral_congr fun x => ?_
        simp [emb, idx0, Real.enorm_eq_ofReal (sq_nonneg x)]
      rw [hmap, lintegral_sq_heavyTailReal_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hη0).ne']
    rw [HasFiniteIntegral, htop] at hlt
    exact lt_irrefl ⊤ hlt
  have hnη : (n : ℝ) * η ≤ γ := by
    have hle : η ≤ γ / ((n : ℝ) + 1) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * η ≤ (n : ℝ) * (γ / ((n : ℝ) + 1)) := by gcongr
      _ ≤ ((n : ℝ) + 1) * (γ / ((n : ℝ) + 1)) := by gcongr; linarith
      _ = γ := mul_div_cancel₀ γ hpos.ne'
  refine ⟨P₁, hbase.1, hnot, ?_⟩
  exact hbase.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hnη))

/-- **Provable untestability of bounded support `P.law (TrainedRidge.boundedSet d B T)ᶜ = 0`**:
for ANY dimension `d : ℕ` (including `d = 0`), ANY `B T : ℝ`, ANY `n : ℕ`, and ANY `γ > 0`,
contaminating `dirac (0, 0)` on `Parameters d × ℝ` with `dirac (0, |T| + 1)` violates bounded
support while changing `n`-sample test rejection probability by at most `γ`. -/
theorem bridge_untestable_boundedSet_support
    (d : ℕ) (B T : ℝ) (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {φ : (Fin n → Parameters d × ℝ) → ℝ≥0∞} (hφ_one : ∀ s, φ s ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : (∫⁻ s, φ s ∂StatLean.StatisticalLearning.sampleLaw
      (Measure.dirac ((0 : Parameters d), (0 : ℝ))) n) ≤ α) :
    ∃ (P₁ : Measure (Parameters d × ℝ)), IsProbabilityMeasure P₁ ∧
      P₁ (TrainedRidge.boundedSet d B T)ᶜ ≠ 0 ∧
      (∫⁻ s, φ s ∂StatLean.StatisticalLearning.sampleLaw P₁ n) ≤ α + ENNReal.ofReal γ := by
  let z_out : Parameters d × ℝ := (0, |T| + 1)
  let η : ℝ := min (1 / 2) (γ / ((n : ℝ) + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let P₁ : Measure (Parameters d × ℝ) :=
    ENNReal.ofReal (1 - η) • Measure.dirac ((0 : Parameters d), (0 : ℝ)) +
      ENNReal.ofReal η • Measure.dirac z_out
  have hbase := bernoulli_contamination_power_le ((0 : Parameters d), (0 : ℝ))
    (Measure.dirac z_out) hη0 hη1 n hφ_one hLevel
  have hout : z_out ∈ (TrainedRidge.boundedSet d B T)ᶜ := by
    intro hmem
    have hle : |z_out.2| ≤ T := hmem.2
    have habs : |(|T| + 1)| = |T| + 1 := abs_of_pos (by positivity)
    have ht : T ≤ |T| := le_abs_self T
    simp only [z_out] at hle
    linarith
  have hne : P₁ (TrainedRidge.boundedSet d B T)ᶜ ≠ 0 := by
    intro hzero
    have hge : ENNReal.ofReal η ≤ P₁ (TrainedRidge.boundedSet d B T)ᶜ := by
      simp only [P₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      refine le_trans ?_ le_add_self
      have h1 : (1 : ℝ≥0∞) ≤ Measure.dirac z_out (TrainedRidge.boundedSet d B T)ᶜ := by
        have hle := Measure.le_dirac_apply (a := z_out) (s := (TrainedRidge.boundedSet d B T)ᶜ)
        simp only [Set.indicator_of_mem hout, Pi.one_apply] at hle
        exact hle
      calc ENNReal.ofReal η = ENNReal.ofReal η * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal η * Measure.dirac z_out (TrainedRidge.boundedSet d B T)ᶜ := by gcongr
    rw [hzero] at hge
    exact (ENNReal.ofReal_pos.mpr hη0).ne' (le_antisymm hge (by simp))
  have hnη : (n : ℝ) * η ≤ γ := by
    have hle : η ≤ γ / ((n : ℝ) + 1) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * η ≤ (n : ℝ) * (γ / ((n : ℝ) + 1)) := by gcongr
      _ ≤ ((n : ℝ) + 1) * (γ / ((n : ℝ) + 1)) := by gcongr; linarith
      _ = γ := mul_div_cancel₀ γ hpos.ne'
  refine ⟨P₁, hbase.1, hne, ?_⟩
  exact hbase.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hnη))

/-- **Provable sample-access untestability of `MeasureStabilityTransfer.PureDPKernel` (`1 ≤ n`)**:
on `Z = ℝ, Θ = Bool`, modifying a constant differentially private kernel `K₀ S = dirac false` at
the single null dataset `S = 0` to `K₁ S = dirac true` yields `K₀ =ᵐ[sampleLaw P n] K₁` under
`P = volume.restrict [0, 1]` while violating `PureDPKernel K₁ ε_dp` for EVERY `ε_dp : ℝ`. -/
theorem bridge_untestable_pureDPKernel_point_perturbation
    {n : ℕ} (hn : 1 ≤ n) (ε_dp : ℝ) (hε : 0 ≤ ε_dp) :
    let P : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let K₀ : Kernel (Fin n → ℝ) Bool := Kernel.const (Fin n → ℝ) (Measure.dirac false)
    let K₁ : Kernel (Fin n → ℝ) Bool :=
      { toFun := fun S => if S = 0 then Measure.dirac true else Measure.dirac false
        measurable' := by
          have hsing : MeasurableSet ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) :=
            measurableSet_singleton 0
          have heq : (fun S : Fin n → ℝ => if S = 0 then Measure.dirac true else Measure.dirac false) =
              Set.piecewise {(0 : Fin n → ℝ)} (fun _ => Measure.dirac true)
                (fun _ => Measure.dirac false) := by
            funext S; simp [Set.piecewise]
          rw [heq]
          exact Measurable.piecewise hsing measurable_const measurable_const }
    IsProbabilityMeasure P ∧ IsMarkovKernel K₀ ∧ IsMarkovKernel K₁ ∧
      MeasureStabilityTransfer.PureDPKernel K₀ ε_dp ∧
      ¬ MeasureStabilityTransfer.PureDPKernel K₁ ε_dp ∧
      (∀ᵐ S ∂StatLean.StatisticalLearning.sampleLaw P n, K₀ S = K₁ S) := by
  intro P K₀ K₁
  have hP : IsProbabilityMeasure P := by
    constructor
    simp [P, Real.volume_Icc]
  have hK₀ : IsMarkovKernel K₀ := inferInstance
  have hK₁ : IsMarkovKernel K₁ := by
    refine ⟨fun S => ?_⟩
    dsimp [K₁]
    split_ifs <;> infer_instance
  have hdp0 : MeasureStabilityTransfer.PureDPKernel K₀ ε_dp := by
    intro S i z' E _
    simp only [K₀, Kernel.const_apply]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε_dp) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
    calc Measure.dirac false E = 1 * Measure.dirac false E := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε_dp) * Measure.dirac false E := by gcongr
  have hnot1 : ¬ MeasureStabilityTransfer.PureDPKernel K₁ ε_dp := by
    intro hdp
    let i₀ : Fin n := ⟨0, by omega⟩
    let S : Fin n → ℝ := 0
    have hS'ne : Function.update S i₀ (1 : ℝ) ≠ 0 := by
      intro h0
      have hval := congrFun h0 i₀
      simp at hval
    have hbound := hdp S i₀ (1 : ℝ) {true} (measurableSet_singleton true)
    simp only [K₁, Kernel.coe_mk, ↓reduceIte, hS'ne,
      Measure.dirac_apply' _ (measurableSet_singleton true)] at hbound
    simp [S] at hbound
  have hae : ∀ᵐ S ∂StatLean.StatisticalLearning.sampleLaw P n, K₀ S = K₁ S := by
    have hnull : StatLean.StatisticalLearning.sampleLaw P n ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) = 0 := by
      have heq_pi : ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) =
          Set.univ.pi (fun _ : Fin n => ({(0 : ℝ)} : Set ℝ)) := by
        ext S; simp [funext_iff]
      rw [heq_pi]
      unfold StatLean.StatisticalLearning.sampleLaw
      rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) ?_
      simp [P, Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with S hS
    have hSne : S ≠ 0 := by simpa using hS
    simp [K₀, K₁, hSne]
  exact ⟨hP, hK₀, hK₁, hdp0, hnot1, hae⟩

/-- **Provable sample-access untestability of pointwise `LipschitzWith K f`**:
for EVERY `K : ℝ≥0`, `f = 0` and `g = indicator {0} 1` on `(ℝ, volume)` satisfy `f =ᵐ[volume] g`,
`LipschitzWith K f`, and `¬ LipschitzWith K g`, making every level-`α` IID sample test powerless. -/
theorem bridge_untestable_lipschitz_ae_noninvariant (K : ℝ≥0) (n : ℕ)
    {φ : (Fin n → ℝ × ℝ) → ℝ≥0∞} {α : ℝ≥0∞}
    (hLevel : ∀ f : ℝ → ℝ, (hf : Measurable f) → LipschitzWith K f →
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
        (dataLaw MeasureTheory.volume (Kernel.deterministic f hf)) n) ≤ α) :
    ∃ (g : ℝ → ℝ) (hg : Measurable g), ¬ LipschitzWith K g ∧
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
        (dataLaw MeasureTheory.volume (Kernel.deterministic g hg)) n) ≤ α := by
  let f : ℝ → ℝ := fun _ => 0
  let g : ℝ → ℝ := Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ))
  have hfg : f =ᵐ[MeasureTheory.volume] g := by
    have hnull : MeasureTheory.volume ({0} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hx' : x ≠ 0 := by simpa using hx
    simp [f, g, hx']
  have hlip_f : LipschitzWith K f := LipschitzWith.const' 0
  have hnot_g : ¬ LipschitzWith K g := by
    intro hlip
    have hcont : Continuous g := hlip.continuous
    have hopen : IsOpen (g ⁻¹' Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi.preimage hcont
    have hpre : g ⁻¹' Set.Ioi (1 / 2 : ℝ) = {0} := by
      ext x
      by_cases hx : x = 0
      · subst hx
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, g, Set.indicator_singleton]
        norm_num
      · simp [g, hx]
    rw [hpre] at hopen
    have hnhds : ({0} : Set ℝ) ∈ nhds (0 : ℝ) := hopen.mem_nhds rfl
    rw [Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε, hball⟩
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hzero : ε / 2 = 0 := by simpa using hball hmem
    linarith
  exact bridge_untestable_ae_noninvariant_property
    ⟨f, g, measurable_const, measurable_const.indicator (measurableSet_singleton 0),
      hfg, hlip_f, hnot_g⟩ hLevel

/-! ### 5B. Mixture-of-IID Non-Membership & Single-Dataset Untestability (`GuardedContaminated`,
`WithoutReplacement` with deterministic task) -/

/-- Auxiliary evaluation of `lintegral` against `Measure.dirac` for any `AEMeasurable` integrand
(requires NO `MeasurableSingletonClass`). -/
private lemma lintegral_dirac_of_aemeasurable {α : Type*} [MeasurableSpace α]
    (x : α) {f : α → ℝ≥0∞} (hf : AEMeasurable f (Measure.dirac x)) :
    (∫⁻ a, f a ∂Measure.dirac x) = f x := by
  rw [lintegral_congr_ae hf.ae_eq_mk, lintegral_dirac' x hf.measurable_mk]
  obtain ⟨t, ht_sub, ht_meas, ht_zero⟩ := exists_measurable_superset_of_null hf.ae_eq_mk
  have hx_not : x ∉ t := by
    intro hxt
    have h1 : (Measure.dirac x) t = 1 := by
      rw [Measure.dirac_apply' x ht_meas, Set.indicator_of_mem hxt, Pi.one_apply]
    rw [h1] at ht_zero
    exact one_ne_zero ht_zero
  have hnot_neq : x ∉ {a | ¬ f a = hf.mk f a} := fun hx => hx_not (ht_sub hx)
  exact (not_not.mp hnot_neq).symm

/-- Auxiliary evaluation of the 50/50 mixture of two Dirac probability measures on `Unit × Bool`. -/
private lemma two_dirac_mixture_props (n : ℕ) :
    let μ₀ : Measure (Unit × Bool) := Measure.dirac ((), false)
    let μ₁ : Measure (Unit × Bool) := Measure.dirac ((), true)
    let M : Measure (Measure (Unit × Bool)) :=
      ((2 : ℝ≥0∞)⁻¹) • Measure.dirac μ₀ + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac μ₁
    (∀ᵐ ρ ∂M, ρ ∈ (Set.univ : Set (Measure (Unit × Bool))) ∧ IsProbabilityMeasure ρ) ∧
    (∀ (E : Set (Fin n → Unit × Bool)), MeasurableSet E →
      (M.bind (fun r => StatLean.StatisticalLearning.sampleLaw r n)) E =
        (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw μ₀ n E +
          (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw μ₁ n E) := by
  intro μ₀ μ₁ M
  let P : Set (Measure (Unit × Bool)) := {ρ | IsProbabilityMeasure ρ}
  have hP : MeasurableSet P := by
    simpa only [P, Set.preimage, Set.mem_singleton_iff, ← isProbabilityMeasure_iff] using
      (Measure.measurable_coe (α := Unit × Bool) MeasurableSet.univ) (measurableSet_singleton 1)
  have hM_P : ∀ᵐ ρ ∂M, ρ ∈ P := by
    rw [ae_iff]
    have hset : {ρ : Measure (Unit × Bool) | ¬ ρ ∈ P} = Pᶜ := rfl
    rw [hset]
    simp only [M, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hP.compl]
    have h0 : μ₀ ∉ Pᶜ := fun h => h (inferInstance : IsProbabilityMeasure μ₀)
    have h1 : μ₁ ∉ Pᶜ := fun h => h (inferInstance : IsProbabilityMeasure μ₁)
    simp [h0, h1]
  have hdir0_P : ∀ᵐ ρ ∂Measure.dirac μ₀, ρ ∈ P := by
    rw [ae_iff]
    have hset : {ρ : Measure (Unit × Bool) | ¬ ρ ∈ P} = Pᶜ := rfl
    rw [hset, Measure.dirac_apply' _ hP.compl]
    have h0 : μ₀ ∉ Pᶜ := fun h => h (inferInstance : IsProbabilityMeasure μ₀)
    simp [h0]
  have hdir1_P : ∀ᵐ ρ ∂Measure.dirac μ₁, ρ ∈ P := by
    rw [ae_iff]
    have hset : {ρ : Measure (Unit × Bool) | ¬ ρ ∈ P} = Pᶜ := rfl
    rw [hset, Measure.dirac_apply' _ hP.compl]
    have h1 : μ₁ ∉ Pᶜ := fun h => h (inferInstance : IsProbabilityMeasure μ₁)
    simp [h1]
  have hae_M : AEMeasurable (fun r : Measure (Unit × Bool) =>
      StatLean.StatisticalLearning.sampleLaw r n) M := by
    rw [← Measure.restrict_eq_self_of_ae_mem hM_P]
    exact aemeasurable_restrict_of_measurable_subtype hP (Bridge.Limits.measurable_sampleLaw n)
  have hae_0 : AEMeasurable (fun r : Measure (Unit × Bool) =>
      StatLean.StatisticalLearning.sampleLaw r n) (Measure.dirac μ₀) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hdir0_P]
    exact aemeasurable_restrict_of_measurable_subtype hP (Bridge.Limits.measurable_sampleLaw n)
  have hae_1 : AEMeasurable (fun r : Measure (Unit × Bool) =>
      StatLean.StatisticalLearning.sampleLaw r n) (Measure.dirac μ₁) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hdir1_P]
    exact aemeasurable_restrict_of_measurable_subtype hP (Bridge.Limits.measurable_sampleLaw n)
  refine ⟨hM_P.mono fun ρ hρ => ⟨Set.mem_univ _, hρ⟩, fun E hE => ?_⟩
  rw [Measure.bind_apply hE hae_M]
  simp only [M, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  have hdir0 : (∫⁻ a, StatLean.StatisticalLearning.sampleLaw a n E ∂Measure.dirac μ₀) =
      StatLean.StatisticalLearning.sampleLaw μ₀ n E :=
    lintegral_dirac_of_aemeasurable μ₀ (f := fun a => StatLean.StatisticalLearning.sampleLaw a n E)
      ((Measure.measurable_coe hE).comp_aemeasurable hae_0)
  have hdir1 : (∫⁻ a, StatLean.StatisticalLearning.sampleLaw a n E ∂Measure.dirac μ₁) =
      StatLean.StatisticalLearning.sampleLaw μ₁ n E :=
    lintegral_dirac_of_aemeasurable μ₁ (f := fun a => StatLean.StatisticalLearning.sampleLaw a n E)
      ((Measure.measurable_coe hE).comp_aemeasurable hae_1)
  rw [hdir0, hdir1]

/-- **Single-dataset untestability of `GuardedContaminated` against `Sampling.MixtureOfIID`
(`2 ≤ n`)**: every `GuardedContaminated ρ Q ε S` is an IID product law, whereas the 50/50 mixture
of two Dirac IID laws on `Unit × Bool` is a genuine `Sampling.MixtureOfIID` that is NEVER
`GuardedContaminated` (for ANY `ρ, Q, ε`), yet every level-`α` single-dataset test on IID laws has
power `≤ α` against it. -/
theorem bridge_untestable_contaminated_vs_mixture {n : ℕ} (hn : 2 ≤ n) :
    ∃ (M : Measure (Measure (Unit × Bool))) (_ : IsProbabilityMeasure M)
      (S_mix : Measure (Fin n → Unit × Bool)),
      Sampling.MixtureOfIID M S_mix ∧
      (∀ (ρ Q : Measure (Unit × Bool)) (ε : ℝ≥0∞), ¬ GuardedContaminated ρ Q ε S_mix) ∧
      (∀ (φ : (Fin n → Unit × Bool) → ℝ≥0∞), Measurable φ → (∀ d, φ d ≤ 1) → ∀ α : ℝ≥0∞,
        (∀ μ : Measure (Unit × Bool), IsProbabilityMeasure μ →
          (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw μ n) ≤ α) →
        (∫⁻ d, φ d ∂S_mix) ≤ α) := by
  let μ₀ : Measure (Unit × Bool) := Measure.dirac ((), false)
  let μ₁ : Measure (Unit × Bool) := Measure.dirac ((), true)
  let M : Measure (Measure (Unit × Bool)) :=
    ((2 : ℝ≥0∞)⁻¹) • Measure.dirac μ₀ + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac μ₁
  have hM : IsProbabilityMeasure M := by
    constructor
    simp [M, ENNReal.inv_two_add_inv_two]
  let S_mix : Measure (Fin n → Unit × Bool) :=
    M.bind (fun ρ => StatLean.StatisticalLearning.sampleLaw ρ n)
  have hmix : Sampling.MixtureOfIID M S_mix := rfl
  have hmix_props := two_dirac_mixture_props n
  have hnot_cont : ∀ (ρ Q : Measure (Unit × Bool)) (ε : ℝ≥0∞), ¬ GuardedContaminated ρ Q ε S_mix := by
    intro ρ Q ε hgc
    have hν_prob : IsProbabilityMeasure ((1 - ε) • ρ + ε • Q) := hgc.isProbabilityMeasure_mixture
    let ν : Measure (Unit × Bool) := (1 - ε) • ρ + ε • Q
    have hEq : S_mix = StatLean.StatisticalLearning.sampleLaw ν n := hgc.contaminated
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let E0 : Set (Fin n → Unit × Bool) := Set.univ.pi (fun j => if j = i0 then {((), false)} else Set.univ)
    let E1 : Set (Fin n → Unit × Bool) := Set.univ.pi (fun j => if j = i1 then {((), true)} else Set.univ)
    let E01 : Set (Fin n → Unit × Bool) :=
      Set.univ.pi (fun j => if j = i0 then {((), false)} else if j = i1 then {((), true)} else Set.univ)
    have hS_apply : ∀ E : Set (Fin n → Unit × Bool), MeasurableSet E →
        S_mix E = (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw μ₀ n E +
          (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw μ₁ n E := hmix_props.2
    have hE0_meas : MeasurableSet E0 := MeasurableSet.univ_pi fun j => by split_ifs <;> simp
    have hE1_meas : MeasurableSet E1 := MeasurableSet.univ_pi fun j => by split_ifs <;> simp
    have hE01_meas : MeasurableSet E01 := MeasurableSet.univ_pi fun j => by split_ifs <;> simp
    have hpi_E0 : StatLean.StatisticalLearning.sampleLaw ν n E0 = ν {((), false)} := by
      unfold StatLean.StatisticalLearning.sampleLaw
      rw [Measure.pi_pi]
      rw [Finset.prod_eq_single i0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hpi_E1 : StatLean.StatisticalLearning.sampleLaw ν n E1 = ν {((), true)} := by
      unfold StatLean.StatisticalLearning.sampleLaw
      rw [Measure.pi_pi]
      rw [Finset.prod_eq_single i1]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i1) h
    have hpi_E01 : StatLean.StatisticalLearning.sampleLaw ν n E01 = ν {((), false)} * ν {((), true)} := by
      unfold StatLean.StatisticalLearning.sampleLaw
      rw [Measure.pi_pi]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.prod_eq_single i1]
      · simp [hi01.symm]
      · intro j hj hj1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
        simp [hj0, hj1]
      · intro h
        exact absurd (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩) h
    have hμ0_E0 : StatLean.StatisticalLearning.sampleLaw μ₀ n E0 = 1 := by
      unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun j _ => ?_; split_ifs <;> simp [μ₀]
    have hμ1_E1 : StatLean.StatisticalLearning.sampleLaw μ₁ n E1 = 1 := by
      unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun j _ => ?_; split_ifs <;> simp [μ₁]
    have hμ0_E01 : StatLean.StatisticalLearning.sampleLaw μ₀ n E01 = 0 := by
      unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i1) ?_
      simp [hi01.symm, μ₀]
    have hμ1_E01 : StatLean.StatisticalLearning.sampleLaw μ₁ n E01 = 0 := by
      unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      simp [μ₁]
    have hν0_ne : ν {((), false)} ≠ 0 := by
      rw [← hpi_E0, ← hEq, hS_apply E0 hE0_meas, hμ0_E0, mul_one]
      intro h0
      have hinv : (2 : ℝ≥0∞)⁻¹ = 0 := (add_eq_zero.mp h0).1
      norm_num at hinv
    have hν1_ne : ν {((), true)} ≠ 0 := by
      rw [← hpi_E1, ← hEq, hS_apply E1 hE1_meas, hμ1_E1, mul_one]
      intro h0
      have hinv : (2 : ℝ≥0∞)⁻¹ = 0 := (add_eq_zero.mp h0).2
      norm_num at hinv
    have hprod_zero : ν {((), false)} * ν {((), true)} = 0 := by
      rw [← hpi_E01, ← hEq, hS_apply E01 hE01_meas, hμ0_E01, hμ1_E01]
      simp
    rcases mul_eq_zero.mp hprod_zero with h | h
    · exact hν0_ne h
    · exact hν1_ne h
  have hpower : ∀ (φ : (Fin n → Unit × Bool) → ℝ≥0∞), Measurable φ → (∀ d, φ d ≤ 1) → ∀ α : ℝ≥0∞,
      (∀ μ : Measure (Unit × Bool), IsProbabilityMeasure μ →
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw μ n) ≤ α) →
      (∫⁻ d, φ d ∂S_mix) ≤ α := by
    intro φ hφ hφ_one α hLevel
    exact bridge_untestable_iid_subfamily (Set.Subset.refl _) hmix_props.1 hmix hφ hφ_one
      (fun ρ _ hprob => hLevel ρ hprob)
  exact ⟨M, hM, S_mix, hmix, hnot_cont, hpower⟩

/-- **Single-dataset untestability of `ExpandedAssumptionsTheory.BlockSubsampledLaw`
(`1 ≤ τ`, `2 ≤ n / τ`)**: the 50/50 mixture of two Dirac IID laws on `Unit × Bool` pushes forward
under `blockSubsample n τ hτ` to the 50/50 mixture of two Dirac IID laws of size `n / τ ≥ 2`,
which is NEVER `sampleLaw ρ (n / τ)` for any probability measure `ρ`, hence NEVER satisfies
`BlockSubsampledLaw ρ τ hτ S_mix`, yet every level-`α` single-dataset test on IID laws has
power `≤ α` against `S_mix`. -/
theorem bridge_untestable_blockSubsampled_vs_mixture {n τ : ℕ} (hτ : 1 ≤ τ) (hnt : 2 ≤ n / τ) :
    ∃ (M : Measure (Measure (Unit × Bool))) (_ : IsProbabilityMeasure M)
      (S_mix : Measure (Fin n → Unit × Bool)),
      Sampling.MixtureOfIID M S_mix ∧
      (∀ (ρ : Measure (Unit × Bool)), IsProbabilityMeasure ρ →
        ¬ ExpandedAssumptionsTheory.BlockSubsampledLaw ρ τ hτ S_mix) ∧
      (∀ (φ : (Fin n → Unit × Bool) → ℝ≥0∞), Measurable φ → (∀ d, φ d ≤ 1) → ∀ α : ℝ≥0∞,
        (∀ μ : Measure (Unit × Bool), IsProbabilityMeasure μ →
          (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw μ n) ≤ α) →
        (∫⁻ d, φ d ∂S_mix) ≤ α) := by
  let μ₀ : Measure (Unit × Bool) := Measure.dirac ((), false)
  let μ₁ : Measure (Unit × Bool) := Measure.dirac ((), true)
  let M : Measure (Measure (Unit × Bool)) :=
    ((2 : ℝ≥0∞)⁻¹) • Measure.dirac μ₀ + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac μ₁
  have hM : IsProbabilityMeasure M := by
    constructor
    simp [M, ENNReal.inv_two_add_inv_two]
  let S_mix : Measure (Fin n → Unit × Bool) :=
    M.bind (fun ρ => StatLean.StatisticalLearning.sampleLaw ρ n)
  have hmix : Sampling.MixtureOfIID M S_mix := rfl
  have hmix_props := two_dirac_mixture_props n
  have hnot_blk : ∀ (ρ : Measure (Unit × Bool)), IsProbabilityMeasure ρ →
      ¬ ExpandedAssumptionsTheory.BlockSubsampledLaw ρ τ hτ S_mix := by
    intro ρ hρ hblk
    unfold ExpandedAssumptionsTheory.BlockSubsampledLaw at hblk
    have hmap_apply : ∀ E : Set (Fin (n / τ) → Unit × Bool), MeasurableSet E →
        S_mix.map (ExpandedAssumptionsTheory.blockSubsample n τ hτ) E =
          (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw μ₀ (n / τ) E +
          (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw μ₁ (n / τ) E := by
      intro E hE
      have hmeas_b := ExpandedAssumptionsTheory.measurable_blockSubsample (Z := Unit × Bool) n τ hτ
      rw [Measure.map_apply hmeas_b hE, hmix_props.2 _ (hmeas_b hE)]
      have h0 : StatLean.StatisticalLearning.sampleLaw μ₀ n (ExpandedAssumptionsTheory.blockSubsample n τ hτ ⁻¹' E) =
          StatLean.StatisticalLearning.sampleLaw μ₀ (n / τ) E := by
        rw [← Measure.map_apply hmeas_b hE]
        exact congrFun (congrArg DFunLike.coe
          (ExpandedAssumptionsTheory.blockSubsampledLaw_of_iid (ρ := μ₀) rfl τ hτ)) E
      have h1 : StatLean.StatisticalLearning.sampleLaw μ₁ n (ExpandedAssumptionsTheory.blockSubsample n τ hτ ⁻¹' E) =
          StatLean.StatisticalLearning.sampleLaw μ₁ (n / τ) E := by
        rw [← Measure.map_apply hmeas_b hE]
        exact congrFun (congrArg DFunLike.coe
          (ExpandedAssumptionsTheory.blockSubsampledLaw_of_iid (ρ := μ₁) rfl τ hτ)) E
      rw [h0, h1]
    let m : ℕ := n / τ
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by
      intro h
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      exact Nat.zero_ne_one hv
    let E0 : Set (Fin m → Unit × Bool) :=
      Set.univ.pi (fun j => if j = i0 then {((), false)} else Set.univ)
    let E1 : Set (Fin m → Unit × Bool) :=
      Set.univ.pi (fun j => if j = i1 then {((), true)} else Set.univ)
    let E01 : Set (Fin m → Unit × Bool) :=
      Set.univ.pi (fun j => if j = i0 then {((), false)} else if j = i1 then {((), true)} else Set.univ)
    have hE0_meas : MeasurableSet E0 := MeasurableSet.univ_pi fun j => by split_ifs <;> simp
    have hE1_meas : MeasurableSet E1 := MeasurableSet.univ_pi fun j => by split_ifs <;> simp
    have hE01_meas : MeasurableSet E01 := MeasurableSet.univ_pi fun j => by split_ifs <;> simp
    have hpi_E0 : StatLean.StatisticalLearning.sampleLaw ρ m E0 = ρ {((), false)} := by
      unfold StatLean.StatisticalLearning.sampleLaw
      rw [Measure.pi_pi, Finset.prod_eq_single i0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hpi_E1 : StatLean.StatisticalLearning.sampleLaw ρ m E1 = ρ {((), true)} := by
      unfold StatLean.StatisticalLearning.sampleLaw
      rw [Measure.pi_pi, Finset.prod_eq_single i1]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i1) h
    have hpi_E01 : StatLean.StatisticalLearning.sampleLaw ρ m E01 = ρ {((), false)} * ρ {((), true)} := by
      unfold StatLean.StatisticalLearning.sampleLaw
      rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.prod_eq_single i1]
      · simp [hi01.symm]
      · intro j hj hj1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
        simp [hj0, hj1]
      · intro h
        exact absurd (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩) h
    have hμ0_E0 : StatLean.StatisticalLearning.sampleLaw μ₀ m E0 = 1 := by
      unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun j _ => ?_; split_ifs <;> simp [μ₀]
    have hμ1_E1 : StatLean.StatisticalLearning.sampleLaw μ₁ m E1 = 1 := by
      unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun j _ => ?_; split_ifs <;> simp [μ₁]
    have hμ0_E01 : StatLean.StatisticalLearning.sampleLaw μ₀ m E01 = 0 := by
      unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i1) ?_
      simp [hi01.symm, μ₀]
    have hμ1_E01 : StatLean.StatisticalLearning.sampleLaw μ₁ m E01 = 0 := by
      unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      simp [μ₁]
    have hρ0_ne : ρ {((), false)} ≠ 0 := by
      have h := hmap_apply E0 hE0_meas
      rw [hblk, hpi_E0, hμ0_E0, mul_one] at h
      rw [h]
      intro h0
      have hinv : (2 : ℝ≥0∞)⁻¹ = 0 := (add_eq_zero.mp h0).1
      norm_num at hinv
    have hρ1_ne : ρ {((), true)} ≠ 0 := by
      have h := hmap_apply E1 hE1_meas
      rw [hblk, hpi_E1, hμ1_E1, mul_one] at h
      rw [h]
      intro h0
      have hinv : (2 : ℝ≥0∞)⁻¹ = 0 := (add_eq_zero.mp h0).2
      norm_num at hinv
    have hprod_zero : ρ {((), false)} * ρ {((), true)} = 0 := by
      have h := hmap_apply E01 hE01_meas
      rw [hblk, hpi_E01, hμ0_E01, hμ1_E01] at h
      simpa using h
    rcases mul_eq_zero.mp hprod_zero with h | h
    · exact hρ0_ne h
    · exact hρ1_ne h
  have hpower : ∀ (φ : (Fin n → Unit × Bool) → ℝ≥0∞), Measurable φ → (∀ d, φ d ≤ 1) → ∀ α : ℝ≥0∞,
      (∀ μ : Measure (Unit × Bool), IsProbabilityMeasure μ →
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw μ n) ≤ α) →
      (∫⁻ d, φ d ∂S_mix) ≤ α := by
    intro φ hφ hφ_one α hLevel
    exact bridge_untestable_iid_subfamily (Set.Subset.refl _) hmix_props.1 hmix hφ hφ_one
      (fun ρ _ hprob => hLevel ρ hprob)
  exact ⟨M, hM, S_mix, hmix, hnot_blk, hpower⟩

/-- **Single-dataset untestability of deterministic `Sampling.WithoutReplacement` for ALL `1 ≤ n`**:
on `X = Fin n, Y = Bool`, the 50/50 mixture `S_mix = (1/2) S₀ + (1/2) S₁` of the two genuine
deterministic `WithoutReplacement` dataset laws (`f₀ ≡ false` and `f₁ ≡ true`) puts positive
probability on both `fun i => (i, false)` and `fun i => (i, true)` and is therefore NEVER
`Sampling.WithoutReplacement (Kernel.deterministic f hf) S_mix` for ANY deterministic target
`f : Fin n → Bool`, yet every level-`α` single-dataset test on deterministic `WithoutReplacement`
laws has power `≤ α` against `S_mix`. -/
theorem bridge_untestable_wor_det_vs_mixture {n : ℕ} (hn : 1 ≤ n) :
    ∃ (S₀ S₁ S_mix : Measure (Fin n → Fin n × Bool)),
      Sampling.WithoutReplacement (Kernel.deterministic (fun _ : Fin n => false) measurable_const) S₀ ∧
      Sampling.WithoutReplacement (Kernel.deterministic (fun _ : Fin n => true) measurable_const) S₁ ∧
      S_mix = ((2 : ℝ≥0∞)⁻¹) • S₀ + ((2 : ℝ≥0∞)⁻¹) • S₁ ∧
      (∀ (f : Fin n → Bool) (hf : Measurable f),
        ¬ Sampling.WithoutReplacement (Kernel.deterministic f hf) S_mix) ∧
      (∀ (φ : (Fin n → Fin n × Bool) → ℝ≥0∞), Measurable φ → (∀ d, φ d ≤ 1) → ∀ α : ℝ≥0∞,
        (∀ (f : Fin n → Bool) (hf : Measurable f) (S : Measure (Fin n → Fin n × Bool)),
          Sampling.WithoutReplacement (Kernel.deterministic f hf) S →
          (∫⁻ d, φ d ∂S) ≤ α) →
        (∫⁻ d, φ d ∂S_mix) ≤ α) := by
  let injSet : Set (Fin n → Fin n) := {x : Fin n → Fin n | Function.Injective x}
  let S₀ : Measure (Fin n → Fin n × Bool) :=
    (uniformOn injSet).bind (Sampling.labelled (Kernel.deterministic (fun _ : Fin n => false) measurable_const))
  let S₁ : Measure (Fin n → Fin n × Bool) :=
    (uniformOn injSet).bind (Sampling.labelled (Kernel.deterministic (fun _ : Fin n => true) measurable_const))
  let S_mix : Measure (Fin n → Fin n × Bool) :=
    ((2 : ℝ≥0∞)⁻¹) • S₀ + ((2 : ℝ≥0∞)⁻¹) • S₁
  have hlabelled_det : ∀ (f : Fin n → Bool) (hf : Measurable f) (x : Fin n → Fin n),
      Sampling.labelled (Kernel.deterministic f hf) x = Measure.dirac (fun i : Fin n => (x i, f (x i))) := by
    intro f hf x
    unfold Sampling.labelled
    have hstep : ∀ i : Fin n,
        (Kernel.deterministic f hf (x i)).map (Prod.mk (x i)) = Measure.dirac (x i, f (x i)) := by
      intro i
      rw [Kernel.deterministic_apply]
      exact Measure.map_dirac (f (x i))
    simp_rw [hstep]
    exact pi_dirac_eq _
  have hunif_id_pos : uniformOn injSet {id} ≠ 0 := by
    rw [ne_eq, uniformOn_eq_zero_iff (Set.toFinite injSet)]
    intro h
    have hmem : (id : Fin n → Fin n) ∈ injSet ∩ {id} := ⟨Function.injective_id, Set.mem_singleton id⟩
    rw [h] at hmem
    exact hmem
  have hnot_wor : ∀ (f : Fin n → Bool) (hf : Measurable f),
      ¬ Sampling.WithoutReplacement (Kernel.deterministic f hf) S_mix := by
    intro f hf hwor
    let i₀ : Fin n := ⟨0, by omega⟩
    let d_opp : Fin n → Fin n × Bool := fun i => (i, !(f i₀))
    have hE : MeasurableSet ({d_opp} : Set (Fin n → Fin n × Bool)) := measurableSet_singleton d_opp
    have hwor_zero : S_mix {d_opp} = 0 := by
      rw [hwor]
      have hmeas_lbl : Measurable (Sampling.labelled (n := n) (Kernel.deterministic f hf)) := by
        intro t _; exact (Set.toFinite _).measurableSet
      rw [Measure.bind_apply hE hmeas_lbl.aemeasurable]
      refine lintegral_eq_zero_iff (Measurable.comp (Measure.measurable_coe hE) hmeas_lbl) |>.mpr ?_
      refine Filter.Eventually.of_forall fun x => ?_
      change Sampling.labelled (Kernel.deterministic f hf) x {d_opp} = 0
      rw [hlabelled_det f hf x, Measure.dirac_apply' _ hE]
      have hne : (fun i : Fin n => (x i, f (x i))) ≠ d_opp := by
        intro heq
        have hpair := congrFun heq i₀
        have hx0 : x i₀ = i₀ := congrArg Prod.fst hpair
        have hf0 : f (x i₀) = !(f i₀) := congrArg Prod.snd hpair
        rw [hx0] at hf0
        cases hfb : f i₀ <;> simp [hfb] at hf0
      simp [hne]
    have hdir_pos : ∀ (b : Bool), (∀ i : Fin n, d_opp i = (i, b)) →
        (uniformOn injSet).bind (Sampling.labelled (Kernel.deterministic (fun _ : Fin n => b) measurable_const)) {d_opp} ≠ 0 := by
      intro b hb
      have hmeas_lbl : Measurable (Sampling.labelled (n := n)
          (Kernel.deterministic (fun _ : Fin n => b) measurable_const)) := by
        intro t _; exact (Set.toFinite _).measurableSet
      rw [Measure.bind_apply hE hmeas_lbl.aemeasurable]
      have hge : uniformOn injSet {id} ≤
          ∫⁻ x, Sampling.labelled (Kernel.deterministic (fun _ : Fin n => b) measurable_const) x {d_opp} ∂uniformOn injSet := by
        calc uniformOn injSet {id}
            = ∫⁻ _ in ({id} : Set (Fin n → Fin n)), (1 : ℝ≥0∞) ∂uniformOn injSet := by simp
          _ ≤ ∫⁻ x in ({id} : Set (Fin n → Fin n)),
                Sampling.labelled (Kernel.deterministic (fun _ : Fin n => b) measurable_const) x {d_opp} ∂uniformOn injSet := by
              refine setLIntegral_mono' (measurableSet_singleton id) fun x hx => ?_
              have hxeq : x = id := Set.mem_singleton_iff.mp hx
              subst hxeq
              rw [hlabelled_det _ measurable_const id, Measure.dirac_apply' _ hE]
              have hd : (fun i : Fin n => (i, b)) = d_opp := by funext i; exact (hb i).symm
              simp [hd]
          _ ≤ ∫⁻ x, Sampling.labelled (Kernel.deterministic (fun _ : Fin n => b) measurable_const) x {d_opp} ∂uniformOn injSet :=
              setLIntegral_le_lintegral _ _
      intro h0
      rw [h0] at hge
      exact hunif_id_pos (le_antisymm hge (by simp))
    have hS_pos : S_mix {d_opp} ≠ 0 := by
      simp only [S_mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      cases hfb : f i₀
      · have h1 := hdir_pos true (fun i => by simp [d_opp, hfb])
        intro h0
        have hright : (2 : ℝ≥0∞)⁻¹ * S₁ {d_opp} = 0 := (add_eq_zero.mp h0).2
        rcases mul_eq_zero.mp hright with hinv | hs1
        · norm_num at hinv
        · exact h1 hs1
      · have h0' := hdir_pos false (fun i => by simp [d_opp, hfb])
        intro h0
        have hleft : (2 : ℝ≥0∞)⁻¹ * S₀ {d_opp} = 0 := (add_eq_zero.mp h0).1
        rcases mul_eq_zero.mp hleft with hinv | hs0
        · norm_num at hinv
        · exact h0' hs0
    exact hS_pos hwor_zero
  have hpower : ∀ (φ : (Fin n → Fin n × Bool) → ℝ≥0∞), Measurable φ → (∀ d, φ d ≤ 1) → ∀ α : ℝ≥0∞,
      (∀ (f : Fin n → Bool) (hf : Measurable f) (S : Measure (Fin n → Fin n × Bool)),
        Sampling.WithoutReplacement (Kernel.deterministic f hf) S →
        (∫⁻ d, φ d ∂S) ≤ α) →
      (∫⁻ d, φ d ∂S_mix) ≤ α := by
    intro φ _ _ α hLevel
    simp only [S_mix, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    calc ((2 : ℝ≥0∞)⁻¹) * (∫⁻ d, φ d ∂S₀) + ((2 : ℝ≥0∞)⁻¹) * (∫⁻ d, φ d ∂S₁)
        ≤ ((2 : ℝ≥0∞)⁻¹) * α + ((2 : ℝ≥0∞)⁻¹) * α :=
          add_le_add (mul_le_mul_right (hLevel _ measurable_const S₀ rfl) _)
            (mul_le_mul_right (hLevel _ measurable_const S₁ rfl) _)
      _ = (((2 : ℝ≥0∞)⁻¹) + ((2 : ℝ≥0∞)⁻¹)) * α := (add_mul _ _ _).symm
      _ = α := by rw [ENNReal.inv_two_add_inv_two, one_mul]
  exact ⟨S₀, S₁, S_mix, rfl, rfl, rfl, hnot_wor, hpower⟩

/-! ### 5C. Query-Access Infinite-Domain Untestability (`access_model = "queries"`) -/

/-- **Query-access finite-prefix untestability of `Filter.atTop` asymptotic properties**:
for ANY finite set of natural-number queries `qs : Fin m → ℕ`, ANY predicate `P : ℕ → ℕ → Prop`
that admits a counterexample value `y_bad k` for every `k`, and ANY sequence `f : ℕ → ℕ`, there
exists `g : ℕ → ℕ` agreeing with `f` at ALL queried indices `qs i` while refuting
`∀ᶠ k in Filter.atTop, P k (g k)`. -/
theorem bridge_untestable_query_atTop_prefix
    {m : ℕ} (qs : Fin m → ℕ) (P : ℕ → ℕ → Prop)
    (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y) (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ i : Fin m, g (qs i) = f (qs i)) ∧
      ¬ (∀ᶠ k : ℕ in Filter.atTop, P k (g k)) := by
  let M : ℕ := Finset.sup Finset.univ qs + 1
  choose ybad hybad using hbad
  let g : ℕ → ℕ := fun k => if k < M then f k else ybad k
  refine ⟨g, fun i => ?_, ?_⟩
  · have hlt : qs i < M := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
    simp [g, hlt]
  · intro hev
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    let k₀ : ℕ := max N M
    have hkN : N ≤ k₀ := le_max_left N M
    have hkM : ¬ k₀ < M := not_lt.mpr (le_max_right N M)
    have hP : P k₀ (g k₀) := hN k₀ hkN
    simp only [g, hkM, ↓reduceIte] at hP
    exact hybad k₀ hP

/-- **Query-access untestability of `∀ t : ℕ` trajectory properties**:
for ANY finite query set `qs : Fin m → ℕ`, ANY pointwise predicate `P : ℕ → α → Prop` admitting a
violating value outside the queried indices, and ANY trajectory `u : ℕ → α`, there exists `v`
agreeing with `u` on EVERY queried index `qs i` while refuting `∀ t : ℕ, P t (v t)`. -/
theorem bridge_untestable_query_all_nat_traj
    {α : Type*} {m : ℕ} (qs : Fin m → ℕ) (P : ℕ → α → Prop)
    (hbad : ∀ k : ℕ, ∃ y : α, ¬ P k y) (u : ℕ → α) :
    ∃ v : ℕ → α, (∀ i : Fin m, v (qs i) = u (qs i)) ∧ ¬ (∀ t : ℕ, P t (v t)) := by
  let k₀ : ℕ := Finset.sup Finset.univ qs + 1
  obtain ⟨y₀, hy₀⟩ := hbad k₀
  let v : ℕ → α := fun t => if t = k₀ then y₀ else u t
  refine ⟨v, fun i => ?_, ?_⟩
  · have hne : qs i ≠ k₀ := Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
    simp [v, hne]
  · intro hall
    have hP := hall k₀
    simp only [v, ↓reduceIte] at hP
    exact hy₀ hP

/-- **Query-access untestability of finite breakpoints (`HasBreakpoints g S`) even with `Continuous g`**:
for ANY finite point-query set `qs : Fin m → ℝ` and ANY finite breakpoint set `S : Finset ℝ`,
there exists a continuous function `g₁ : ℝ → ℝ` vanishing on ALL queries `qs i` (agreeing with
`g₀ ≡ 0`) that is strictly quadratic on an open interval disjoint from `qs` and `S`, hence
satisfies `¬ DepthSeparationAndHierarchy.HasBreakpoints g₁ S`. -/
theorem bridge_untestable_query_breakpoints_cont
    {m : ℕ} (qs : Fin m → ℝ) (S : Finset ℝ) :
    ∃ g₁ : ℝ → ℝ, Continuous g₁ ∧ (∀ i : Fin m, g₁ (qs i) = 0) ∧
      ¬ DepthSeparationAndHierarchy.HasBreakpoints g₁ S := by
  let U : Finset ℝ := Finset.image qs Finset.univ ∪ S
  let R : ℝ := if hU : U.Nonempty then U.max' hU + 1 else 0
  have hgt : ∀ x ∈ U, x < R := by
    intro x hx
    have hne : U.Nonempty := ⟨x, hx⟩
    simp only [R, hne, ↓reduceDIte]
    exact lt_of_le_of_lt (Finset.le_max' U x hx) (by linarith)
  let g₁ : ℝ → ℝ := fun x => max 0 ((x - R) * (R + 2 - x))
  have hcont : Continuous g₁ :=
    continuous_const.max (((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)))
  have hzero : ∀ i : Fin m, g₁ (qs i) = 0 := by
    intro i
    have hlt : qs i < R := hgt (qs i) (Finset.mem_union_left S (Finset.mem_image_of_mem qs (Finset.mem_univ i)))
    have hneg : (qs i - R) * (R + 2 - qs i) ≤ 0 := by nlinarith
    simp [g₁, hneg]
  have hnot_bp : ¬ DepthSeparationAndHierarchy.HasBreakpoints g₁ S := by
    intro hbp
    have hdisj : ∀ s ∈ S, ¬ (R < s ∧ s < R + 2) := by
      intro s hs ⟨hRs, _⟩
      have hlt : s < R := hgt s (Finset.mem_union_right _ hs)
      linarith
    rcases hbp R (R + 2) (by linarith) hdisj with ⟨slope, intercept, haff⟩
    have hR : g₁ R = slope * R + intercept := haff R ⟨le_rfl, by linarith⟩
    have hR1 : g₁ (R + 1) = slope * (R + 1) + intercept := haff (R + 1) ⟨by linarith, by linarith⟩
    have hR2 : g₁ (R + 2) = slope * (R + 2) + intercept := haff (R + 2) ⟨by linarith, le_rfl⟩
    have hv0 : g₁ R = 0 := by simp [g₁]
    have hv1 : g₁ (R + 1) = 1 := by
      simp only [g₁]
      have : ((R + 1) - R) * (R + 2 - (R + 1)) = 1 := by ring
      rw [this]; norm_num
    have hv2 : g₁ (R + 2) = 0 := by
      simp only [g₁]
      have : ((R + 2) - R) * (R + 2 - (R + 2)) = 0 := by ring
      rw [this]; norm_num
    linarith
  exact ⟨g₁, hcont, hzero, hnot_bp⟩

/-- **Query-access untestability of real analyticity (`AnalyticOnNhd`), ODE flow (`HasDerivAt`),
and global `∀ t : ℝ, 0 ≤ f t` flow envelopes**:
for ANY finite point-query set `qs : Fin m → ℝ`, (1) there exists `g₁ : ℝ → ℝ` agreeing with `0`
on all queries `qs i` that is discontinuous at a single unqueried point `x₀`, hence neither
`AnalyticOnNhd ℝ g₁ Set.univ` nor `∀ t, HasDerivAt g₁ 0 t`; and (2) there exists a smooth
polynomial `p : ℝ → ℝ` with `∀ i, p (qs i) = 0` that is strictly negative at `x₀`
(`¬ ∀ t : ℝ, 0 ≤ p t`). -/
theorem bridge_untestable_query_analytic_and_ode {m : ℕ} (qs : Fin m → ℝ) :
    (∃ g₁ : ℝ → ℝ, (∀ i : Fin m, g₁ (qs i) = 0) ∧
      ¬ AnalyticOnNhd ℝ g₁ Set.univ ∧ ¬ (∀ t : ℝ, HasDerivAt g₁ 0 t)) ∧
    (∃ p : ℝ → ℝ, (∀ i : Fin m, p (qs i) = 0) ∧ ¬ (∀ t : ℝ, 0 ≤ p t)) := by
  let Q : Finset ℝ := Finset.image qs Finset.univ
  let x₀ : ℝ := if hQ : Q.Nonempty then Q.max' hQ + 1 else 0
  have hx₀ : ∀ i : Fin m, qs i ≠ x₀ := by
    intro i
    have hmem : qs i ∈ Q := Finset.mem_image_of_mem qs (Finset.mem_univ i)
    have hne : Q.Nonempty := ⟨qs i, hmem⟩
    have hlt : qs i < x₀ := by
      simp only [x₀, hne, ↓reduceDIte]
      exact lt_of_le_of_lt (Finset.le_max' Q (qs i) hmem) (by linarith)
    exact ne_of_lt hlt
  let g₁ : ℝ → ℝ := Set.indicator ({x₀} : Set ℝ) (fun _ => (1 : ℝ))
  have hnot_cont : ¬ ContinuousAt g₁ x₀ := by
    intro hcont
    have hopen := hcont.eventually (isOpen_Ioi.mem_nhds (by
      simp only [g₁, Set.indicator_singleton]; norm_num : (1 / 2 : ℝ) < g₁ x₀))
    rw [Metric.eventually_nhds_iff] at hopen
    rcases hopen with ⟨ε, hε, hball⟩
    have hlt : dist (x₀ + ε / 2) x₀ < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
    have hne : x₀ + ε / 2 ≠ x₀ := by linarith
    have hgt := hball hlt
    simp only [g₁, Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne)] at hgt
    linarith
  have hnot_an : ¬ AnalyticOnNhd ℝ g₁ Set.univ := fun han =>
    hnot_cont (han x₀ (Set.mem_univ x₀)).continuousAt
  have hnot_deriv : ¬ (∀ t : ℝ, HasDerivAt g₁ 0 t) := fun hd =>
    hnot_cont (hd x₀).continuousAt
  let p : ℝ → ℝ := fun t => - (∏ i : Fin m, (t - qs i) ^ 2)
  have hp_zero : ∀ i : Fin m, p (qs i) = 0 := by
    intro i
    have hprod : (∏ j : Fin m, (qs i - qs j) ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp [p, hprod]
  have hp_neg : ¬ (∀ t : ℝ, 0 ≤ p t) := by
    intro hall
    have hpos : 0 < ∏ i : Fin m, (x₀ - qs i) ^ 2 := by
      refine Finset.prod_pos fun i _ => ?_
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hx₀ i).symm)
    have hle := hall x₀
    simp only [p] at hle
    linarith
  exact ⟨⟨g₁, fun i => by simp [g₁, hx₀ i], hnot_an, hnot_deriv⟩, ⟨p, hp_zero, hp_neg⟩⟩

/-! ## 6. Domain-Matched Witnesses for New Bridge Propagation Rules -/

/-- **Domain-matched witness for computable `Nat` / `ZMod` / finite-state AR white-box checkers**:
certifies concrete inputs passing `checkNatArithGuard`, `checkNatFoldedSampleRatio`,
`checkRelabelRowAgreement`, `checkRelabelRealizable`, `checkFoldedRealizable`, and
`checkFiniteStateAR`. -/
theorem witness_bridgeProp_extended_whitebox :
    checkNatArithGuard ⟨5, 3, 2, 5⟩ = true ∧
    checkNatFoldedSampleRatio ⟨5, 3, 1⟩ = true ∧
    checkRelabelRowAgreement 5 (Equiv.refl (ZMod 5)) (Equiv.refl (ZMod 5)) 1 = true ∧
    checkRelabelRealizable 2 1 (fun _ => ((0, 0), 0)) = true ∧
    checkFoldedRealizable 3 2 1 (fun _ => ((0, 0), 0)) = true ∧
    checkFiniteStateAR 1 1 () (fun _ _ => ()) (fun _ _ => 0) = true := by
  have h1 : checkNatArithGuard ⟨5, 3, 2, 5⟩ = true := by decide
  have h2 : checkNatFoldedSampleRatio ⟨5, 3, 1⟩ = true := by decide
  have h3 : checkRelabelRowAgreement 5 (Equiv.refl (ZMod 5)) (Equiv.refl (ZMod 5)) 1 = true := by
    decide
  have h4 : checkRelabelRealizable 2 1 (fun _ => ((0, 0), 0)) = true := by
    unfold checkRelabelRealizable
    rw [decide_eq_true_eq]
    exact ⟨Equiv.refl (ZMod 2), fun t => by simp⟩
  have h5 : checkFoldedRealizable 3 2 1 (fun _ => ((0, 0), 0)) = true := by
    unfold checkFoldedRealizable
    rw [decide_eq_true_eq]
    exact ⟨Equiv.refl (ZMod 3), Equiv.refl (ZMod 2), fun t => by simp⟩
  have h6 : checkFiniteStateAR 1 1 () (fun _ _ => ()) (fun _ _ => 0) = true := by
    unfold checkFiniteStateAR execCausalRecurrentPred
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨le_rfl, fun _ vals q _ => Subsingleton.elim _ _⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## 7. Layer-6 Bridge Assumption-Minimality Countermodels -/

/-- **Drop `2 ≤ p` from `nseq_relabel_blr_fails`**: at `p = 1`, `ZMod 1` is a singleton, so
`linearityCheck (relabelTarget (Equiv.swap 0 1)) ((0, 0), (0, 0))` holds trivially. -/
theorem cm_relabel_blr_fails_drop_ge2 :
    ∃ (p : ℕ), ¬ (2 ≤ p) ∧
      OpenTheory.Bridge.linearityCheck
        (Assumptions.Instances.RelabelledModularAddition.relabelTarget (p := p) (Equiv.swap 0 1))
        ((0, 0), (0, 0)) := by
  let p : ℕ := 1
  have hlt : ¬ (2 ≤ p) := by omega
  refine ⟨p, hlt, ?_⟩
  unfold OpenTheory.Bridge.linearityCheck
  exact Subsingleton.elim _ _

/-- **Drop `q < p` from `nseq_folded_groupLawTester_rejects`**: at `p = 3, q = 3`,
`foldedModAdd 3 3 (a, b) = a + b` is left-cancellative, refuting the left-cancellation failure
conjunct of `groupLawTester_rejects_foldedModAdd`. -/
theorem cm_folded_groupLawTester_rejects_drop_q_lt_p :
    ∃ (p qMod : ℕ) (_ : NeZero p) (_ : NeZero qMod),
      ¬ (qMod < p) ∧
      ¬ (∃ (a b₁ b₂ : ZMod p), b₁ ≠ b₂ ∧
          Assumptions.Instances.FoldedModularAddition.foldedModAdd p qMod (a, b₁) =
            Assumptions.Instances.FoldedModularAddition.foldedModAdd p qMod (a, b₂)) := by
  refine ⟨3, 3, inferInstance, inferInstance, by omega, ?_⟩
  rintro ⟨a, b₁, b₂, hne, heq⟩
  have hcast : ∀ s : ZMod 3,
      Assumptions.Instances.FoldedModularAddition.foldMod 3 3 s = s := by
    intro s
    unfold Assumptions.Instances.FoldedModularAddition.foldMod
    exact ZMod.natCast_zmod_val s
  unfold Assumptions.Instances.FoldedModularAddition.foldedModAdd at heq
  rw [hcast, hcast] at heq
  exact hne (add_left_cancel heq)

/-- **Drop `checkNatCostBudget c B = true` from `native_bridgeProp_wb_costVector`**:
with `c.params = 1 > 0 = B.params`, `checkNatCostBudget c B = false` and `¬ (c.toCostVector ≤ B.toCostVector)`. -/
theorem cm_bridgeProp_wb_costVector_drop_chk :
    ∃ (c B : NatCostBudget),
      checkNatCostBudget c B ≠ true ∧ ¬ (c.toCostVector ≤ B.toCostVector) := by
  let c : NatCostBudget := { params := 1, flops := 0, memory := 0, latency := 0, queries := 0 }
  let B : NatCostBudget := { params := 0, flops := 0, memory := 0, latency := 0, queries := 0 }
  refine ⟨c, B, by decide, ?_⟩
  intro hle
  have h1 : (1 : ℝ≥0∞) ≤ (0 : ℝ≥0∞) := by simpa [c, B, NatCostBudget.toCostVector] using hle.1
  norm_num at h1

/-- **Drop `checkRatTrajectoryBall p u rad = true` from `native_bridgeProp_wb_trajectoryBall`**:
with `p = 1, u = ![2], rad = 1`, `‖u‖ = 2 > 1`, so `u ∉ trajectoryBall 1 1`. -/
theorem cm_bridgeProp_wb_trajectoryBall_drop_chk :
    ∃ (u : Fin 1 → ℚ) (rad : ℚ),
      checkRatTrajectoryBall 1 u rad ≠ true ∧
      (WithLp.toLp 2 (fun i : Fin 1 => (u i : ℝ)) : Parameters 1) ∉
        TrajectoryGeneralization.trajectoryBall 1 (rad : ℝ) := by
  let u : Fin 1 → ℚ := fun _ => 2
  refine ⟨u, 1, ?_, ?_⟩
  · simp [checkRatTrajectoryBall, u]
  · intro hmem
    rw [TrajectoryGeneralization.mem_trajectoryBall, EuclideanSpace.norm_eq] at hmem
    simp only [Fin.sum_univ_one, u, Rat.cast_ofNat, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmem
    have hsq : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
    rw [hsq] at hmem
    norm_num at hmem

/-- **Drop `checkRatAnisotropicCurvature p S S_max = true` from `native_bridgeProp_wb_precond`**:
with `p = 1, S = ![0], S_max = 1`, `¬ (∀ i : Fin 1, 0 < (S i : ℝ))`. -/
theorem cm_bridgeProp_wb_precond_drop_chk :
    ∃ (S : Fin 1 → ℚ) (S_max : ℚ),
      checkRatAnisotropicCurvature 1 S S_max ≠ true ∧
      ¬ (0 < (S_max : ℝ) ∧ (∀ i : Fin 1, 0 < (S i : ℝ)) ∧ (∀ i : Fin 1, (S i : ℝ) ≤ (S_max : ℝ))) := by
  let S : Fin 1 → ℚ := fun _ => 0
  refine ⟨S, 1, ?_, ?_⟩
  · simp [checkRatAnisotropicCurvature, S]
  · intro h
    have h0 := h.2.1 0
    simp [S] at h0

/-- **Drop `decide (Fintype.card Θ ≤ K) = true` from `native_bridgeProp_wb_finiteClass`**:
for `Θ = Bool` (`card = 2`) and `K = 1`, `¬ (Fintype.card Bool ≤ 1)`. -/
theorem cm_bridgeProp_wb_finiteClass_drop_chk :
    ∃ (K : ℕ), decide (Fintype.card Bool ≤ K) ≠ true ∧
      ¬ (Fintype.card Bool ≤ K ∧ Finite Bool ∧ Countable Bool) := by
  refine ⟨1, ?_, ?_⟩
  · intro h
    have hle : Fintype.card Bool ≤ 1 := of_decide_eq_true h
    norm_num [Fintype.card_bool] at hle
  · intro h
    have hle : Fintype.card Bool ≤ 1 := h.1
    norm_num [Fintype.card_bool] at hle

/-- **Drop `decide (∀ p : O × Y, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1) = true` from
`native_bridge_bounded01_finite_whitebox`**: with `O = Unit, Y = Unit, loss _ _ = 2`,
`¬ Objective.Bounded01 loss`. -/
theorem cm_bridge_bounded01_finite_whitebox_drop_chk :
    ∃ (loss : Unit → Unit → ℝ)
      (_ : (o : Unit) → (y : Unit) → Decidable (0 ≤ loss o y ∧ loss o y ≤ 1)),
      decide (∀ p : Unit × Unit, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1) ≠ true ∧
      ¬ Objective.Bounded01 loss := by
  let dec : (o : Unit) → (y : Unit) → Decidable (0 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 1) :=
    fun _ _ => isFalse (by norm_num)
  refine ⟨fun _ _ => (2 : ℝ), dec, ?_, ?_⟩
  · intro h
    have hall := (@of_decide_eq_true _
      (@Fintype.decidableForallFintype _ _ (fun a => dec a.1 a.2) _) h) ((), ())
    norm_num at hall
  · intro hb
    have hle := (hb () ()).2
    norm_num at hle

end

end OpenTheory.Bridge.Generative.BridgePropagation
