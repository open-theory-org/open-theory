import Objects.Setup
import Objects.Metrics
import Objects.Architecture.Sequence
import Objects.Architecture.Properties
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Assumptions.Joint
import Foundations.Probability.Wasserstein
import Foundations.Probability.TotalVariation
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Problems.BridgeContract
import Theorems.Optimization.MLPContractive
import Theorems.Optimization.PreconditionedDescent
import Theorems.Generalization.MLPFixedDesign
import Theorems.Generalization.TrajectoryGeneralization
import Theorems.Generalization.TrainedRidge
import Theorems.Generalization.ExpandedAssumptions
import Theorems.Representation.ContinuousFeatureLearning
import Theorems.Approximation.SequenceArchSeparation
import Theorems.Bridge.Basic
import Theorems.Bridge.WhiteBox
import Theorems.Bridge.Tester
import Theorems.Bridge.Testers.Invariance
import Theorems.Bridge.Impossibility
import Mathlib.Analysis.Analytic.Basic

/-! # Systematic Quantitative Bridge Lattice Propagation (`Theorems/Bridge/Propagation.lean`)

Layer 5 (`Theorems.Bridge.Propagation`) upgrades legacy `Bridge/Generative/BridgePropagation.lean`
directly onto the Stage 2/3/4 spine (`Objects.Architecture.{CostVector,RecurrentArch,HasBreakpoints}`,
`Assumptions.{World.Sampling,Joint,Learner.Objective}`, `Foundations.Probability.{TotalVariation,
Wasserstein}`, `Problems.{AccessModel,WhiteBoxCert,LocalToGlobalCert,BlackBoxTesterCert,
UntestableCert,IsUntestableAt,CoupledEmpiricalBridgeContract,TheoremFamily,Dominates}`, and
`Theorems.Bridge.{Basic,WhiteBox,Tester,Testers.Invariance,Impossibility}`) with zero legacy imports:

1. **Computable White-Box Checkers & `Problems.WhiteBoxCert` Propagation (§1)**:
   - 7-coordinate `NatCostBudget` embedding into canonical `Objects.Architecture.CostVector`
     (separating total vs active params & FLOPs, plus `ActiveLeTotal`),
   - `NatArithSpec`, `checkRatMLPContractive` on `SmoothTwoLayerMLP` + `MLPContractive.nonlinearRate`,
   - `checkRatTrajectoryBall` on `TrajectoryGeneralization.trajectoryBall`,
   - `checkRatAnisotropicCurvature` on `PreconditionedDescent` sharpness preconditions,
   - `checkFiniteStateAR` on canonical `Objects.Architecture.RecurrentArch` +
     `SequenceArchSeparation.causalRecurrentPred`, and finite-class cardinality checks,
   - all packaged as typed `Problems.WhiteBoxCert` inhabitants plus functorial `WhiteBoxCert.weaken`.
2. **Black-Box Testability & Coupled Multi-Axis Propagation (§2)**:
   - lattice superset inheritance on `LocalToGlobal`, `Problems.LocalToGlobalCert`, and
     `Problems.BlackBoxTesterCert` (`T₁ ⊆ T₂`),
   - cyclic-shift / finite-group invariance query testability via `Testers.Invariance`,
   - coupled white-box + black-box + training product-space contract inhabiting
     `Problems.CoupledEmpiricalBridgeContract` with zero added statistical failure probability.
3. **Lattice-Level `Problems.UntestableCert` Across the 6-Element `AccessModel` Poset (§3–§5)**:
   - Bernoulli heavy-tail contamination engine (`heavyTailReal`, `bernoulliContamMeasure`,
     `bernoulli_contamination_tvDist_le`, `bernoulli_contamination_twoSample_tvDist_le`) via
     `Foundations.Probability.TotalVariation.{tvDist_pi_huber_le, tvDist_prod_left_le}`,
   - typed `Problems.UntestableCert` & `Problems.IsUntestableAt` inhabitants across all 5
     non-white-box access models (`adaptive → queries → {samples, fixedDesign}` and
     `twoSamples → samples`) with downward propagation via `Problems.untestable_of_le`:
     `klDiv` finiteness, `wasserstein1` finiteness, Bahadur–Savage integrability,
     `Sampling.IsotropicNoise`, `ContinuousFeatureLearning.IsIsotropicPop`,
     `TrainedRidge.boundedSet` support, `Assumptions.Joint.PureDPKernel`, a.e.-non-invariant
     properties, fixed-design off-support properties, non-adaptive & **adaptive** `Filter.atTop`
     prefix properties, `∀ t : ℕ` trajectory properties, `HasBreakpoints`, `AnalyticOnNhd`,
     ODE `HasDerivAt`, and global `∀ t, 0 ≤ f t` envelopes,
   - plus single-dataset composite-mixture undetectability against `Sampling.IID` subfamilies,
     `Sampling.GuardedContaminated`, `ExpandedAssumptions.BlockIndependent`, and deterministic
     `Sampling.WithoutReplacement`.
4. **Domain-Matched Non-Vacuity Witnesses, Drop-One Countermodels, `TheoremFamily`s & `Dominates`
   (§6–§7)**:
   concrete witnesses, drop-one minimality refutations, `Problems.TheoremFamily` exports, and
   kernel-checked `Problems.Dominates` edges along both white-box budgets and the `AccessModel`
   simulation poset.
-/

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Probability OpenTheory.Foundations.Probability
open OpenTheory.Objects OpenTheory.Objects.Metrics
open OpenTheory.Objects.Architecture OpenTheory.Objects.Architecture.Properties
open OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Joint
open OpenTheory.Assumptions.Learner OpenTheory.Problems
open OpenTheory.Theorems.Optimization OpenTheory.Theorems.Generalization
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Representation OpenTheory.Theorems.Approximation
open OpenTheory.Theorems.Bridge OpenTheory.Theorems.Bridge.WhiteBox
open OpenTheory.Theorems.Bridge.Testers.Invariance OpenTheory.Theorems.Bridge.Impossibility
open scoped ENNReal NNReal

namespace OpenTheory.Theorems.Bridge.Propagation

/-! ## Section 1: Computable White-Box Checkers & `Problems.WhiteBoxCert` Propagation -/

/-- Computable natural-number 7-axis resource vector (`NatCostBudget`), embedding directly into
canonical `Objects.Architecture.CostVector` over `ℝ≥0∞` without `Classical.choice`. -/
structure NatCostBudget where
  params : ℕ
  activeParams : ℕ := params
  totalFlops : ℕ
  activeFlops : ℕ := totalFlops
  memory : ℕ
  latency : ℕ
  queries : ℕ
  deriving DecidableEq, Repr

/-- Exact embedding of a finite natural-number 7-axis resource count into `CostVector`. -/
def NatCostBudget.toCostVector (c : NatCostBudget) : CostVector where
  params := c.params
  activeParams := c.activeParams
  totalFlops := c.totalFlops
  activeFlops := c.activeFlops
  memory := c.memory
  latency := c.latency
  queries := c.queries

/-- Executable `Bool` checker for 7-axis natural-number resource budgets (`NatCostBudget`). -/
def checkNatCostBudget (c B : NatCostBudget) : Bool :=
  decide (c.params ≤ B.params) && decide (c.activeParams ≤ B.activeParams) &&
  decide (c.totalFlops ≤ B.totalFlops) && decide (c.activeFlops ≤ B.activeFlops) &&
  decide (c.memory ≤ B.memory) && decide (c.latency ≤ B.latency) &&
  decide (c.queries ≤ B.queries)

/-- Executable `Bool` checker certifying `CostVector.ActiveLeTotal` on `NatCostBudget`. -/
def checkNatCostActiveLeTotal (c : NatCostBudget) : Bool :=
  decide (c.activeParams ≤ c.params) && decide (c.activeFlops ≤ c.totalFlops)

/-- Natural-number arithmetic specification for pure `ℕ` order, primality, divisibility, and
nonzero white-box checks (computable, zero `Classical.choice`). -/
structure NatArithSpec where
  pMod : ℕ
  qMod : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

/-- Semantic guard satisfied by a `NatArithSpec`. -/
def NatArithSpec.Satisfied (spec : NatArithSpec) : Prop :=
  NeZero spec.pMod ∧ Nat.Prime spec.pMod ∧ ¬ spec.qMod ∣ spec.pMod ∧
    spec.lo ≤ spec.hi ∧ spec.qMod < spec.pMod

/-- Executable `Bool` checker for pure natural-number order, primality, divisibility, and
nonzero constraints (`ℕ` arithmetic, zero `Classical.choice`). -/
def checkNatArithGuard (spec : NatArithSpec) : Bool :=
  decide (spec.pMod ≠ 0) && decide (Nat.Prime spec.pMod) && decide (¬ spec.qMod ∣ spec.pMod) &&
    decide (spec.lo ≤ spec.hi) && decide (spec.qMod < spec.pMod)

/-- Executable `Bool` checker for rational `SmoothTwoLayerMLP` contractive hyperparameters and
readout weight bounds (`ℚ` arithmetic, zero `Classical.choice`). -/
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

/-- **Functorial weakening on `Problems.WhiteBoxCert`**: any pointwise implication `P a → Q a`
transports a `WhiteBoxCert P` directly into a `WhiteBoxCert Q` with the exact same checker. -/
def whiteBoxCert_weaken {α : Type*} {P Q : α → Prop}
    (cert : WhiteBoxCert P) (himp : ∀ a, P a → Q a) : WhiteBoxCert Q where
  check := cert.check
  sound := fun a h => himp a (cert.sound a h)

/-- **Executable white-box 7-axis `CostVector` budget check**: `checkNatCostBudget` runs purely in
computable `ℕ` arithmetic and certifies all seven `ℝ≥0∞` coordinates of
`c.toCostVector ≤ B.toCostVector`. -/
theorem bridge_whitebox_nat_costVector_budget (c B : NatCostBudget)
    (hchk : checkNatCostBudget c B = true) :
    c.toCostVector ≤ B.toCostVector := by
  unfold checkNatCostBudget at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨Nat.cast_le.mpr h1, Nat.cast_le.mpr h2, Nat.cast_le.mpr h3, Nat.cast_le.mpr h4,
    Nat.cast_le.mpr h5, Nat.cast_le.mpr h6, Nat.cast_le.mpr h7⟩

/-- **Executable white-box `CostVector.ActiveLeTotal` check**. -/
theorem bridge_whitebox_nat_costVector_activeLeTotal (c : NatCostBudget)
    (hchk : checkNatCostActiveLeTotal c = true) :
    c.toCostVector.ActiveLeTotal := by
  unfold checkNatCostActiveLeTotal at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact ⟨Nat.cast_le.mpr hchk.1, Nat.cast_le.mpr hchk.2⟩

/-- **White-box compositional 7-axis `CostVector` additivity**: if two component models satisfy
white-box resource budgets `c₁ ≤ B₁` and `c₂ ≤ B₂`, then `c₁ + c₂ ≤ B₁ + B₂`. -/
theorem bridge_whitebox_costVector_add {c₁ c₂ B₁ B₂ : CostVector}
    (h₁ : c₁ ≤ B₁) (h₂ : c₂ ≤ B₂) : c₁ + c₂ ≤ B₁ + B₂ :=
  ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2.1 h₂.2.1, add_le_add h₁.2.2.1 h₂.2.2.1,
   add_le_add h₁.2.2.2.1 h₂.2.2.2.1, add_le_add h₁.2.2.2.2.1 h₂.2.2.2.2.1,
   add_le_add h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1, add_le_add h₁.2.2.2.2.2.2 h₂.2.2.2.2.2.2⟩

/-- **Executable white-box pure-`ℕ` arithmetic guard certification**: `checkNatArithGuard` runs
purely in computable `ℕ` arithmetic and certifies `spec.Satisfied`. -/
theorem bridge_whitebox_nat_arith_decidable (spec : NatArithSpec)
    (hchk : checkNatArithGuard spec = true) :
    spec.Satisfied := by
  unfold checkNatArithGuard at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hp0, hprime⟩, hndvd⟩, hab⟩, hqp⟩
  exact ⟨⟨hp0⟩, hprime, hndvd, hab, hqp⟩

/-- **`Problems.WhiteBoxCert`** for 7-axis natural-number `CostVector` budgets. -/
def natCostBudgetWhiteBoxCert (B : NatCostBudget) :
    WhiteBoxCert (fun c : NatCostBudget => c.toCostVector ≤ B.toCostVector) where
  check := fun c => checkNatCostBudget c B
  sound := fun c h => bridge_whitebox_nat_costVector_budget c B h

/-- **`Problems.WhiteBoxCert`** for `CostVector.ActiveLeTotal` on `NatCostBudget`. -/
def natCostActiveLeTotalWhiteBoxCert :
    WhiteBoxCert (fun c : NatCostBudget => c.toCostVector.ActiveLeTotal) where
  check := checkNatCostActiveLeTotal
  sound := fun c h => bridge_whitebox_nat_costVector_activeLeTotal c h

/-- **`Problems.WhiteBoxCert`** for pure natural-number arithmetic guards (`NatArithSpec`). -/
def natArithGuardWhiteBoxCert :
    WhiteBoxCert (fun spec : NatArithSpec => spec.Satisfied) where
  check := checkNatArithGuard
  sound := fun spec h => bridge_whitebox_nat_arith_decidable spec h

noncomputable section

/-- Semantic contract certified by `checkRatMLPContractive`: positive step/decay, horizon-free
contraction rate `MLPContractive.nonlinearRate < 1`, and readout weight envelope `|W₂ 0 i| ≤ A`. -/
def MLPContractiveCertified {d m : ℕ} (n : ℕ) (net : SmoothTwoLayerMLP d m)
    (η lam A L E : ℝ) : Prop :=
  0 < η ∧ 0 < lam ∧
    MLPContractive.nonlinearRate m n η lam A L E < 1 ∧
    (∀ i : Fin m, |net.W₂ 0 i| ≤ A)

/-- **Executable white-box `SmoothTwoLayerMLP` contractive-hyperparameter check**:
`checkRatMLPContractive` runs purely in computable `ℚ` arithmetic and certifies
`MLPContractiveCertified` (including `MLPContractive.nonlinearRate < 1`). -/
theorem bridge_whitebox_rat_twoLayerNet_hyperparams {d m n : ℕ}
    (net : SmoothTwoLayerMLP d m) (η lam A L E : ℚ) (w2 : Fin m → ℚ)
    (hw2 : ∀ i : Fin m, net.W₂ 0 i = (w2 i : ℝ))
    (hchk : checkRatMLPContractive m n η lam A L E w2 = true) :
    MLPContractiveCertified n net (η : ℝ) (lam : ℝ) (A : ℝ) (L : ℝ) (E : ℝ) := by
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
  have hsqrt_m : (m : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ 2 := by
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
      (m : ℝ) * Real.sqrt (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) ≤
        ((m : ℝ) ^ 2) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) := by
    have hfac : 0 ≤ (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsqrt_m hfac
    linarith
  have hlt_lam :
      (m : ℝ) * Real.sqrt (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) < (lam : ℝ) :=
    lt_of_le_of_lt hterm_le hdom
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  have hEsq : Real.sqrt (E : ℝ) * Real.sqrt (E : ℝ) = (E : ℝ) := Real.mul_self_sqrt hE
  have hrate_eq : MLPContractive.nonlinearRate m n (η : ℝ) (lam : ℝ) (A : ℝ) (L : ℝ) (E : ℝ) =
      |1 - (η : ℝ) * (lam : ℝ)| +
        (η : ℝ) * (m : ℝ) * Real.sqrt (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) := by
    unfold MLPContractive.nonlinearRate
    congr 1
    calc ((η : ℝ) * ((n : ℝ))⁻¹) *
            (Real.sqrt (n : ℝ) * (Real.sqrt (m : ℝ) * (A : ℝ) * (L : ℝ) * Real.sqrt (E : ℝ))) *
            (Real.sqrt (n : ℝ) * ((m : ℝ) * (A : ℝ) * (L : ℝ) * Real.sqrt (E : ℝ)))
        = (η : ℝ) * (((n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) *
            (m : ℝ) * Real.sqrt (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 *
            (Real.sqrt (E : ℝ) * Real.sqrt (E : ℝ)) := by ring
      _ = (η : ℝ) * (((n : ℝ))⁻¹ * (n : ℝ)) *
            (m : ℝ) * Real.sqrt (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) := by
            rw [hnsq, hEsq]
      _ = (η : ℝ) * (m : ℝ) * Real.sqrt (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) := by
            rw [inv_mul_cancel₀ (ne_of_gt hn0)]; ring
  have hrate :
      MLPContractive.nonlinearRate m n (η : ℝ) (lam : ℝ) (A : ℝ) (L : ℝ) (E : ℝ) < 1 := by
    rw [hrate_eq, abs_of_nonneg (by linarith)]
    nlinarith
  refine ⟨hη, hlam, hrate, fun i => ?_⟩
  rw [hw2 i]
  exact_mod_cast hwbq i

/-- **Executable white-box trajectory-ball containment check**: `checkRatTrajectoryBall` runs
purely in computable `ℚ` arithmetic and certifies membership in
`TrajectoryGeneralization.trajectoryBall`. -/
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
implies `Finite Θ` and `Countable Θ` (purely computable `Nat.decLe`). -/
theorem bridge_whitebox_finite_class_card {Θ : Type*} [Fintype Θ] (K : ℕ)
    (hchk : decide (Fintype.card Θ ≤ K) = true) :
    Fintype.card Θ ≤ K ∧ Finite Θ ∧ Countable Θ :=
  ⟨of_decide_eq_true hchk, inferInstance, inferInstance⟩

/-- **Executable white-box finite-state associative-recall check on canonical `RecurrentArch`**:
`checkFiniteStateAR` runs purely in computable finite arithmetic and certifies that
`m : Objects.Architecture.RecurrentArch (Fin K) S (Fin K)` solves every
`AssociativeRecallPrompt K M` with `M ≤ K`. -/
theorem bridge_whitebox_finiteState_ar {K M : ℕ} {S : Type*}
    (m : RecurrentArch (Fin K) S (Fin K))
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
  unfold SequenceArchSeparation.causalRecurrentPred RecurrentArch.evalAfter RecurrentArch.runState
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

/-- **`Problems.WhiteBoxCert`** for rational contractive `SmoothTwoLayerMLP` hyperparameters. -/
def ratMLPContractiveWhiteBoxCert {d m : ℕ} (n : ℕ) (net : SmoothTwoLayerMLP d m)
    (w2 : Fin m → ℚ) (hw2 : ∀ i : Fin m, net.W₂ 0 i = (w2 i : ℝ)) :
    WhiteBoxCert (fun h : ℚ × ℚ × ℚ × ℚ × ℚ =>
      MLPContractiveCertified n net (h.1 : ℝ) (h.2.1 : ℝ) (h.2.2.1 : ℝ) (h.2.2.2.1 : ℝ)
        (h.2.2.2.2 : ℝ)) where
  check := fun h => checkRatMLPContractive m n h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 w2
  sound := fun h hchk =>
    bridge_whitebox_rat_twoLayerNet_hyperparams net h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 w2
      hw2 hchk

/-- **`Problems.WhiteBoxCert`** for rational trajectory-ball containment. -/
def ratTrajectoryBallWhiteBoxCert (p : ℕ) :
    WhiteBoxCert (fun x : (Fin p → ℚ) × ℚ =>
      (WithLp.toLp 2 (fun i : Fin p => (x.1 i : ℝ)) : Parameters p) ∈
        TrajectoryGeneralization.trajectoryBall p (x.2 : ℝ)) where
  check := fun x => checkRatTrajectoryBall p x.1 x.2
  sound := fun x h => bridge_whitebox_rat_trajectoryBall x.1 x.2 h

/-- **`Problems.WhiteBoxCert`** for rational anisotropic sharpness positivity and domination
(`PreconditionedDescent`). -/
def ratAnisotropicCurvatureWhiteBoxCert (p : ℕ) :
    WhiteBoxCert (fun x : (Fin p → ℚ) × ℚ =>
      0 < (x.2 : ℝ) ∧ (∀ i : Fin p, 0 < (x.1 i : ℝ)) ∧
        (∀ i : Fin p, (x.1 i : ℝ) ≤ (x.2 : ℝ))) where
  check := fun x => checkRatAnisotropicCurvature p x.1 x.2
  sound := fun x h => bridge_whitebox_rat_preconditioned_curvature x.1 x.2 h

/-- **`Problems.WhiteBoxCert`** for finite hypothesis class cardinality `Fintype.card Θ ≤ K`. -/
def finiteClassCardWhiteBoxCert (Θ : Type*) [Fintype Θ] :
    WhiteBoxCert (fun K : ℕ => Fintype.card Θ ≤ K ∧ Finite Θ ∧ Countable Θ) where
  check := fun K => decide (Fintype.card Θ ≤ K)
  sound := fun K h => bridge_whitebox_finite_class_card (Θ := Θ) K h

/-- **`Problems.WhiteBoxCert`** for finite-state causal `RecurrentArch` Associative Recall. -/
def finiteStateARWhiteBoxCert (K M : ℕ) (S : Type*) :
    WhiteBoxCert (fun m : RecurrentArch (Fin K) S (Fin K) =>
      M ≤ K ∧ ∀ p : SequenceArchSeparation.AssociativeRecallPrompt K M,
        SequenceArchSeparation.causalRecurrentPred m
          (SequenceArchSeparation.arPromptSeq p.toUniqueQuery) =
          SequenceArchSeparation.arTarget p.toUniqueQuery) where
  check := fun m => checkFiniteStateAR K M m.init m.step m.readout
  sound := fun m h => bridge_whitebox_finiteState_ar m h

/-! ## Section 2: Black-Box Testability & Coupled Multi-Axis Propagation -/

/-- **Lattice inheritance of `LocalToGlobal` property testers**: if a local check satisfies
`LocalToGlobal P Q check T₁ c` for a stronger target class `T₁ ⊆ T₂`, it automatically satisfies
`LocalToGlobal P Q check T₂ c` for every weaker target class `T₂`. -/
theorem bridge_testable_superset_inherit {X Y 𝒬 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒬]
    {P : Measure X} {Q : Measure 𝒬} {check : (X → Y) → 𝒬 → Prop}
    {T₁ T₂ : Set (X → Y)} {c : ℝ≥0∞}
    (hsub : T₁ ⊆ T₂) (hL : LocalToGlobal P Q check T₁ c) :
    LocalToGlobal P Q check T₂ c :=
  hL.mono_set hsub

/-- **Typed `Problems.LocalToGlobalCert` superset inheritance**: whenever `T₁ ⊆ T₂` and every
target in `T₂` passes `check` with zero violation rate, any `LocalToGlobal` bound for `T₁`
directly inhabits `Problems.LocalToGlobalCert` for `T₂`. -/
def localToGlobalCert_superset_inherit {X Y 𝒬 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒬]
    {P : Measure X} {Q : Measure 𝒬} [IsFiniteMeasure Q]
    {check : (X → Y) → 𝒬 → Prop} {T₁ T₂ : Set (X → Y)} {c : ℝ≥0∞}
    (hsub : T₁ ⊆ T₂) (hL : LocalToGlobal P Q check T₁ c)
    (hcomp₂ : ∀ f ∈ T₂, rej Q check f = 0) :
    LocalToGlobalCert (X → Y) T₂ (fun ε => {f | distToSet P f T₂ ≤ ε}) :=
  (hL.mono_set hsub).toLocalToGlobalCert hcomp₂

/-- **Typed `Problems.BlackBoxTesterCert` superset inheritance (`AccessModel.queries`)**: lifts a
local-check tester from `T₁` to any superset `T₂ ⊇ T₁` where `check` remains complete. -/
def blackBoxTesterCert_superset_inherit {X Y 𝒬 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒬]
    {P : Measure X} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (X → Y) → 𝒬 → Prop} {T₁ T₂ : Set (X → Y)} {c : ℝ≥0∞}
    (hsub : T₁ ⊆ T₂) (hL : LocalToGlobal P Q check T₁ c)
    (hmeas : ∀ f : X → Y, MeasurableSet {q | ¬ check f q})
    (hcomp₂ : ∀ f ∈ T₂, rej Q check f = 0)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (X → Y) (Fin m₀ → 𝒬 × Bool) T₂
      (fun ε => {f | distToSet P f T₂ ≤ ε}) :=
  localCheckTesterCert (hL.mono_set hsub) hmeas hcomp₂ m₀ τ₀ hτ₀

/-- **Black-box query testability of group-invariant / cyclic-shift-invariant targets**:
direct grounding onto `Theorems.Bridge.Testers.Invariance.locate_invariance`, certifying that any
finite-group invariant target class (including cyclic shifts `G = Multiplicative (ZMod d)` for CNNs)
is query-testable with `LocalToGlobal` constant `1` and Hoeffding tail `exp (-2 m t²)`. -/
theorem bridge_testable_cyclic_shift_invariance {X Y G : Type*}
    [Group G] [Fintype G] [MulAction G X]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableConstSMul G X] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Measure X) [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
    {f : X → Y} (hf : Measurable f) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    StatLean.StatisticalLearning.sampleLaw (queryLaw (G := G) P) m
        {qs | Accepts (invarianceCheck fun (g : G) (x : X) => g • x) f τ qs ∧
          ENNReal.ofReal (τ + t) < distToSet P f (invariantSet G)} ≤
      ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * t ^ 2)) :=
  locate_invariance (G := G) (τ := τ) P hf ht m

/-- **`Problems.CoupledEmpiricalBridgeContract` for White-Box + Black-Box + Training Composition**:
combining a deterministic `WhiteBoxCert` (`ε = 0, δ = 0`) with independent localization (`μ_loc`)
and training (`μ_train`) failure events on `μ_loc.prod μ_train` yields coupled failure probability
at most `δ_loc + δ_train` — white-box certification contributes ZERO statistical error. -/
def whiteBoxPlusBlackBox_coupledContract
    {α Ω_loc Ω_train : Type*} [MeasurableSpace Ω_loc] [MeasurableSpace Ω_train]
    (μ_loc : Measure Ω_loc) (μ_train : Measure Ω_train)
    [IsProbabilityMeasure μ_loc] [IsProbabilityMeasure μ_train]
    {WB : α → Prop} (wbCert : WhiteBoxCert WB) (a : α)
    (Bad_loc : Set Ω_loc) (Bad_train : Set Ω_train) (Bad_e2e : Set (Ω_loc × Ω_train))
    (δ_loc δ_train : ℝ≥0∞)
    (hloc : μ_loc Bad_loc ≤ δ_loc) (htrain : μ_train Bad_train ≤ δ_train)
    (hcov : WB a → Bad_e2e ⊆ (Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :
    CoupledEmpiricalBridgeContract Ω_loc Ω_train where
  μ₁ := μ_loc
  μ₂ := μ_train
  prob₁ := inferInstance
  prob₂ := inferInstance
  accept₁ := Set.univ
  accept₂ := Set.univ
  bad₁ := Bad_loc
  bad₂ := Bad_train
  jointBad := Bad_e2e
  δ₁ := δ_loc
  δ₂ := δ_train
  residual := wbCert.check a = true
  residual_labels := ["whitebox-deterministic-check-passed", "independent-localization-and-training"]
  bound₁ := fun _ => hloc
  bound₂ := fun _ => htrain
  joint_subset := fun hchk => fun _ hp => hcov (wbCert.sound a hchk) hp.2

/-- **White-box + Black-box + Training coupled end-to-end bound** (direct corollary of
`CoupledEmpiricalBridgeContract.joint_failure_le` on `whiteBoxPlusBlackBox_coupledContract`). -/
theorem bridge_whitebox_plus_blackbox_coupled
    {α Ω_loc Ω_train : Type*} [MeasurableSpace Ω_loc] [MeasurableSpace Ω_train]
    {μ_loc : Measure Ω_loc} {μ_train : Measure Ω_train}
    [IsProbabilityMeasure μ_loc] [IsProbabilityMeasure μ_train]
    {WB : α → Prop} (wbCert : WhiteBoxCert WB) {a : α} (hchk : wbCert.check a = true)
    {Bad_loc : Set Ω_loc} {Bad_train : Set Ω_train} {Bad_e2e : Set (Ω_loc × Ω_train)}
    {δ_loc δ_train : ℝ≥0∞}
    (hloc : μ_loc Bad_loc ≤ δ_loc) (htrain : μ_train Bad_train ≤ δ_train)
    (hcov : WB a → Bad_e2e ⊆ (Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :
    (μ_loc.prod μ_train) Bad_e2e ≤ δ_loc + δ_train := by
  let c := whiteBoxPlusBlackBox_coupledContract μ_loc μ_train wbCert a
    Bad_loc Bad_train Bad_e2e δ_loc δ_train hloc htrain hcov
  have hset : Bad_e2e = (c.accept₁ ×ˢ c.accept₂) ∩ c.jointBad := by
    ext p; simp [c, whiteBoxPlusBlackBox_coupledContract]
  rw [hset]
  exact c.joint_failure_le hchk

/-! ## Section 3: Heavy-Tail Bernoulli Contamination Engine & `Problems.UntestableCert` Across `AccessModel` -/

/-- Auxiliary product-of-Diracs lemma: `Measure.pi (fun i => dirac (x i)) = dirac x`. -/
private lemma pi_dirac_eq {Z : Type*} [MeasurableSpace Z] {n : ℕ} (x : Fin n → Z) :
    Measure.pi (fun i : Fin n => Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq (μ := fun i : Fin n => Measure.dirac (x i)) fun s hs => ?_
  rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs)]
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Measure.dirac_apply' (x i) (hs i), Set.indicator_of_mem (hx i (Set.mem_univ i)),
      Pi.one_apply]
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
`∑' k, (1 / 2)^(k + 1) • dirac (2^(k + 1))`, with infinite first and second moments. -/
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

instance isProbabilityMeasure_heavyTailReal : IsProbabilityMeasure heavyTailReal := by
  constructor
  rw [heavyTailReal, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact tsum_inv_two_pow_succ

theorem lintegral_abs_heavyTailReal_eq_top :
    (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂heavyTailReal) = ⊤ := by
  rw [heavyTailReal, lintegral_sum_measure]
  have hterm : ∀ k : ℕ,
      (∫⁻ x : ℝ, ENNReal.ofReal |x|
        ∂(((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ (k + 1)))) = 1 := by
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

/-- Bernoulli `η`-contaminated probability measure `(1 - η) • dirac z₀ + η • ν`. -/
def bernoulliContamMeasure {Z : Type*} [MeasurableSpace Z]
    (z₀ : Z) (ν : Measure Z) (η : ℝ) : Measure Z :=
  ENNReal.ofReal (1 - η) • Measure.dirac z₀ + ENNReal.ofReal η • ν

/-- Standard contamination rate `η(n, γ) = min (1 / 2) (γ / (n + 1))` guaranteeing `n * η ≤ γ`. -/
def contamRate (n : ℕ) (γ : ℝ) : ℝ :=
  min (1 / 2) (γ / ((n : ℝ) + 1))

theorem isProbabilityMeasure_bernoulliContamMeasure {Z : Type*} [MeasurableSpace Z]
    (z₀ : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsProbabilityMeasure (bernoulliContamMeasure z₀ ν η) := by
  constructor
  simp only [bernoulliContamMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hη0]
  norm_num

/-- **Single-sample TV indistinguishability of Bernoulli contamination** (directly via
`Foundations.Probability.TotalVariation.tvDist_pi_huber_le`):
`tvDist (sampleLaw (dirac z₀) n) (sampleLaw (bernoulliContamMeasure z₀ ν η) n) ≤ ofReal (n * η)`. -/
theorem bernoulli_contamination_tvDist_le {Z : Type*} [MeasurableSpace Z]
    (z₀ : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (n : ℕ) :
    Metrics.tvDist
        (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n)
        (StatLean.StatisticalLearning.sampleLaw (bernoulliContamMeasure z₀ ν η) n) ≤
      ENNReal.ofReal ((n : ℝ) * η) := by
  have hε : ENNReal.ofReal η ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hη1
  have hmix : bernoulliContamMeasure z₀ ν η =
      (1 - ENNReal.ofReal η) • Measure.dirac z₀ + ENNReal.ofReal η • ν := by
    unfold bernoulliContamMeasure
    rw [ENNReal.ofReal_sub 1 hη0, ENNReal.ofReal_one]
  rw [hmix]
  have htv := tvDist_pi_huber_le (Measure.dirac z₀) ν hε n
  calc Metrics.tvDist
        (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n)
        (StatLean.StatisticalLearning.sampleLaw
          ((1 - ENNReal.ofReal η) • Measure.dirac z₀ + ENNReal.ofReal η • ν) n)
      ≤ (n : ℝ≥0∞) * ENNReal.ofReal η := htv
    _ = ENNReal.ofReal ((n : ℝ) * η) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- **Two-sample TV indistinguishability of Bernoulli contamination** (directly via
`tvDist_prod_left_le` + `bernoulli_contamination_tvDist_le`). -/
theorem bernoulli_contamination_twoSample_tvDist_le {Z : Type*} [MeasurableSpace Z]
    (z₀ : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (n : ℕ) :
    Metrics.tvDist
        ((StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n).prod
          (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n))
        ((StatLean.StatisticalLearning.sampleLaw (bernoulliContamMeasure z₀ ν η) n).prod
          (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n)) ≤
      ENNReal.ofReal ((n : ℝ) * η) := by
  have : IsProbabilityMeasure (bernoulliContamMeasure z₀ ν η) :=
    isProbabilityMeasure_bernoulliContamMeasure z₀ ν hη0 hη1
  exact (tvDist_prod_left_le
    (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n)
    (StatLean.StatisticalLearning.sampleLaw (bernoulliContamMeasure z₀ ν η) n)
    (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n)).trans
    (bernoulli_contamination_tvDist_le z₀ ν hη0 hη1 n)

/-- **Single-sample TV indistinguishability of Bernoulli contamination at rate `contamRate n γ`**:
directly bounds `Metrics.tvDist` by `ENNReal.ofReal γ` for every `γ > 0`. -/
theorem bernoulli_contamination_tvDist_le_gamma {Z : Type*} [MeasurableSpace Z]
    (z₀ : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Metrics.tvDist
        (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n)
        (StatLean.StatisticalLearning.sampleLaw (bernoulliContamMeasure z₀ ν (contamRate n γ)) n) ≤
      ENNReal.ofReal γ := by
  have hη0 : 0 < contamRate n γ := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hη1 : contamRate n γ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hmul : (n : ℝ) * contamRate n γ ≤ γ := by
    have hle : contamRate n γ ≤ γ / ((n : ℝ) + 1) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * contamRate n γ
        ≤ (n : ℝ) * (γ / ((n : ℝ) + 1)) := by gcongr
      _ ≤ ((n : ℝ) + 1) * (γ / ((n : ℝ) + 1)) := by gcongr; linarith
      _ = γ := mul_div_cancel₀ γ hpos.ne'
  exact (bernoulli_contamination_tvDist_le z₀ ν hη0.le hη1 n).trans (ENNReal.ofReal_le_ofReal hmul)

/-- **Two-sample TV indistinguishability of Bernoulli contamination at rate `contamRate n γ`**:
directly bounds paired two-sample `Metrics.tvDist` by `ENNReal.ofReal γ` for every `γ > 0`. -/
theorem bernoulli_contamination_twoSample_tvDist_le_gamma {Z : Type*} [MeasurableSpace Z]
    (z₀ : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Metrics.tvDist
        ((StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n).prod
          (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n))
        ((StatLean.StatisticalLearning.sampleLaw (bernoulliContamMeasure z₀ ν (contamRate n γ)) n).prod
          (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n)) ≤
      ENNReal.ofReal γ := by
  have hη0 : 0 < contamRate n γ := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hη1 : contamRate n γ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hmul : (n : ℝ) * contamRate n γ ≤ γ := by
    have hle : contamRate n γ ≤ γ / ((n : ℝ) + 1) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * contamRate n γ
        ≤ (n : ℝ) * (γ / ((n : ℝ) + 1)) := by gcongr
      _ ≤ ((n : ℝ) + 1) * (γ / ((n : ℝ) + 1)) := by gcongr; linarith
      _ = γ := mul_div_cancel₀ γ hpos.ne'
  exact (bernoulli_contamination_twoSample_tvDist_le z₀ ν hη0.le hη1 n).trans
    (ENNReal.ofReal_le_ofReal hmul)

/-- **Bernoulli `η`-contamination single-sample test power bound**: for any probability measure
`ν`, point `z₀`, and `η ∈ (0, 1)`, any `[0, 1]`-valued test `φ` with level `α` on `dirac z₀` has
rejection probability at most `α + ofReal (n * η)` on `bernoulliContamMeasure z₀ ν η`. -/
theorem bernoulli_contamination_power_le
    {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (z₀ : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (n : ℕ)
    {φ : (Fin n → Z) → ℝ≥0∞} (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n) ≤ α) :
    IsProbabilityMeasure (bernoulliContamMeasure z₀ ν η) ∧
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw (bernoulliContamMeasure z₀ ν η) n) ≤
        α + ENNReal.ofReal ((n : ℝ) * η) := by
  have hprob : IsProbabilityMeasure (bernoulliContamMeasure z₀ ν η) :=
    isProbabilityMeasure_bernoulliContamMeasure z₀ ν hη0.le hη1.le
  refine ⟨hprob, ?_⟩
  let c₀ : Fin n → Z := fun _ => z₀
  have hS0 : StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n = Measure.dirac c₀ :=
    pi_dirac_eq c₀
  have hφ0 : φ c₀ ≤ α := by
    rw [hS0] at hLevel
    calc φ c₀ = ∫⁻ d, φ d ∂Measure.dirac c₀ := (lintegral_dirac c₀ φ).symm
      _ ≤ α := hLevel
  have hmeas_sing : MeasurableSet ({c₀} : Set (Fin n → Z)) := measurableSet_singleton c₀
  let S₁ := StatLean.StatisticalLearning.sampleLaw (bernoulliContamMeasure z₀ ν η) n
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
      ext d; simp [c₀, funext_iff]
    rw [heq_pi]
    unfold S₁ StatLean.StatisticalLearning.sampleLaw
    rw [Measure.pi_pi, ENNReal.ofReal_pow (by linarith)]
    calc ENNReal.ofReal (1 - η) ^ n = ∏ _i : Fin n, ENNReal.ofReal (1 - η) := by simp
      _ ≤ ∏ _i : Fin n, (bernoulliContamMeasure z₀ ν η) {z₀} := by
        refine Finset.prod_le_prod fun _ _ => ?_
        simp only [bernoulliContamMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton z₀),
          Set.indicator_of_mem (Set.mem_singleton z₀), Pi.one_apply, mul_one]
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

/-- **Bernoulli `η`-contamination two-sample test power bound**. -/
theorem bernoulli_contamination_twoSample_power_le
    {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (z₀ : Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (n : ℕ)
    {φ : (Fin n → Z) × (Fin n → Z) → ℝ≥0∞} (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : (∫⁻ p, φ p ∂((StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n).prod
      (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n))) ≤ α) :
    IsProbabilityMeasure (bernoulliContamMeasure z₀ ν η) ∧
      (∫⁻ p, φ p ∂((StatLean.StatisticalLearning.sampleLaw (bernoulliContamMeasure z₀ ν η) n).prod
        (StatLean.StatisticalLearning.sampleLaw (Measure.dirac z₀) n))) ≤
        α + ENNReal.ofReal ((n : ℝ) * η) := by
  have hprob : IsProbabilityMeasure (bernoulliContamMeasure z₀ ν η) :=
    isProbabilityMeasure_bernoulliContamMeasure z₀ ν hη0.le hη1.le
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

/-! ### 3A. Typed `Problems.UntestableCert` Across `twoSamples` and `samples` (Heavy-Tail & Divergence) -/

/-- **1. `Problems.UntestableCert` at `AccessModel.twoSamples` for finite KL divergence
(`klDiv ρ ρ' ≠ ⊤`)**, with arbitrary TV slack `γ > 0`. -/
def klDivFinite_untestableCert_twoSamples (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    UntestableCert (Measure Bool × Measure Bool)
      ((Fin n → Bool) × (Fin n → Bool))
      {p | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
        InformationTheory.klDiv p.1 p.2 ≠ ⊤} where
  access := .twoSamples
  obsLaw := fun p =>
    (StatLean.StatisticalLearning.sampleLaw p.1 n).prod
      (StatLean.StatisticalLearning.sampleLaw p.2 n)
  witnessIn := (Measure.dirac false, Measure.dirac false)
  witnessOut := (bernoulliContamMeasure false (Measure.dirac true) (contamRate n γ),
    Measure.dirac false)
  mem_in := ⟨inferInstance, inferInstance, by simp⟩
  not_mem_out := fun hmem => by
    have hη0 : 0 < contamRate n γ := lt_min (by norm_num) (div_pos hγ (by positivity))
    have hnotac : ¬ (bernoulliContamMeasure false (Measure.dirac true) (contamRate n γ) ≪
        Measure.dirac false) := by
      intro hac
      have h0 : Measure.dirac false ({true} : Set Bool) = 0 := by simp
      have h1 : bernoulliContamMeasure false (Measure.dirac true) (contamRate n γ)
          ({true} : Set Bool) = 0 := hac h0
      simp only [bernoulliContamMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton true)] at h1
      have hpos : ENNReal.ofReal (contamRate n γ) ≠ 0 := (ENNReal.ofReal_pos.mpr hη0).ne'
      simp [hpos] at h1
    exact hmem.2.2 (InformationTheory.klDiv_of_not_ac hnotac)
  tv_slack := ENNReal.ofReal γ
  indistinguishable :=
    bernoulli_contamination_twoSample_tvDist_le_gamma false (Measure.dirac true) n hγ

theorem klDivFinite_isUntestable_twoSamples (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsUntestableAt .twoSamples
      {p : Measure Bool × Measure Bool | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
        InformationTheory.klDiv p.1 p.2 ≠ ⊤}
      (ENNReal.ofReal γ) :=
  ⟨(Fin n → Bool) × (Fin n → Bool), inferInstance,
    klDivFinite_untestableCert_twoSamples n hγ, le_rfl, le_rfl⟩

/-- Downward propagation `twoSamples → samples` via `Problems.untestable_of_le`. -/
theorem klDivFinite_isUntestable_samples (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsUntestableAt .samples
      {p : Measure Bool × Measure Bool | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
        InformationTheory.klDiv p.1 p.2 ≠ ⊤}
      (ENNReal.ofReal γ) :=
  untestable_of_le samples_le_twoSamples (klDivFinite_isUntestable_twoSamples n hγ)

private lemma wasserstein1_heavyTailContam_eq_top {η : ℝ} (hη0 : 0 < η) :
    Metrics.wasserstein1 (bernoulliContamMeasure (0 : ℝ) heavyTailReal η)
      (Measure.dirac (0 : ℝ)) = ⊤ := by
  unfold Metrics.wasserstein1 Probability.wasserstein1
  rw [eq_top_iff]
  refine le_iInf₂ fun γc hγc => ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂γc, p.2 = 0 := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | ¬ p.2 = 0} = Prod.snd ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
    rw [hset, ← Measure.map_apply measurable_snd (measurableSet_singleton (0 : ℝ)).compl, hγc.2]
    simp
  have hEq : (∫⁻ p, edist p.1 p.2 ∂γc) = ∫⁻ p, edist p.1 (0 : ℝ) ∂γc :=
    lintegral_congr_ae (hae.mono fun p hp => by dsimp only; rw [hp])
  rw [hEq]
  have hmap : (∫⁻ x : ℝ, edist x (0 : ℝ) ∂bernoulliContamMeasure (0 : ℝ) heavyTailReal η) =
      ∫⁻ p, edist p.1 (0 : ℝ) ∂γc := by
    rw [← hγc.1]
    exact lintegral_map (continuous_id.edist continuous_const).measurable measurable_fst
  rw [← hmap]
  have hge : ENNReal.ofReal η * (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂heavyTailReal) ≤
      ∫⁻ x : ℝ, edist x (0 : ℝ) ∂bernoulliContamMeasure (0 : ℝ) heavyTailReal η := by
    simp only [bernoulliContamMeasure, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    refine le_trans ?_ le_add_self
    refine mul_le_mul_right (lintegral_mono fun x => ?_) _
    rw [edist_dist, Real.dist_eq, sub_zero]
  rw [lintegral_abs_heavyTailReal_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hη0).ne'] at hge
  exact hge

/-- **2. `Problems.UntestableCert` at `AccessModel.twoSamples` for finite Wasserstein-1 distance
(`wasserstein1 ρ ρ' ≠ ⊤`)**, with arbitrary TV slack `γ > 0`. -/
def wasserstein1Finite_untestableCert_twoSamples (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    UntestableCert (Measure ℝ × Measure ℝ)
      ((Fin n → ℝ) × (Fin n → ℝ))
      {p | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
        Metrics.wasserstein1 p.1 p.2 ≠ ⊤} where
  access := .twoSamples
  obsLaw := fun p =>
    (StatLean.StatisticalLearning.sampleLaw p.1 n).prod
      (StatLean.StatisticalLearning.sampleLaw p.2 n)
  witnessIn := (Measure.dirac (0 : ℝ), Measure.dirac (0 : ℝ))
  witnessOut := (bernoulliContamMeasure (0 : ℝ) heavyTailReal (contamRate n γ),
    Measure.dirac (0 : ℝ))
  mem_in := ⟨inferInstance, inferInstance, by simp⟩
  not_mem_out := fun hmem =>
    hmem.2.2 (wasserstein1_heavyTailContam_eq_top (lt_min (by norm_num) (div_pos hγ (by positivity))))
  tv_slack := ENNReal.ofReal γ
  indistinguishable :=
    bernoulli_contamination_twoSample_tvDist_le_gamma (0 : ℝ) heavyTailReal n hγ

theorem wasserstein1Finite_isUntestable_twoSamples (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsUntestableAt .twoSamples
      {p : Measure ℝ × Measure ℝ | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
        Metrics.wasserstein1 p.1 p.2 ≠ ⊤}
      (ENNReal.ofReal γ) :=
  ⟨(Fin n → ℝ) × (Fin n → ℝ), inferInstance,
    wasserstein1Finite_untestableCert_twoSamples n hγ, le_rfl, le_rfl⟩

/-- Downward propagation `twoSamples → samples` via `Problems.untestable_of_le`. -/
theorem wasserstein1Finite_isUntestable_samples (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsUntestableAt .samples
      {p : Measure ℝ × Measure ℝ | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
        Metrics.wasserstein1 p.1 p.2 ≠ ⊤}
      (ENNReal.ofReal γ) :=
  untestable_of_le samples_le_twoSamples (wasserstein1Finite_isUntestable_twoSamples n hγ)

/-- **3. `Problems.UntestableCert` at `AccessModel.samples` for Bahadur–Savage unbounded
integrability (`Integrable id ∧ Integrable (·^2)`)**, with arbitrary TV slack `γ > 0`. -/
def integrableUnbounded_untestableCert_samples (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    UntestableCert (Measure ℝ) (Fin n → ℝ)
      {μ | IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ => x) μ ∧
        Integrable (fun x : ℝ => x ^ 2) μ} where
  access := .samples
  obsLaw := fun μ => StatLean.StatisticalLearning.sampleLaw μ n
  witnessIn := Measure.dirac (0 : ℝ)
  witnessOut := bernoulliContamMeasure (0 : ℝ) heavyTailReal (contamRate n γ)
  mem_in := ⟨inferInstance, integrable_dirac (by simp), integrable_dirac (by simp)⟩
  not_mem_out := fun hmem => by
    have hlt := hmem.2.1.2
    have hη0 : 0 < contamRate n γ := lt_min (by norm_num) (div_pos hγ (by positivity))
    have htop : (∫⁻ x : ℝ, ‖x‖ₑ ∂bernoulliContamMeasure (0 : ℝ) heavyTailReal (contamRate n γ)) =
        ⊤ := by
      rw [eq_top_iff]
      simp only [bernoulliContamMeasure, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      refine le_trans ?_ le_add_self
      have heq : (∫⁻ x : ℝ, ‖x‖ₑ ∂heavyTailReal) =
          ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂heavyTailReal :=
        lintegral_congr fun x => Real.enorm_eq_ofReal_abs x
      rw [heq, lintegral_abs_heavyTailReal_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hη0).ne']
    rw [HasFiniteIntegral, htop] at hlt
    exact lt_irrefl ⊤ hlt
  tv_slack := ENNReal.ofReal γ
  indistinguishable :=
    bernoulli_contamination_tvDist_le_gamma (0 : ℝ) heavyTailReal n hγ

theorem integrableUnbounded_isUntestable_samples (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsUntestableAt .samples
      {μ : Measure ℝ | IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ => x) μ ∧
        Integrable (fun x : ℝ => x ^ 2) μ}
      (ENNReal.ofReal γ) :=
  ⟨Fin n → ℝ, inferInstance, integrableUnbounded_untestableCert_samples n hγ, le_rfl, le_rfl⟩

/-- Coordinate-0 embedding `ℝ → Parameters d` used for `IsotropicNoise` untestability. -/
private def coord0ParamEmb (d : ℕ) (x : ℝ) : Parameters d :=
  WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then x else 0)

private lemma continuous_coord0ParamEmb (d : ℕ) : Continuous (coord0ParamEmb d) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  rw [continuous_pi_iff]
  intro i
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]; exact continuous_id
  · simp only [hi, ↓reduceIte]; exact continuous_const

/-- **4. `Problems.UntestableCert` at `AccessModel.samples` for
`Assumptions.World.Sampling.IsotropicNoise μ 0` (`0 < d`)** (and every `σ`, via `integrable_id`
destruction under `heavyTailReal` along coordinate `0`). -/
def isotropicNoise_untestableCert_samples {d : ℕ} (hd : 0 < d) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    UntestableCert (Measure (Parameters d)) (Fin n → Parameters d)
      {μ | IsProbabilityMeasure μ ∧ ∃ σ : ℝ, Sampling.IsotropicNoise μ σ} where
  access := .samples
  obsLaw := fun μ => StatLean.StatisticalLearning.sampleLaw μ n
  witnessIn := Measure.dirac (0 : Parameters d)
  witnessOut := bernoulliContamMeasure (0 : Parameters d)
    (heavyTailReal.map (coord0ParamEmb d)) (contamRate n γ)
  mem_in := ⟨inferInstance, 0,
    { integrable_id := integrable_dirac (by simp)
      mean_zero := by simp
      second := fun u v => integrable_dirac (by simp)
      covar := fun u v => by simp }⟩
  not_mem_out := fun hmem => by
    obtain ⟨_, σ, hln⟩ := hmem
    have hlt := hln.integrable_id.2
    have hη0 : 0 < contamRate n γ := lt_min (by norm_num) (div_pos hγ (by positivity))
    have htop : (∫⁻ z : Parameters d, ‖z‖ₑ
        ∂bernoulliContamMeasure (0 : Parameters d) (heavyTailReal.map (coord0ParamEmb d))
          (contamRate n γ)) = ⊤ := by
      rw [eq_top_iff]
      simp only [bernoulliContamMeasure, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      refine le_trans ?_ le_add_self
      have hmap : (∫⁻ z : Parameters d, ‖z‖ₑ ∂heavyTailReal.map (coord0ParamEmb d)) =
          ∫⁻ x : ℝ, ‖coord0ParamEmb d x‖ₑ ∂heavyTailReal :=
        lintegral_map continuous_enorm.measurable (continuous_coord0ParamEmb d).measurable
      rw [hmap]
      have hge : (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂heavyTailReal) ≤
          ∫⁻ x : ℝ, ‖coord0ParamEmb d x‖ₑ ∂heavyTailReal := by
        refine lintegral_mono fun x => ?_
        have hcoord : ‖(coord0ParamEmb d x).ofLp ⟨0, hd⟩‖ ≤ ‖coord0ParamEmb d x‖ :=
          PiLp.norm_apply_le (coord0ParamEmb d x) ⟨0, hd⟩
        have hval : (coord0ParamEmb d x).ofLp ⟨0, hd⟩ = x := by simp [coord0ParamEmb]
        rw [hval, Real.norm_eq_abs] at hcoord
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hcoord
      have hνtop : (∫⁻ x : ℝ, ‖coord0ParamEmb d x‖ₑ ∂heavyTailReal) = ⊤ :=
        eq_top_iff.mpr (lintegral_abs_heavyTailReal_eq_top ▸ hge)
      rw [hνtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hη0).ne']
    rw [HasFiniteIntegral, htop] at hlt
    exact lt_irrefl ⊤ hlt
  tv_slack := ENNReal.ofReal γ
  indistinguishable := by
    have : IsProbabilityMeasure (heavyTailReal.map (coord0ParamEmb d)) :=
      (Measure.isProbabilityMeasure_map_iff (continuous_coord0ParamEmb d).measurable.aemeasurable).mpr
        isProbabilityMeasure_heavyTailReal
    exact bernoulli_contamination_tvDist_le_gamma (0 : Parameters d)
      (heavyTailReal.map (coord0ParamEmb d)) n hγ

theorem isotropicNoise_isUntestable_samples {d : ℕ} (hd : 0 < d) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsUntestableAt .samples
      {μ : Measure (Parameters d) | IsProbabilityMeasure μ ∧ ∃ σ : ℝ, Sampling.IsotropicNoise μ σ}
      (ENNReal.ofReal γ) :=
  ⟨Fin n → Parameters d, inferInstance, isotropicNoise_untestableCert_samples hd n hγ, le_rfl, le_rfl⟩

/-- Coordinate-0 embedding `ℝ → Fin d → ℝ` used for `IsIsotropicPop` untestability. -/
private def coord0VecEmb (d : ℕ) (x : ℝ) (i : Fin d) : ℝ :=
  if i.val = 0 then x else 0

private lemma measurable_coord0VecEmb (d : ℕ) : Measurable (coord0VecEmb d) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i.val = 0
  · simp only [coord0VecEmb, hi, ↓reduceIte]; exact measurable_id
  · simp only [coord0VecEmb, hi, ↓reduceIte]; exact measurable_const

/-- **5. `Problems.UntestableCert` at `AccessModel.samples` for
`ContinuousFeatureLearning.IsIsotropicPop` (`0 < d`)**: contaminating `symmIsotropicCube d`
with `heavyTailReal` along coordinate `0` destroys second-moment integrability while moving
`n`-sample TV distance by at most `γ`! -/
def isotropicPop_untestableCert_samples {d : ℕ} (hd : 0 < d) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    UntestableCert (Measure (Fin d → ℝ)) (Fin n → Fin d → ℝ)
      {P | IsProbabilityMeasure P ∧ ContinuousFeatureLearning.IsIsotropicPop P} where
  access := .samples
  obsLaw := fun P => StatLean.StatisticalLearning.sampleLaw P n
  witnessIn := ContinuousFeatureLearning.symmIsotropicCube d
  witnessOut := (1 - ENNReal.ofReal (contamRate n γ)) •
      ContinuousFeatureLearning.symmIsotropicCube d +
    ENNReal.ofReal (contamRate n γ) • (heavyTailReal.map (coord0VecEmb d))
  mem_in := ⟨ContinuousFeatureLearning.isProbabilityMeasure_symmIsotropicCube d,
    ContinuousFeatureLearning.symmIsotropicCube_isIsotropicPop d⟩
  not_mem_out := fun hmem => by
    let idx0 : Fin d := ⟨0, hd⟩
    have hlt := (hmem.2.1 idx0).2
    have hη0 : 0 < contamRate n γ := lt_min (by norm_num) (div_pos hγ (by positivity))
    have htop : (∫⁻ x : Fin d → ℝ, ‖x idx0 ^ 2‖ₑ
        ∂((1 - ENNReal.ofReal (contamRate n γ)) • ContinuousFeatureLearning.symmIsotropicCube d +
          ENNReal.ofReal (contamRate n γ) • (heavyTailReal.map (coord0VecEmb d)))) = ⊤ := by
      rw [eq_top_iff]
      simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      refine le_trans ?_ le_add_self
      have hmeas_sq : Measurable (fun x : Fin d → ℝ => ‖x idx0 ^ 2‖ₑ) :=
        (((continuous_apply idx0).pow 2).comp continuous_id).enorm.measurable
      have hmap : (∫⁻ x : Fin d → ℝ, ‖x idx0 ^ 2‖ₑ ∂heavyTailReal.map (coord0VecEmb d)) =
          ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂heavyTailReal := by
        rw [lintegral_map hmeas_sq (measurable_coord0VecEmb d)]
        refine lintegral_congr fun x => ?_
        simp [coord0VecEmb, idx0, Real.enorm_eq_ofReal (sq_nonneg x)]
      rw [hmap, lintegral_sq_heavyTailReal_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hη0).ne']
    rw [HasFiniteIntegral, htop] at hlt
    exact lt_irrefl ⊤ hlt
  tv_slack := ENNReal.ofReal γ
  indistinguishable := by
    have : IsProbabilityMeasure (ContinuousFeatureLearning.symmIsotropicCube d) :=
      ContinuousFeatureLearning.isProbabilityMeasure_symmIsotropicCube d
    have : IsProbabilityMeasure (heavyTailReal.map (coord0VecEmb d)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_coord0VecEmb d).aemeasurable).mpr
        isProbabilityMeasure_heavyTailReal
    have hε : ENNReal.ofReal (contamRate n γ) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by norm_num))
    have hmul : (n : ℝ) * contamRate n γ ≤ γ := by
      have hle : contamRate n γ ≤ γ / ((n : ℝ) + 1) := min_le_right _ _
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc (n : ℝ) * contamRate n γ
          ≤ (n : ℝ) * (γ / ((n : ℝ) + 1)) := by gcongr
        _ ≤ ((n : ℝ) + 1) * (γ / ((n : ℝ) + 1)) := by gcongr; linarith
        _ = γ := mul_div_cancel₀ γ hpos.ne'
    have htv := tvDist_pi_huber_le (ContinuousFeatureLearning.symmIsotropicCube d)
      (heavyTailReal.map (coord0VecEmb d)) hε n
    calc Metrics.tvDist
          (StatLean.StatisticalLearning.sampleLaw (ContinuousFeatureLearning.symmIsotropicCube d) n)
          (StatLean.StatisticalLearning.sampleLaw _ n)
        ≤ (n : ℝ≥0∞) * ENNReal.ofReal (contamRate n γ) := htv
      _ = ENNReal.ofReal ((n : ℝ) * contamRate n γ) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal γ := ENNReal.ofReal_le_ofReal hmul

theorem isotropicPop_isUntestable_samples {d : ℕ} (hd : 0 < d) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsUntestableAt .samples
      {P : Measure (Fin d → ℝ) | IsProbabilityMeasure P ∧ ContinuousFeatureLearning.IsIsotropicPop P}
      (ENNReal.ofReal γ) :=
  ⟨Fin n → Fin d → ℝ, inferInstance, isotropicPop_untestableCert_samples hd n hγ, le_rfl, le_rfl⟩

/-- **6. `Problems.UntestableCert` at `AccessModel.samples` for bounded support
`P (TrainedRidge.boundedSet d B T)ᶜ = 0`** (`0 ≤ B`, `0 ≤ T`), with arbitrary TV slack `γ > 0`. -/
def boundedSetSupport_untestableCert_samples (d : ℕ) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    UntestableCert (Measure (Parameters d × ℝ)) (Fin n → Parameters d × ℝ)
      {P | IsProbabilityMeasure P ∧ P (TrainedRidge.boundedSet d B T)ᶜ = 0} where
  access := .samples
  obsLaw := fun P => StatLean.StatisticalLearning.sampleLaw P n
  witnessIn := Measure.dirac ((0 : Parameters d), (0 : ℝ))
  witnessOut := bernoulliContamMeasure ((0 : Parameters d), (0 : ℝ))
    (Measure.dirac ((0 : Parameters d), |T| + 1)) (contamRate n γ)
  mem_in := ⟨inferInstance, by
    rw [Measure.dirac_apply' _ (TrainedRidge.measurableSet_boundedSet B T).compl]
    have h0 : ((0 : Parameters d), (0 : ℝ)) ∈ TrainedRidge.boundedSet d B T := by
      simp [TrainedRidge.boundedSet, hB, hT]
    simp [h0]⟩
  not_mem_out := fun hmem => by
    have hzero := hmem.2
    have hη0 : 0 < contamRate n γ := lt_min (by norm_num) (div_pos hγ (by positivity))
    have hout : ((0 : Parameters d), |T| + 1) ∈ (TrainedRidge.boundedSet d B T)ᶜ := by
      intro hm
      have hle : |(|T| + 1)| ≤ T := hm.2
      have habs : |(|T| + 1)| = |T| + 1 := abs_of_pos (by positivity)
      have ht : T ≤ |T| := le_abs_self T
      linarith
    have hge : ENNReal.ofReal (contamRate n γ) ≤
        bernoulliContamMeasure ((0 : Parameters d), (0 : ℝ))
          (Measure.dirac ((0 : Parameters d), |T| + 1)) (contamRate n γ)
          (TrainedRidge.boundedSet d B T)ᶜ := by
      simp only [bernoulliContamMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      refine le_trans ?_ le_add_self
      have h1 : (1 : ℝ≥0∞) ≤
          Measure.dirac ((0 : Parameters d), |T| + 1) (TrainedRidge.boundedSet d B T)ᶜ := by
        rw [Measure.dirac_apply' _ (TrainedRidge.measurableSet_boundedSet B T).compl,
          Set.indicator_of_mem hout]
        simp
      calc ENNReal.ofReal (contamRate n γ) = ENNReal.ofReal (contamRate n γ) * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (contamRate n γ) *
            Measure.dirac ((0 : Parameters d), |T| + 1) (TrainedRidge.boundedSet d B T)ᶜ := by gcongr
    rw [hzero] at hge
    exact (ENNReal.ofReal_pos.mpr hη0).ne' (le_antisymm hge (by simp))
  tv_slack := ENNReal.ofReal γ
  indistinguishable :=
    bernoulli_contamination_tvDist_le_gamma ((0 : Parameters d), (0 : ℝ))
      (Measure.dirac ((0 : Parameters d), |T| + 1)) n hγ

theorem boundedSetSupport_isUntestable_samples (d : ℕ) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsUntestableAt .samples
      {P : Measure (Parameters d × ℝ) | IsProbabilityMeasure P ∧
        P (TrainedRidge.boundedSet d B T)ᶜ = 0}
      (ENNReal.ofReal γ) :=
  ⟨Fin n → Parameters d × ℝ, inferInstance,
    boundedSetSupport_untestableCert_samples d hB hT n hγ, le_rfl, le_rfl⟩

/-- Constant Markov kernel `S ↦ dirac false` (trivially `ε_dp`-pure-DP for every `ε_dp ≥ 0`). -/
def constFalseDPKernel (n : ℕ) : Kernel (Fin n → ℝ) Bool :=
  Kernel.const (Fin n → ℝ) (Measure.dirac false)

instance instIsMarkovKernelConstFalseDP (n : ℕ) :
    IsMarkovKernel (constFalseDPKernel n) := by
  unfold constFalseDPKernel
  infer_instance

/-- Point-perturbed Markov kernel sending `S = 0` to `dirac true` and all other `S` to `dirac false`. -/
def pointPerturbedDPKernel (n : ℕ) : Kernel (Fin n → ℝ) Bool where
  toFun := fun S => if S = 0 then Measure.dirac true else Measure.dirac false
  measurable' := by
    have hsing : MeasurableSet ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) := measurableSet_singleton 0
    have heq : (fun S : Fin n → ℝ => if S = 0 then Measure.dirac true else Measure.dirac false) =
        Set.piecewise {(0 : Fin n → ℝ)} (fun _ => Measure.dirac true)
          (fun _ => Measure.dirac false) := by
      funext S; simp [Set.piecewise]
    rw [heq]
    exact Measurable.piecewise hsing measurable_const measurable_const

instance instIsMarkovKernelPointPerturbedDP (n : ℕ) :
    IsMarkovKernel (pointPerturbedDPKernel n) := by
  refine ⟨fun S => ?_⟩
  dsimp [pointPerturbedDPKernel]
  split_ifs <;> infer_instance

/-- **Provable sample-access indistinguishability of `Assumptions.Joint.PureDPKernel` (`1 ≤ n`)**:
`constFalseDPKernel n` is `ε_dp`-pure-DP while `pointPerturbedDPKernel n` violates `PureDPKernel`
for EVERY `ε_dp`, yet the two kernels agree `sampleLaw unitIntervalLebesgue n`-a.e. -/
theorem bridge_untestable_pureDPKernel_point_perturbation
    {n : ℕ} (hn : 1 ≤ n) (ε_dp : ℝ) (hε : 0 ≤ ε_dp) :
    PureDPKernel ReplaceOneNeighbor (constFalseDPKernel n) ε_dp ∧
    ¬ PureDPKernel ReplaceOneNeighbor (pointPerturbedDPKernel n) ε_dp ∧
    (∀ᵐ S ∂StatLean.StatisticalLearning.sampleLaw unitIntervalLebesgue n,
      constFalseDPKernel n S = pointPerturbedDPKernel n S) := by
  have hdp0 : PureDPKernel ReplaceOneNeighbor (constFalseDPKernel n) ε_dp := by
    intro S S' _ E _
    simp only [constFalseDPKernel, Kernel.const_apply]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε_dp) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
    calc Measure.dirac false E = 1 * Measure.dirac false E := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε_dp) * Measure.dirac false E := by gcongr
  have hnot1 : ¬ PureDPKernel ReplaceOneNeighbor (pointPerturbedDPKernel n) ε_dp := by
    intro hdp
    let i₀ : Fin n := ⟨0, by omega⟩
    let S : Fin n → ℝ := 0
    have hS'ne : Function.update S i₀ (1 : ℝ) ≠ 0 := by
      intro h0
      have hval := congrFun h0 i₀
      simp at hval
    have hnbr : ReplaceOneNeighbor S (Function.update S i₀ (1 : ℝ)) := ⟨i₀, 1, rfl⟩
    have hbound := hdp S (Function.update S i₀ (1 : ℝ)) hnbr {true} (measurableSet_singleton true)
    simp only [pointPerturbedDPKernel, Kernel.coe_mk, ↓reduceIte, hS'ne,
      Measure.dirac_apply' _ (measurableSet_singleton true)] at hbound
    simp [S] at hbound
  have hae : ∀ᵐ S ∂StatLean.StatisticalLearning.sampleLaw unitIntervalLebesgue n,
      constFalseDPKernel n S = pointPerturbedDPKernel n S := by
    have hnull : StatLean.StatisticalLearning.sampleLaw unitIntervalLebesgue n
        ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) = 0 := by
      have heq_pi : ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) =
          Set.univ.pi (fun _ : Fin n => ({(0 : ℝ)} : Set ℝ)) := by
        ext S; simp [funext_iff]
      rw [heq_pi]
      unfold StatLean.StatisticalLearning.sampleLaw
      rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) ?_
      simp [unitIntervalLebesgue, Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with S hS
    have hSne : S ≠ 0 := by simpa using hS
    simp [constFalseDPKernel, pointPerturbedDPKernel, hSne]
  exact ⟨hdp0, hnot1, hae⟩

/-- **7. `Problems.UntestableCert` at `AccessModel.samples` (`tv_slack = 0`) for
`Assumptions.Joint.PureDPKernel`** (`1 ≤ n`): observing `(S, θ) ~ sampleLaw P n ⊗ₘ K` has zero TV
distance between `constFalseDPKernel n` (pure-DP) and `pointPerturbedDPKernel n` (not pure-DP). -/
def pureDPKernel_untestableCert_samples {n : ℕ} (hn : 1 ≤ n) (ε_dp : ℝ) (hε : 0 ≤ ε_dp) :
    UntestableCert (Kernel (Fin n → ℝ) Bool) ((Fin n → ℝ) × Bool)
      {K | PureDPKernel ReplaceOneNeighbor K ε_dp} where
  access := .samples
  obsLaw := fun K => (StatLean.StatisticalLearning.sampleLaw unitIntervalLebesgue n) ⊗ₘ K
  witnessIn := constFalseDPKernel n
  witnessOut := pointPerturbedDPKernel n
  mem_in := (bridge_untestable_pureDPKernel_point_perturbation hn ε_dp hε).1
  not_mem_out := (bridge_untestable_pureDPKernel_point_perturbation hn ε_dp hε).2.1
  tv_slack := 0
  indistinguishable := by
    have hae := (bridge_untestable_pureDPKernel_point_perturbation hn ε_dp hε).2.2
    have hEq : (StatLean.StatisticalLearning.sampleLaw unitIntervalLebesgue n) ⊗ₘ
          constFalseDPKernel n =
        (StatLean.StatisticalLearning.sampleLaw unitIntervalLebesgue n) ⊗ₘ
          pointPerturbedDPKernel n :=
      Measure.compProd_congr hae
    rw [hEq, Metrics.tvDist_self]

theorem pureDPKernel_isUntestable_samples {n : ℕ} (hn : 1 ≤ n) (ε_dp : ℝ) (hε : 0 ≤ ε_dp) :
    IsUntestableAt .samples
      {K : Kernel (Fin n → ℝ) Bool | PureDPKernel ReplaceOneNeighbor K ε_dp} 0 :=
  ⟨(Fin n → ℝ) × Bool, inferInstance, pureDPKernel_untestableCert_samples hn ε_dp hε, le_rfl, le_rfl⟩

/-! ### 3B. Generic `P`-a.e.-Non-Invariant & Fixed-Design Off-Support `Problems.UntestableCert` -/

/-- **8. Generic `Problems.UntestableCert` at `AccessModel.twoSamples` (`tv_slack = 0`) for ANY
`P`-a.e.-non-invariant target property `PropF`**: lifts directly to `samples` via
`untestable_of_le samples_le_twoSamples`. -/
def aeNonInvariant_untestableCert_twoSamples
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (refLaw : Measure (X × Y)) (PropF : (X → Y) → Prop) (n : ℕ)
    (f g : X → Y) (hf : Measurable f) (hg : Measurable g)
    (hfg : f =ᵐ[P] g) (hPf : PropF f) (hnotPg : ¬ PropF g) :
    UntestableCert {h : X → Y // Measurable h}
      ((Fin n → X × Y) × (Fin n → X × Y)) {h | PropF h.val} where
  access := .twoSamples
  obsLaw := fun h =>
    (StatLean.StatisticalLearning.sampleLaw (World.mk P (Kernel.deterministic h.val h.property)).dataLaw n).prod
      (StatLean.StatisticalLearning.sampleLaw refLaw n)
  witnessIn := ⟨f, hf⟩
  witnessOut := ⟨g, hg⟩
  mem_in := hPf
  not_mem_out := hnotPg
  tv_slack := 0
  indistinguishable := by
    have hlaw := untestable_of_ae_eq hf hg hfg n
    show Metrics.tvDist
      ((StatLean.StatisticalLearning.sampleLaw (World.mk P (Kernel.deterministic f hf)).dataLaw n).prod
        (StatLean.StatisticalLearning.sampleLaw refLaw n))
      ((StatLean.StatisticalLearning.sampleLaw (World.mk P (Kernel.deterministic g hg)).dataLaw n).prod
        (StatLean.StatisticalLearning.sampleLaw refLaw n)) ≤ 0
    rw [hlaw, Metrics.tvDist_self]

/-- **General sample-access untestability of `P`-a.e.-non-invariant target properties**:
direct power-bound consequence of `Theorems.Bridge.Impossibility.untestable_of_ae_eq`. -/
theorem bridge_untestable_ae_noninvariant_property
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {PropF : (X → Y) → Prop} {n : ℕ}
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    (hfg : f =ᵐ[P] g) (hPf : PropF f) (hnotPg : ¬ PropF g)
    {φ : (Fin n → X × Y) → ℝ≥0∞} {α : ℝ≥0∞}
    (hLevel : ∀ h : X → Y, (hh : Measurable h) → PropF h →
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
        (World.mk P (Kernel.deterministic h hh)).dataLaw n) ≤ α) :
    ¬ PropF g ∧
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
        (World.mk P (Kernel.deterministic g hg)).dataLaw n) ≤ α := by
  refine ⟨hnotPg, ?_⟩
  rw [← untestable_of_ae_eq hf hg hfg n]
  exact hLevel f hf hPf

/-- **9. Generic `Problems.UntestableCert` at `AccessModel.fixedDesign` (`tv_slack = 0`) for ANY
target property differing outside the observed design `Set.range xs`**. -/
def fixedDesignOffSupport_untestableCert
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (xs : Fin n → X) (PropF : (X → Y) → Prop)
    (f g : X → Y) (hf : Measurable f) (hg : Measurable g)
    (heqOn : ∀ i, f (xs i) = g (xs i)) (hPf : PropF f) (hnotPg : ¬ PropF g) :
    UntestableCert {h : X → Y // Measurable h} (Fin n → X × Y) {h | PropF h.val} where
  access := .fixedDesign
  obsLaw := fun h => Sampling.labelled (Kernel.deterministic h.val h.property) xs
  witnessIn := ⟨f, hf⟩
  witnessOut := ⟨g, hg⟩
  mem_in := hPf
  not_mem_out := hnotPg
  tv_slack := 0
  indistinguishable := by
    have hlaw := labelled_eq_of_eqOn hf hg heqOn
    show Metrics.tvDist
      (Sampling.labelled (Kernel.deterministic f hf) xs)
      (Sampling.labelled (Kernel.deterministic g hg) xs) ≤ 0
    rw [hlaw, Metrics.tvDist_self]

/-- **Fixed-design out-of-support untestability**: power-bound form via `labelled_eq_of_eqOn`. -/
theorem bridge_untestable_fixed_design_outside_support
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {xs : Fin n → X} {PropF : (X → Y) → Prop}
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    (heqOn : ∀ i, f (xs i) = g (xs i)) (hPf : PropF f) (hnotPg : ¬ PropF g)
    {φ : (Fin n → X × Y) → ℝ≥0∞} {α : ℝ≥0∞}
    (hLevel : ∀ h : X → Y, (hh : Measurable h) → PropF h →
      (∫⁻ d, φ d ∂Sampling.labelled (Kernel.deterministic h hh) xs) ≤ α) :
    ¬ PropF g ∧
      (∫⁻ d, φ d ∂Sampling.labelled (Kernel.deterministic g hg) xs) ≤ α := by
  refine ⟨hnotPg, ?_⟩
  rw [← labelled_eq_of_eqOn hf hg heqOn]
  exact hLevel f hf hPf

/-! ## Section 4: Composite-Mixture Single-Dataset Untestability (`IID`, `GuardedContaminated`,
`BlockIndependent`, `WithoutReplacement`) -/

/-- **Downward untestability propagation for `Sampling.IID` vs. `Sampling.MixtureOfIID`**:
for ANY subfamily `laws' ⊆ laws` of probability laws, every measurable level-`α` single-dataset
test on `laws` has power at most `α` against every mixture supported on `laws'`. -/
theorem bridge_untestable_iid_subfamily
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {laws' laws : Set (Measure (X × Y))} (hsub : laws' ⊆ laws)
    {M : Measure (Measure (X × Y))} [IsProbabilityMeasure M]
    {S : BatchSampling X Y n}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws' ∧ IsProbabilityMeasure ρ)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → X × Y) → ℝ≥0∞} (hφ : Measurable φ)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ →
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw ρ n) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α :=
  mixtureOfIID_undetectable' (hM.mono fun _ h => ⟨hsub h.1, h.2⟩) hS hφ hLevel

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

/-- Canonical 50/50 mixing measure over the two Dirac probability laws on `Unit × Bool`. -/
def twoDiracMixMeta : Measure (Measure (Unit × Bool)) :=
  ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (Measure.dirac ((), false)) +
    ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (Measure.dirac ((), true))

instance instIsProbabilityMeasureTwoDiracMixMeta : IsProbabilityMeasure twoDiracMixMeta := by
  constructor
  simp [twoDiracMixMeta, ENNReal.inv_two_add_inv_two]

/-- Canonical 50/50 mixture of two Dirac IID dataset laws on `Fin n → Unit × Bool`. -/
def twoDiracMixLaw (n : ℕ) : BatchSampling Unit Bool n :=
  twoDiracMixMeta.bind (fun ρ => StatLean.StatisticalLearning.sampleLaw ρ n)

private lemma twoDiracMixLaw_props (n : ℕ) :
    (∀ᵐ ρ ∂twoDiracMixMeta, ρ ∈ (Set.univ : Set (Measure (Unit × Bool))) ∧
      IsProbabilityMeasure ρ) ∧
    (∀ (E : Set (Fin n → Unit × Bool)), MeasurableSet E →
      twoDiracMixLaw n E =
        (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), false)) n E +
          (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), true)) n E) := by
  let μ₀ : Measure (Unit × Bool) := Measure.dirac ((), false)
  let μ₁ : Measure (Unit × Bool) := Measure.dirac ((), true)
  let P : Set (Measure (Unit × Bool)) := {ρ | IsProbabilityMeasure ρ}
  have hP : MeasurableSet P := by
    simpa only [P, Set.preimage, Set.mem_singleton_iff, ← isProbabilityMeasure_iff] using
      (Measure.measurable_coe (α := Unit × Bool) MeasurableSet.univ) (measurableSet_singleton 1)
  have hM_P : ∀ᵐ ρ ∂twoDiracMixMeta, ρ ∈ P := by
    rw [ae_iff]
    have hset : {ρ : Measure (Unit × Bool) | ¬ ρ ∈ P} = Pᶜ := rfl
    rw [hset]
    simp only [twoDiracMixMeta, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hP.compl]
    have h0 : μ₀ ∉ Pᶜ := fun h => h (inferInstance : IsProbabilityMeasure μ₀)
    have h1 : μ₁ ∉ Pᶜ := fun h => h (inferInstance : IsProbabilityMeasure μ₁)
    simp [μ₀, μ₁, h0, h1]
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
      StatLean.StatisticalLearning.sampleLaw r n) twoDiracMixMeta := by
    rw [← Measure.restrict_eq_self_of_ae_mem hM_P]
    exact aemeasurable_restrict_of_measurable_subtype hP (measurable_sampleLaw n)
  have hae_0 : AEMeasurable (fun r : Measure (Unit × Bool) =>
      StatLean.StatisticalLearning.sampleLaw r n) (Measure.dirac μ₀) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hdir0_P]
    exact aemeasurable_restrict_of_measurable_subtype hP (measurable_sampleLaw n)
  have hae_1 : AEMeasurable (fun r : Measure (Unit × Bool) =>
      StatLean.StatisticalLearning.sampleLaw r n) (Measure.dirac μ₁) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hdir1_P]
    exact aemeasurable_restrict_of_measurable_subtype hP (measurable_sampleLaw n)
  refine ⟨hM_P.mono fun ρ hρ => ⟨Set.mem_univ _, hρ⟩, fun E hE => ?_⟩
  unfold twoDiracMixLaw
  rw [Measure.bind_apply hE hae_M]
  simp only [twoDiracMixMeta, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  have hdir0 : (∫⁻ a, StatLean.StatisticalLearning.sampleLaw a n E ∂Measure.dirac μ₀) =
      StatLean.StatisticalLearning.sampleLaw μ₀ n E :=
    lintegral_dirac_of_aemeasurable μ₀ (f := fun a => StatLean.StatisticalLearning.sampleLaw a n E)
      ((Measure.measurable_coe hE).comp_aemeasurable hae_0)
  have hdir1 : (∫⁻ a, StatLean.StatisticalLearning.sampleLaw a n E ∂Measure.dirac μ₁) =
      StatLean.StatisticalLearning.sampleLaw μ₁ n E :=
    lintegral_dirac_of_aemeasurable μ₁ (f := fun a => StatLean.StatisticalLearning.sampleLaw a n E)
      ((Measure.measurable_coe hE).comp_aemeasurable hae_1)
  rw [hdir0, hdir1]

private lemma twoDiracMix_not_iid {m : ℕ} (hm : 2 ≤ m)
    {ν : Measure (Unit × Bool)} [IsProbabilityMeasure ν]
    {S : Measure (Fin m → Unit × Bool)}
    (hS : ∀ E : Set (Fin m → Unit × Bool), MeasurableSet E →
      S E = (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), false)) m E +
        (2 : ℝ≥0∞)⁻¹ * StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), true)) m E)
    (heq : S = StatLean.StatisticalLearning.sampleLaw ν m) : False := by
  let μ₀ : Measure (Unit × Bool) := Measure.dirac ((), false)
  let μ₁ : Measure (Unit × Bool) := Measure.dirac ((), true)
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let E0 : Set (Fin m → Unit × Bool) :=
    Set.univ.pi (fun j => if j = i0 then {((), false)} else Set.univ)
  let E1 : Set (Fin m → Unit × Bool) :=
    Set.univ.pi (fun j => if j = i1 then {((), true)} else Set.univ)
  let E01 : Set (Fin m → Unit × Bool) :=
    Set.univ.pi (fun j => if j = i0 then {((), false)} else if j = i1 then {((), true)} else Set.univ)
  have hE0_meas : MeasurableSet E0 := MeasurableSet.univ_pi fun j => by split_ifs <;> simp
  have hE1_meas : MeasurableSet E1 := MeasurableSet.univ_pi fun j => by split_ifs <;> simp
  have hE01_meas : MeasurableSet E01 := MeasurableSet.univ_pi fun j => by split_ifs <;> simp
  have hpi_E0 : StatLean.StatisticalLearning.sampleLaw ν m E0 = ν {((), false)} := by
    unfold StatLean.StatisticalLearning.sampleLaw
    rw [Measure.pi_pi, Finset.prod_eq_single i0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hpi_E1 : StatLean.StatisticalLearning.sampleLaw ν m E1 = ν {((), true)} := by
    unfold StatLean.StatisticalLearning.sampleLaw
    rw [Measure.pi_pi, Finset.prod_eq_single i1]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i1) h
  have hpi_E01 : StatLean.StatisticalLearning.sampleLaw ν m E01 =
      ν {((), false)} * ν {((), true)} := by
    unfold StatLean.StatisticalLearning.sampleLaw
    rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]
    congr 1
    rw [Finset.prod_eq_single i1]
    · simp [hi01.symm]
    · intro j hj hj1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
      simp [hj0, hj1]
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩) h
  have hμ0_E0 : StatLean.StatisticalLearning.sampleLaw μ₀ m E0 = 1 := by
    unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun j _ => ?_; split_ifs <;> simp [μ₀]
  have hμ1_E1 : StatLean.StatisticalLearning.sampleLaw μ₁ m E1 = 1 := by
    unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun j _ => ?_; split_ifs <;> simp [μ₁]
  have hμ0_E01 : StatLean.StatisticalLearning.sampleLaw μ₀ m E01 = 0 := by
    unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i1) ?_; simp [hi01.symm, μ₀]
  have hμ1_E01 : StatLean.StatisticalLearning.sampleLaw μ₁ m E01 = 0 := by
    unfold StatLean.StatisticalLearning.sampleLaw; rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_; simp [μ₁]
  have hν0_ne : ν {((), false)} ≠ 0 := by
    rw [← hpi_E0, ← heq, hS E0 hE0_meas, hμ0_E0, mul_one]
    intro h0
    have hinv : (2 : ℝ≥0∞)⁻¹ = 0 := (add_eq_zero.mp h0).1
    norm_num at hinv
  have hν1_ne : ν {((), true)} ≠ 0 := by
    rw [← hpi_E1, ← heq, hS E1 hE1_meas, hμ1_E1, mul_one]
    intro h0
    have hinv : (2 : ℝ≥0∞)⁻¹ = 0 := (add_eq_zero.mp h0).2
    norm_num at hinv
  have hprod_zero : ν {((), false)} * ν {((), true)} = 0 := by
    rw [← hpi_E01, ← heq, hS E01 hE01_meas, hμ0_E01, hμ1_E01]; simp
  rcases mul_eq_zero.mp hprod_zero with h | h
  · exact hν0_ne h
  · exact hν1_ne h

/-- **10. Single-dataset untestability of `Sampling.GuardedContaminated` against
`Sampling.MixtureOfIID` (`2 ≤ n`)**: `twoDiracMixLaw n` is a genuine `MixtureOfIID`, is NEVER
`GuardedContaminated`, yet every level-`α` measurable single-dataset test on IID laws has power
at most `α` against it. -/
theorem bridge_untestable_contaminated_vs_mixture {n : ℕ} (hn : 2 ≤ n) :
    Sampling.MixtureOfIID twoDiracMixMeta (twoDiracMixLaw n) ∧
    (∀ (ρ Q : Measure (Unit × Bool)) (ε : ℝ≥0∞),
      ¬ Sampling.GuardedContaminated ρ Q ε (twoDiracMixLaw n)) ∧
    (∀ (φ : (Fin n → Unit × Bool) → ℝ≥0∞), Measurable φ → ∀ α : ℝ≥0∞,
      (∀ μ : Measure (Unit × Bool), IsProbabilityMeasure μ →
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw μ n) ≤ α) →
      (∫⁻ d, φ d ∂twoDiracMixLaw n) ≤ α) := by
  have hprops := twoDiracMixLaw_props n
  refine ⟨rfl, ?_, ?_⟩
  · intro ρ Q ε hgc
    have : IsProbabilityMeasure ((1 - ε) • ρ + ε • Q) := hgc.isProbabilityMeasure_mixture
    exact twoDiracMix_not_iid hn hprops.2 hgc.contaminated
  · intro φ hφ α hLevel
    exact bridge_untestable_iid_subfamily (Set.Subset.refl _) hprops.1 rfl hφ
      (fun ρ _ hprob => hLevel ρ hprob)

/-- **11. Single-dataset untestability of `ExpandedAssumptions.BlockIndependent` against
`Sampling.MixtureOfIID` (`1 ≤ τ`, `2 ≤ n / τ`)**: `twoDiracMixLaw n` is NEVER
`BlockIndependent ρ τ hτ`, yet every level-`α` measurable single-dataset test on IID laws has
power at most `α` against it. -/
theorem bridge_untestable_blockIndependent_vs_mixture {n τ : ℕ} (hτ : 1 ≤ τ) (hnt : 2 ≤ n / τ) :
    Sampling.MixtureOfIID twoDiracMixMeta (twoDiracMixLaw n) ∧
    (∀ (ρ : Measure (Unit × Bool)), IsProbabilityMeasure ρ →
      ¬ ExpandedAssumptions.BlockIndependent ρ τ hτ (twoDiracMixLaw n)) ∧
    (∀ (φ : (Fin n → Unit × Bool) → ℝ≥0∞), Measurable φ → ∀ α : ℝ≥0∞,
      (∀ μ : Measure (Unit × Bool), IsProbabilityMeasure μ →
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw μ n) ≤ α) →
      (∫⁻ d, φ d ∂twoDiracMixLaw n) ≤ α) := by
  have hprops := twoDiracMixLaw_props n
  refine ⟨rfl, ?_, ?_⟩
  · intro ρ hρ hblk
    have hmap_apply : ∀ E : Set (Fin (n / τ) → Unit × Bool), MeasurableSet E →
        (twoDiracMixLaw n).map (ExpandedAssumptions.blockSubsample n τ hτ) E =
          (2 : ℝ≥0∞)⁻¹ *
            StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), false)) (n / τ) E +
          (2 : ℝ≥0∞)⁻¹ *
            StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), true)) (n / τ) E := by
      intro E hE
      have hmeas_b := ExpandedAssumptions.measurable_blockSubsample (Z := Unit × Bool) n τ hτ
      rw [Measure.map_apply hmeas_b hE, hprops.2 _ (hmeas_b hE)]
      have h0 : StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), false)) n
            (ExpandedAssumptions.blockSubsample n τ hτ ⁻¹' E) =
          StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), false)) (n / τ) E := by
        rw [← Measure.map_apply hmeas_b hE]
        exact congrFun (congrArg DFunLike.coe
          (ExpandedAssumptions.blockIndependent_of_iid
            (ρ := Measure.dirac ((), false)) rfl τ hτ)) E
      have h1 : StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), true)) n
            (ExpandedAssumptions.blockSubsample n τ hτ ⁻¹' E) =
          StatLean.StatisticalLearning.sampleLaw (Measure.dirac ((), true)) (n / τ) E := by
        rw [← Measure.map_apply hmeas_b hE]
        exact congrFun (congrArg DFunLike.coe
          (ExpandedAssumptions.blockIndependent_of_iid
            (ρ := Measure.dirac ((), true)) rfl τ hτ)) E
      rw [h0, h1]
    exact twoDiracMix_not_iid hnt hmap_apply hblk
  · intro φ hφ α hLevel
    exact bridge_untestable_iid_subfamily (Set.Subset.refl _) hprops.1 rfl hφ
      (fun ρ _ hprob => hLevel ρ hprob)

/-- Concrete 50/50 mixture of the two deterministic constant-label `WithoutReplacement` laws on
`Fin n × Bool`. -/
def worDetMixLaw (n : ℕ) : BatchSampling (Fin n) Bool n :=
  let injSet : Set (Fin n → Fin n) := {x : Fin n → Fin n | Function.Injective x}
  let S₀ : Measure (Fin n → Fin n × Bool) :=
    (uniformOn injSet).bind
      (Sampling.labelled (Kernel.deterministic (fun _ : Fin n => false) measurable_const))
  let S₁ : Measure (Fin n → Fin n × Bool) :=
    (uniformOn injSet).bind
      (Sampling.labelled (Kernel.deterministic (fun _ : Fin n => true) measurable_const))
  ((2 : ℝ≥0∞)⁻¹) • S₀ + ((2 : ℝ≥0∞)⁻¹) • S₁

/-- **12. Single-dataset untestability of deterministic `Sampling.WithoutReplacement` (`1 ≤ n`)**:
`worDetMixLaw n` is NEVER `WithoutReplacement (Kernel.deterministic f hf)`, yet every level-`α`
measurable single-dataset test on deterministic `WithoutReplacement` laws has power at most `α`
against it. -/
theorem bridge_untestable_wor_det_vs_mixture {n : ℕ} (hn : 1 ≤ n) :
    (∀ (f : Fin n → Bool) (hf : Measurable f),
      ¬ Sampling.WithoutReplacement (Kernel.deterministic f hf) (worDetMixLaw n)) ∧
    (∀ (φ : (Fin n → Fin n × Bool) → ℝ≥0∞), Measurable φ → ∀ α : ℝ≥0∞,
      (∀ (f : Fin n → Bool) (hf : Measurable f) (S : BatchSampling (Fin n) Bool n),
        Sampling.WithoutReplacement (Kernel.deterministic f hf) S →
        (∫⁻ d, φ d ∂S) ≤ α) →
      (∫⁻ d, φ d ∂worDetMixLaw n) ≤ α) := by
  let injSet : Set (Fin n → Fin n) := {x : Fin n → Fin n | Function.Injective x}
  let S₀ : Measure (Fin n → Fin n × Bool) :=
    (uniformOn injSet).bind
      (Sampling.labelled (Kernel.deterministic (fun _ : Fin n => false) measurable_const))
  let S₁ : Measure (Fin n → Fin n × Bool) :=
    (uniformOn injSet).bind
      (Sampling.labelled (Kernel.deterministic (fun _ : Fin n => true) measurable_const))
  have hlabelled_det : ∀ (f : Fin n → Bool) (hf : Measurable f) (x : Fin n → Fin n),
      Sampling.labelled (Kernel.deterministic f hf) x =
        Measure.dirac (fun i : Fin n => (x i, f (x i))) := by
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
    have hmem : (id : Fin n → Fin n) ∈ injSet ∩ {id} :=
      ⟨Function.injective_id, Set.mem_singleton id⟩
    rw [h] at hmem
    exact hmem
  refine ⟨?_, ?_⟩
  · intro f hf hwor
    let i₀ : Fin n := ⟨0, by omega⟩
    let d_opp : Fin n → Fin n × Bool := fun i => (i, !(f i₀))
    have hE : MeasurableSet ({d_opp} : Set (Fin n → Fin n × Bool)) := measurableSet_singleton d_opp
    have hwor_zero : worDetMixLaw n {d_opp} = 0 := by
      rw [hwor]
      have hmeas_lbl : Measurable (Sampling.labelled (n := n) (Kernel.deterministic f hf)) := by
        intro t _; exact (Set.toFinite _).measurableSet
      rw [Measure.bind_apply hE hmeas_lbl.aemeasurable]
      refine (lintegral_eq_zero_iff (Measurable.comp (Measure.measurable_coe hE) hmeas_lbl)).mpr ?_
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
        (uniformOn injSet).bind
          (Sampling.labelled (Kernel.deterministic (fun _ : Fin n => b) measurable_const))
          {d_opp} ≠ 0 := by
      intro b hb
      have hmeas_lbl : Measurable (Sampling.labelled (n := n)
          (Kernel.deterministic (fun _ : Fin n => b) measurable_const)) := by
        intro t _; exact (Set.toFinite _).measurableSet
      rw [Measure.bind_apply hE hmeas_lbl.aemeasurable]
      have hge : uniformOn injSet {id} ≤
          ∫⁻ x, Sampling.labelled (Kernel.deterministic (fun _ : Fin n => b) measurable_const) x
            {d_opp} ∂uniformOn injSet := by
        calc uniformOn injSet {id}
            = ∫⁻ _ in ({id} : Set (Fin n → Fin n)), (1 : ℝ≥0∞) ∂uniformOn injSet := by simp
          _ ≤ ∫⁻ x in ({id} : Set (Fin n → Fin n)),
                Sampling.labelled (Kernel.deterministic (fun _ : Fin n => b) measurable_const) x
                  {d_opp} ∂uniformOn injSet := by
              refine setLIntegral_mono' (measurableSet_singleton id) fun x hx => ?_
              have hxeq : x = id := Set.mem_singleton_iff.mp hx
              subst hxeq
              rw [hlabelled_det _ measurable_const id, Measure.dirac_apply' _ hE]
              have hd : (fun i : Fin n => (i, b)) = d_opp := by funext i; exact (hb i).symm
              simp [hd]
          _ ≤ ∫⁻ x, Sampling.labelled (Kernel.deterministic (fun _ : Fin n => b) measurable_const) x
                {d_opp} ∂uniformOn injSet :=
              setLIntegral_le_lintegral _ _
      intro h0
      rw [h0] at hge
      exact hunif_id_pos (le_antisymm hge (by simp))
    have hS_pos : worDetMixLaw n {d_opp} ≠ 0 := by
      change (((2 : ℝ≥0∞)⁻¹) • S₀ + ((2 : ℝ≥0∞)⁻¹) • S₁) {d_opp} ≠ 0
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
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
  · intro φ _ α hLevel
    change (∫⁻ d, φ d ∂(((2 : ℝ≥0∞)⁻¹) • S₀ + ((2 : ℝ≥0∞)⁻¹) • S₁)) ≤ α
    simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    calc ((2 : ℝ≥0∞)⁻¹) * (∫⁻ d, φ d ∂S₀) + ((2 : ℝ≥0∞)⁻¹) * (∫⁻ d, φ d ∂S₁)
        ≤ ((2 : ℝ≥0∞)⁻¹) * α + ((2 : ℝ≥0∞)⁻¹) * α :=
          add_le_add (mul_le_mul_right (hLevel _ measurable_const S₀ rfl) _)
            (mul_le_mul_right (hLevel _ measurable_const S₁ rfl) _)
      _ = (((2 : ℝ≥0∞)⁻¹) + ((2 : ℝ≥0∞)⁻¹)) * α := (add_mul _ _ _).symm
      _ = α := by rw [ENNReal.inv_two_add_inv_two, one_mul]

/-! ## Section 5: Query- & Adaptive-Access `Problems.UntestableCert` (`adaptive → queries → {samples, fixedDesign}`) -/

/-- **Adaptive query interaction strategy on `ℕ → ℕ`**: at round `k`, chooses the next query
index in `ℕ` as an arbitrary function of the `k` answers observed in earlier rounds. -/
abbrev AdaptiveNatStrategy := (k : ℕ) → (Fin k → ℕ) → ℕ

/-- Prefix of the first `k` answers collected by an adaptive strategy `strat` against oracle `f`. -/
def adaptiveAnswerPrefix (strat : AdaptiveNatStrategy) (f : ℕ → ℕ) :
    (k : ℕ) → (Fin k → ℕ)
  | 0 => Fin.elim0
  | k + 1 =>
    let prev := adaptiveAnswerPrefix strat f k
    Fin.snoc (α := fun _ => ℕ) prev (f (strat k prev))

/-- Sequence of `m` queries issued by an adaptive strategy `strat` against oracle `f`. -/
def adaptiveQueries {m : ℕ} (strat : AdaptiveNatStrategy) (f : ℕ → ℕ) (i : Fin m) : ℕ :=
  strat i.val (adaptiveAnswerPrefix strat f i.val)

/-- Full `m`-round adaptive query-answer transcript `(adaptiveQueries, adaptiveAnswerPrefix m)`. -/
def adaptiveTranscript {m : ℕ} (strat : AdaptiveNatStrategy) (f : ℕ → ℕ) : Fin m → ℕ × ℕ :=
  fun i => (adaptiveQueries strat f i, adaptiveAnswerPrefix strat f m i)

private lemma adaptiveAnswerPrefix_eq_of_eq_on_queries {m : ℕ}
    (strat : AdaptiveNatStrategy) {f g : ℕ → ℕ}
    (hagree : ∀ i : Fin m, g (adaptiveQueries strat f i) = f (adaptiveQueries strat f i)) :
    ∀ k : ℕ, k ≤ m → adaptiveAnswerPrefix strat g k = adaptiveAnswerPrefix strat f k := by
  intro k
  induction k with
  | zero => intro _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro hkm
    have hk : k < m := Nat.lt_of_succ_le hkm
    have hprev : adaptiveAnswerPrefix strat g k = adaptiveAnswerPrefix strat f k :=
      ih (Nat.le_of_succ_le hkm)
    change Fin.snoc (α := fun _ => ℕ) (adaptiveAnswerPrefix strat g k)
        (g (strat k (adaptiveAnswerPrefix strat g k))) =
      Fin.snoc (α := fun _ => ℕ) (adaptiveAnswerPrefix strat f k)
        (f (strat k (adaptiveAnswerPrefix strat f k)))
    rw [hprev]
    have hq : g (strat k (adaptiveAnswerPrefix strat f k)) =
        f (strat k (adaptiveAnswerPrefix strat f k)) :=
      hagree ⟨k, hk⟩
    rw [hq]

private lemma adaptiveTranscript_eq_of_eq_on_queries {m : ℕ}
    (strat : AdaptiveNatStrategy) {f g : ℕ → ℕ}
    (hagree : ∀ i : Fin m, g (adaptiveQueries strat f i) = f (adaptiveQueries strat f i)) :
    adaptiveTranscript (m := m) strat g = adaptiveTranscript (m := m) strat f := by
  funext i
  unfold adaptiveTranscript adaptiveQueries
  rw [adaptiveAnswerPrefix_eq_of_eq_on_queries strat hagree i.val (Nat.le_of_lt i.isLt),
    adaptiveAnswerPrefix_eq_of_eq_on_queries strat hagree m le_rfl]

/-- **Query-access finite-prefix untestability of `Filter.atTop` asymptotic properties**. -/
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

/-- **13. `Problems.UntestableCert` at `AccessModel.adaptive` (`tv_slack = 0`) for `Filter.atTop`
asymptotic properties**: even an arbitrary adaptive `m`-query strategy `strat` cannot distinguish
`f` (satisfying `∀ᶠ k, P k (f k)`) from an oracle `g` violating `∀ᶠ k, P k (g k)` outside the
finite adaptive query trace of `f`. -/
def adaptiveAtTop_untestableCert_adaptive (m : ℕ) (strat : AdaptiveNatStrategy)
    (P : ℕ → ℕ → Prop) (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y)
    (f : ℕ → ℕ) (hf : ∀ᶠ k : ℕ in Filter.atTop, P k (f k)) :
    UntestableCert (ℕ → ℕ) (Fin m → ℕ × ℕ) {h | ∀ᶠ k : ℕ in Filter.atTop, P k (h k)} :=
  let h := bridge_untestable_query_atTop_prefix (adaptiveQueries (m := m) strat f) P hbad f
  { access := .adaptive
    obsLaw := fun h' => Measure.dirac (adaptiveTranscript (m := m) strat h')
    witnessIn := f
    witnessOut := h.choose
    mem_in := hf
    not_mem_out := h.choose_spec.2
    tv_slack := 0
    indistinguishable := by
      have heq := adaptiveTranscript_eq_of_eq_on_queries (m := m) strat h.choose_spec.1
      show Metrics.tvDist (Measure.dirac (adaptiveTranscript (m := m) strat f))
        (Measure.dirac (adaptiveTranscript (m := m) strat h.choose)) ≤ 0
      rw [heq, Metrics.tvDist_self] }

theorem adaptiveAtTop_isUntestable_adaptive (m : ℕ) (strat : AdaptiveNatStrategy)
    (P : ℕ → ℕ → Prop) (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y)
    (f : ℕ → ℕ) (hf : ∀ᶠ k : ℕ in Filter.atTop, P k (f k)) :
    IsUntestableAt .adaptive {h : ℕ → ℕ | ∀ᶠ k : ℕ in Filter.atTop, P k (h k)} 0 :=
  ⟨Fin m → ℕ × ℕ, inferInstance, adaptiveAtTop_untestableCert_adaptive m strat P hbad f hf,
    le_rfl, le_rfl⟩

/-- Downward propagation `adaptive → queries → {samples, fixedDesign}` via
`Problems.untestable_of_le` across the 6-element `AccessModel` poset! -/
theorem adaptiveAtTop_isUntestable_queries (m : ℕ) (strat : AdaptiveNatStrategy)
    (P : ℕ → ℕ → Prop) (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y)
    (f : ℕ → ℕ) (hf : ∀ᶠ k : ℕ in Filter.atTop, P k (f k)) :
    IsUntestableAt .queries {h : ℕ → ℕ | ∀ᶠ k : ℕ in Filter.atTop, P k (h k)} 0 :=
  untestable_of_le queries_le_adaptive (adaptiveAtTop_isUntestable_adaptive m strat P hbad f hf)

theorem adaptiveAtTop_isUntestable_samples (m : ℕ) (strat : AdaptiveNatStrategy)
    (P : ℕ → ℕ → Prop) (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y)
    (f : ℕ → ℕ) (hf : ∀ᶠ k : ℕ in Filter.atTop, P k (f k)) :
    IsUntestableAt .samples {h : ℕ → ℕ | ∀ᶠ k : ℕ in Filter.atTop, P k (h k)} 0 :=
  untestable_of_le samples_le_queries (adaptiveAtTop_isUntestable_queries m strat P hbad f hf)

theorem adaptiveAtTop_isUntestable_fixedDesign (m : ℕ) (strat : AdaptiveNatStrategy)
    (P : ℕ → ℕ → Prop) (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y)
    (f : ℕ → ℕ) (hf : ∀ᶠ k : ℕ in Filter.atTop, P k (f k)) :
    IsUntestableAt .fixedDesign {h : ℕ → ℕ | ∀ᶠ k : ℕ in Filter.atTop, P k (h k)} 0 :=
  untestable_of_le fixedDesign_le_queries (adaptiveAtTop_isUntestable_queries m strat P hbad f hf)

/-- **Query-access untestability of `∀ t : ℕ` trajectory properties**. -/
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

/-- **14. `Problems.UntestableCert` at `AccessModel.queries` (`tv_slack = 0`) for `∀ t : ℕ`
trajectory properties**. -/
def queryAllNatTraj_untestableCert_queries {α : Type} [MeasurableSpace α] {m : ℕ}
    (qs : Fin m → ℕ) (P : ℕ → α → Prop)
    (hbad : ∀ k : ℕ, ∃ y : α, ¬ P k y) (u : ℕ → α) (hu : ∀ t : ℕ, P t (u t)) :
    UntestableCert (ℕ → α) (Fin m → α) {v | ∀ t : ℕ, P t (v t)} :=
  let h := bridge_untestable_query_all_nat_traj qs P hbad u
  { access := .queries
    obsLaw := fun v => Measure.dirac (fun i => v (qs i))
    witnessIn := u
    witnessOut := h.choose
    mem_in := hu
    not_mem_out := h.choose_spec.2
    tv_slack := 0
    indistinguishable := by
      have heq : (fun i : Fin m => h.choose (qs i)) = fun i => u (qs i) :=
        funext h.choose_spec.1
      show Metrics.tvDist (Measure.dirac (fun i => u (qs i)))
        (Measure.dirac (fun i => h.choose (qs i))) ≤ 0
      rw [heq, Metrics.tvDist_self] }

/-- **Query-access untestability of finite breakpoints (`Objects.Architecture.HasBreakpoints`) even
with `Continuous g`**. -/
theorem bridge_untestable_query_breakpoints_cont
    {m : ℕ} (qs : Fin m → ℝ) (S : Finset ℝ) :
    ∃ g₁ : ℝ → ℝ, Continuous g₁ ∧ (∀ i : Fin m, g₁ (qs i) = 0) ∧
      ¬ HasBreakpoints g₁ S := by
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
    have hlt : qs i < R :=
      hgt (qs i) (Finset.mem_union_left S (Finset.mem_image_of_mem qs (Finset.mem_univ i)))
    have hneg : (qs i - R) * (R + 2 - qs i) ≤ 0 := by nlinarith
    simp [g₁, hneg]
  have hnot_bp : ¬ HasBreakpoints g₁ S := by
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

/-- **15. `Problems.UntestableCert` at `AccessModel.queries` (`tv_slack = 0`) for
`Objects.Architecture.HasBreakpoints g S`** (even restricted to continuous functions!). -/
def queryBreakpoints_untestableCert_queries {m : ℕ} (qs : Fin m → ℝ) (S : Finset ℝ) :
    UntestableCert (ℝ → ℝ) (Fin m → ℝ) {g | Continuous g ∧ HasBreakpoints g S} :=
  let h := bridge_untestable_query_breakpoints_cont qs S
  { access := .queries
    obsLaw := fun g => Measure.dirac (fun i => g (qs i))
    witnessIn := fun _ => 0
    witnessOut := h.choose
    mem_in := ⟨continuous_const, fun _ _ _ _ => ⟨0, 0, fun _ _ => by ring⟩⟩
    not_mem_out := fun hmem => h.choose_spec.2.2 hmem.2
    tv_slack := 0
    indistinguishable := by
      have heq : (fun i : Fin m => h.choose (qs i)) = fun _ => 0 := funext h.choose_spec.2.1
      show Metrics.tvDist (Measure.dirac (fun _ : Fin m => (0 : ℝ)))
        (Measure.dirac (fun i => h.choose (qs i))) ≤ 0
      rw [heq, Metrics.tvDist_self] }

theorem queryBreakpoints_isUntestable_queries {m : ℕ} (qs : Fin m → ℝ) (S : Finset ℝ) :
    IsUntestableAt .queries {g : ℝ → ℝ | Continuous g ∧ HasBreakpoints g S} 0 :=
  ⟨Fin m → ℝ, inferInstance, queryBreakpoints_untestableCert_queries qs S, le_rfl, le_rfl⟩

/-- **Query-access untestability of real analyticity (`AnalyticOnNhd`), ODE flow (`HasDerivAt`),
and global `∀ t : ℝ, 0 ≤ f t` flow envelopes**. -/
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

/-- **16. `Problems.UntestableCert` at `AccessModel.queries` (`tv_slack = 0`) for real analyticity
`AnalyticOnNhd ℝ g Set.univ`**. -/
def queryAnalytic_untestableCert_queries {m : ℕ} (qs : Fin m → ℝ) :
    UntestableCert (ℝ → ℝ) (Fin m → ℝ) {g | AnalyticOnNhd ℝ g Set.univ} :=
  let h := (bridge_untestable_query_analytic_and_ode qs).1
  { access := .queries
    obsLaw := fun g => Measure.dirac (fun i => g (qs i))
    witnessIn := fun _ => 0
    witnessOut := h.choose
    mem_in := analyticOnNhd_const
    not_mem_out := h.choose_spec.2.1
    tv_slack := 0
    indistinguishable := by
      have heq : (fun i : Fin m => h.choose (qs i)) = fun _ => 0 := funext h.choose_spec.1
      show Metrics.tvDist (Measure.dirac (fun _ : Fin m => (0 : ℝ)))
        (Measure.dirac (fun i => h.choose (qs i))) ≤ 0
      rw [heq, Metrics.tvDist_self] }

/-- **17. `Problems.UntestableCert` at `AccessModel.queries` (`tv_slack = 0`) for global
nonnegativity `∀ t : ℝ, 0 ≤ f t`**. -/
def queryGlobalNonneg_untestableCert_queries {m : ℕ} (qs : Fin m → ℝ) :
    UntestableCert (ℝ → ℝ) (Fin m → ℝ) {f | ∀ t : ℝ, 0 ≤ f t} :=
  let h := (bridge_untestable_query_analytic_and_ode qs).2
  { access := .queries
    obsLaw := fun f => Measure.dirac (fun i => f (qs i))
    witnessIn := fun _ => 0
    witnessOut := h.choose
    mem_in := fun _ => le_rfl
    not_mem_out := h.choose_spec.2
    tv_slack := 0
    indistinguishable := by
      have heq : (fun i : Fin m => h.choose (qs i)) = fun _ => 0 := funext h.choose_spec.1
      show Metrics.tvDist (Measure.dirac (fun _ : Fin m => (0 : ℝ)))
        (Measure.dirac (fun i => h.choose (qs i))) ≤ 0
      rw [heq, Metrics.tvDist_self] }

theorem queryAnalytic_isUntestable_queries {m : ℕ} (qs : Fin m → ℝ) :
    IsUntestableAt .queries {g : ℝ → ℝ | AnalyticOnNhd ℝ g Set.univ} 0 :=
  ⟨Fin m → ℝ, inferInstance, queryAnalytic_untestableCert_queries qs, le_rfl, le_rfl⟩

theorem queryAnalytic_isUntestable_samples {m : ℕ} (qs : Fin m → ℝ) :
    IsUntestableAt .samples {g : ℝ → ℝ | AnalyticOnNhd ℝ g Set.univ} 0 :=
  untestable_of_le samples_le_queries (queryAnalytic_isUntestable_queries qs)

theorem queryAnalytic_isUntestable_fixedDesign {m : ℕ} (qs : Fin m → ℝ) :
    IsUntestableAt .fixedDesign {g : ℝ → ℝ | AnalyticOnNhd ℝ g Set.univ} 0 :=
  untestable_of_le fixedDesign_le_queries (queryAnalytic_isUntestable_queries qs)

/-! ## Section 6: Domain-Matched Non-Vacuity Witnesses & Drop-One Minimality Countermodels -/

/-- Concrete passing 7-axis cost pair `(costWitnessC, costWitnessB)`. -/
def costWitnessC : NatCostBudget :=
  { params := 1, activeParams := 1, totalFlops := 2, activeFlops := 2,
    memory := 3, latency := 4, queries := 5 }

def costWitnessB : NatCostBudget :=
  { params := 10, activeParams := 10, totalFlops := 20, activeFlops := 20,
    memory := 30, latency := 40, queries := 50 }

/-- Domain-matched witness for computable `Nat` cost-budget, arithmetic-guard, and finite-state AR
white-box checkers. -/
theorem witness_bridgeProp_nat_whitebox :
    (natCostBudgetWhiteBoxCert costWitnessB).check costWitnessC = true ∧
    natArithGuardWhiteBoxCert.check ⟨5, 3, 2, 5⟩ = true ∧
    (finiteStateARWhiteBoxCert 1 1 Unit).check
      { init := (), step := fun _ _ => (), readout := fun _ _ => 0 } = true := by
  have h1 : (natCostBudgetWhiteBoxCert costWitnessB).check costWitnessC = true := by decide
  have h2 : natArithGuardWhiteBoxCert.check ⟨5, 3, 2, 5⟩ = true := by decide
  have h3 : (finiteStateARWhiteBoxCert 1 1 Unit).check
      { init := (), step := fun _ _ => (), readout := fun _ _ => 0 } = true := by
    unfold finiteStateARWhiteBoxCert checkFiniteStateAR execCausalRecurrentPred
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨le_rfl, fun _ _ _ _ => Subsingleton.elim _ _⟩
  exact ⟨h1, h2, h3⟩

/-- Domain-matched witness for computable `ℚ` dynamics white-box checkers (`MLPContractive`,
`trajectoryBall`, `PreconditionedDescent`). -/
theorem witness_bridgeProp_rat_whitebox :
    checkRatMLPContractive 1 1 (1 / 4) 2 1 1 1 (fun _ => 1) = true ∧
    (ratTrajectoryBallWhiteBoxCert 1).check (fun _ => 0, 1) = true ∧
    (ratAnisotropicCurvatureWhiteBoxCert 2).check (![1, 10], 10) = true := by
  have hmlp : checkRatMLPContractive 1 1 (1 / 4) 2 1 1 1 (fun _ => 1) = true := by
    simp [checkRatMLPContractive]
    norm_num
  have hball : (ratTrajectoryBallWhiteBoxCert 1).check (fun _ => 0, 1) = true := by
    simp [ratTrajectoryBallWhiteBoxCert, checkRatTrajectoryBall]
  have hcurv : (ratAnisotropicCurvatureWhiteBoxCert 2).check (![1, 10], 10) = true := by
    simp only [ratAnisotropicCurvatureWhiteBoxCert, checkRatAnisotropicCurvature,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by norm_num, fun i => ?_⟩
    fin_cases i <;> norm_num
  exact ⟨hmlp, hball, hcurv⟩

/-- Uniform probability population on `Bool` for shift-invariance non-vacuity witness. -/
def boolUniformPop : Measure Bool :=
  uniformOn (Set.univ : Set Bool)

instance instSMulInvariantUnitBoolUniform : SMulInvariantMeasure Unit Bool boolUniformPop :=
  ⟨fun _ _ _ => by simp⟩

instance instMeasurableConstSMulUnitBool : MeasurableConstSMul Unit Bool :=
  ⟨fun _ => measurable_of_countable _⟩

/-- Domain-matched witness for black-box group shift-invariance testability and coupled
white-box + black-box composition. -/
theorem witness_bridgeProp_shift_and_coupled :
    LocalToGlobal boolUniformPop (queryLaw (G := Unit) boolUniformPop)
      (invarianceCheck fun (g : Unit) (x : Bool) => g • x)
      (invariantSet (Y := Bool) Unit) 1 ∧
    ((Measure.dirac ()).prod (Measure.dirac ())) (∅ : Set (Unit × Unit)) ≤ 0 + 0 := by
  refine ⟨invariance_localToGlobal (G := Unit) boolUniformPop, ?_⟩
  exact bridge_whitebox_plus_blackbox_coupled (natCostBudgetWhiteBoxCert costWitnessB)
    (by decide : (natCostBudgetWhiteBoxCert costWitnessB).check costWitnessC = true)
    (μ_loc := Measure.dirac ()) (μ_train := Measure.dirac ())
    (Bad_loc := ∅) (Bad_train := ∅) (Bad_e2e := ∅) (δ_loc := 0) (δ_train := 0)
    (by simp) (by simp) (fun _ => Set.empty_subset _)

/-- **Drop-`checkNatCostBudget` minimality countermodel**: violating the checker refutes
`c.toCostVector ≤ B.toCostVector` (universal negation witnessed at `params = 1 > 0`). -/
theorem cm_bridgeProp_wb_costVector_drop_chk :
    ¬ (∀ c B : NatCostBudget, c.toCostVector ≤ B.toCostVector) := by
  intro hall
  let c : NatCostBudget := { params := 1, totalFlops := 0, memory := 0, latency := 0, queries := 0 }
  let B : NatCostBudget := { params := 0, totalFlops := 0, memory := 0, latency := 0, queries := 0 }
  have h1 : (1 : ℝ≥0∞) ≤ (0 : ℝ≥0∞) := by simpa [c, B, NatCostBudget.toCostVector] using (hall c B).1
  norm_num at h1

/-- **Drop-`checkRatTrajectoryBall` minimality countermodel**: at `p = 1, u = ![2], rad = 1`,
`checkRatTrajectoryBall` fails and `u ∉ trajectoryBall 1 1`. -/
theorem cm_bridgeProp_wb_trajectoryBall_drop_chk :
    checkRatTrajectoryBall 1 (fun _ => (2 : ℚ)) 1 ≠ true ∧
    (WithLp.toLp 2 (fun _ : Fin 1 => ((2 : ℚ) : ℝ)) : Parameters 1) ∉
      TrajectoryGeneralization.trajectoryBall 1 ((1 : ℚ) : ℝ) := by
  refine ⟨by simp [checkRatTrajectoryBall], fun hmem => ?_⟩
  rw [TrajectoryGeneralization.mem_trajectoryBall, EuclideanSpace.norm_eq] at hmem
  simp only [Fin.sum_univ_one, Rat.cast_ofNat, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmem
  have hsq : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
  rw [hsq] at hmem
  norm_num at hmem

/-- **Drop-`checkRatAnisotropicCurvature` minimality countermodel**: at `p = 1, S = ![0], S_max = 1`,
`checkRatAnisotropicCurvature` fails and `¬ (∀ i, 0 < S i)`. -/
theorem cm_bridgeProp_wb_precond_drop_chk :
    checkRatAnisotropicCurvature 1 (fun _ => (0 : ℚ)) 1 ≠ true ∧
    ¬ (∀ i : Fin 1, 0 < (((fun _ : Fin 1 => (0 : ℚ)) i) : ℝ)) := by
  refine ⟨by simp [checkRatAnisotropicCurvature], fun h => ?_⟩
  have h0 := h 0
  norm_num at h0

/-- **Drop-`Fintype.card ≤ K` minimality countermodel**: for `Θ = Bool, K = 1`, the check fails
and `¬ (Fintype.card Bool ≤ 1)`. -/
theorem cm_bridgeProp_wb_finiteClass_drop_chk :
    decide (Fintype.card Bool ≤ 1) ≠ true ∧ ¬ (Fintype.card Bool ≤ 1) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hle : Fintype.card Bool ≤ 1 := of_decide_eq_true h
    norm_num [Fintype.card_bool] at hle
  · intro hle
    norm_num [Fintype.card_bool] at hle

/-- **Drop-`bounded01_finite_whitebox` minimality countermodel**: constant loss `2 : EReal` on
`Unit × Unit` refutes `Assumptions.Learner.Objective.Bounded01`. -/
theorem cm_bridge_bounded01_finite_whitebox_drop_chk :
    ¬ Objective.Bounded01 (fun (_ : Unit) (_ : Unit) => (2 : EReal)) := by
  intro hb
  have hle : (2 : EReal) ≤ (1 : EReal) := (hb () ()).2
  have h21 : ((2 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := by exact_mod_cast hle
  have hr : (2 : ℝ) ≤ (1 : ℝ) := EReal.coe_le_coe_iff.mp h21
  linarith

/-! ## Section 7: `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` Edges -/

section TheoremFamiliesAndDominance

/-- **`TheoremFamily` (7-Axis White-Box Cost Budget)**: computable `NatCostBudget` certification
of `c.toCostVector ≤ B.toCostVector`. -/
def natCostBudget_theoremFamily (B : NatCostBudget) : TheoremFamily NatCostBudget where
  region := {c | (natCostBudgetWhiteBoxCert B).check c = true}
  conclusion := fun c => c.toCostVector ≤ B.toCostVector
  family := .bridge
  signature := whiteBoxSignature
  proved := fun c h => (natCostBudgetWhiteBoxCert B).sound c h

/-- **Kernel-checked Dominance (7-Axis Cost Budget Monotonicity)**: if `B₁ ≤ B₂` (`checkNatCostBudget`),
the tighter budget family `natCostBudget_theoremFamily B₁` dominates the relaxed conclusion
`c.toCostVector ≤ B₂.toCostVector` on the same region. -/
theorem natCostBudget_dominates_of_le {B₁ B₂ : NatCostBudget}
    (hle : checkNatCostBudget B₁ B₂ = true) :
    Dominates
      (natCostBudget_theoremFamily B₁).toClaimSpec
      { (natCostBudget_theoremFamily B₁).toClaimSpec with
        conclusion := fun c => c.toCostVector ≤ B₂.toCostVector } := by
  have hB : B₁.toCostVector ≤ B₂.toCostVector := bridge_whitebox_nat_costVector_budget B₁ B₂ hle
  exact ⟨fun _ h => h, fun _ _ hc => hc.trans hB⟩

/-- **`TheoremFamily` (Rational Anisotropic Curvature Preconditions)**. -/
def ratAnisotropicCurvature_theoremFamily (p : ℕ) : TheoremFamily ((Fin p → ℚ) × ℚ) where
  region := {x | (ratAnisotropicCurvatureWhiteBoxCert p).check x = true}
  conclusion := fun x =>
    0 < (x.2 : ℝ) ∧ (∀ i : Fin p, 0 < (x.1 i : ℝ)) ∧ (∀ i : Fin p, (x.1 i : ℝ) ≤ (x.2 : ℝ))
  family := .bridge
  signature := whiteBoxSignature
  proved := fun x h => (ratAnisotropicCurvatureWhiteBoxCert p).sound x h

/-- **Kernel-checked Dominance (Full Anisotropic Sharpness `⪰` Positivity-Only)**. -/
theorem ratAnisotropicCurvature_dominates_positiveOnly (p : ℕ) :
    Dominates
      (ratAnisotropicCurvature_theoremFamily p).toClaimSpec
      { (ratAnisotropicCurvature_theoremFamily p).toClaimSpec with
        conclusion := fun x => ∀ i : Fin p, 0 < (x.1 i : ℝ) } :=
  ⟨fun _ h => h, fun _ _ h => h.2.1⟩

/-- **`TheoremFamily` (Superset-Inherited `LocalToGlobal` Tester)**. -/
def supersetLocalToGlobal_theoremFamily {X Y 𝒬 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒬]
    (P : Measure X) (Q : Measure 𝒬) (check : (X → Y) → 𝒬 → Prop)
    (T₁ T₂ : Set (X → Y)) (c : ℝ≥0∞)
    (hsub : T₁ ⊆ T₂) (hL : LocalToGlobal P Q check T₁ c) :
    TheoremFamily (X → Y) where
  region := Set.univ
  conclusion := fun f => distToSet P f T₂ ≤ c * rej Q check f
  family := .bridge
  signature := ⟨.bridgeTestability, .valueBound, .deterministic, .upper⟩
  proved := fun f _ => bridge_testable_superset_inherit hsub hL f

/-- **Kernel-checked Dominance (`LocalToGlobal` Monotonicity along `T₁ ⊆ T₂`)**: the tighter
target-class local-to-global bound `distToSet P f T₁ ≤ c * rej` dominates `distToSet P f T₂ ≤ c * rej`. -/
theorem localToGlobal_dominates_of_subset {X Y 𝒬 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒬]
    (P : Measure X) (Q : Measure 𝒬) (check : (X → Y) → 𝒬 → Prop)
    {T₁ T₂ : Set (X → Y)} (hsub : T₁ ⊆ T₂) (c : ℝ≥0∞) (hL : LocalToGlobal P Q check T₁ c) :
    Dominates
      (supersetLocalToGlobal_theoremFamily P Q check T₁ T₁ c Set.Subset.rfl hL).toClaimSpec
      (supersetLocalToGlobal_theoremFamily P Q check T₁ T₂ c hsub hL).toClaimSpec :=
  ⟨fun _ _ => trivial, fun f _ h => (distToSet_anti (P := P) (f := f) hsub).trans h⟩

/-- **`TheoremFamily` (Two-Sample KL Finiteness Untestability Across Positive Slacks `γ > 0`)**. -/
def klDivUntestable_twoSamples_theoremFamily (n : ℕ) : TheoremFamily ℝ where
  region := {γ | 0 < γ}
  conclusion := fun γ =>
    IsUntestableAt .twoSamples
      {p : Measure Bool × Measure Bool | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
        InformationTheory.klDiv p.1 p.2 ≠ ⊤}
      (ENNReal.ofReal γ)
  family := .bridge
  signature := untestableNoGoSignature
  proved := fun _ hγ => klDivFinite_isUntestable_twoSamples n hγ

/-- **Kernel-checked Dominance (`AccessModel.twoSamples` Untestability `⪰` `AccessModel.samples`)**:
for KL finiteness, two-sample untestability formally dominates single-sample untestability via
`Problems.untestable_of_le samples_le_twoSamples`. -/
theorem klDivUntestable_twoSamples_dominates_samples (n : ℕ) :
    Dominates
      (klDivUntestable_twoSamples_theoremFamily n).toClaimSpec
      { (klDivUntestable_twoSamples_theoremFamily n).toClaimSpec with
        conclusion := fun γ =>
          IsUntestableAt .samples
            {p : Measure Bool × Measure Bool | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
              InformationTheory.klDiv p.1 p.2 ≠ ⊤}
            (ENNReal.ofReal γ) } :=
  ⟨fun _ h => h, fun _ _ h => untestable_of_le samples_le_twoSamples h⟩

/-- **`TheoremFamily` (Two-Sample Wasserstein-1 Finiteness Untestability)**. -/
def wasserstein1Untestable_twoSamples_theoremFamily (n : ℕ) : TheoremFamily ℝ where
  region := {γ | 0 < γ}
  conclusion := fun γ =>
    IsUntestableAt .twoSamples
      {p : Measure ℝ × Measure ℝ | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
        Metrics.wasserstein1 p.1 p.2 ≠ ⊤}
      (ENNReal.ofReal γ)
  family := .bridge
  signature := untestableNoGoSignature
  proved := fun _ hγ => wasserstein1Finite_isUntestable_twoSamples n hγ

/-- **Kernel-checked Dominance (`wasserstein1` `twoSamples` Untestability `⪰` `samples`)**. -/
theorem wasserstein1Untestable_twoSamples_dominates_samples (n : ℕ) :
    Dominates
      (wasserstein1Untestable_twoSamples_theoremFamily n).toClaimSpec
      { (wasserstein1Untestable_twoSamples_theoremFamily n).toClaimSpec with
        conclusion := fun γ =>
          IsUntestableAt .samples
            {p : Measure ℝ × Measure ℝ | IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧
              Metrics.wasserstein1 p.1 p.2 ≠ ⊤}
            (ENNReal.ofReal γ) } :=
  ⟨fun _ h => h, fun _ _ h => untestable_of_le samples_le_twoSamples h⟩

/-- **`TheoremFamily` (`AccessModel.adaptive` Untestability of `Filter.atTop` Properties)**. -/
def adaptiveAtTopUntestable_theoremFamily (m : ℕ) (strat : AdaptiveNatStrategy)
    (P : ℕ → ℕ → Prop) (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y) :
    TheoremFamily (ℕ → ℕ) where
  region := {f | ∀ᶠ k : ℕ in Filter.atTop, P k (f k)}
  conclusion := fun _ =>
    IsUntestableAt .adaptive {h : ℕ → ℕ | ∀ᶠ k : ℕ in Filter.atTop, P k (h k)} 0
  family := .bridge
  signature := untestableNoGoSignature
  proved := fun f hf => adaptiveAtTop_isUntestable_adaptive m strat P hbad f hf

/-- **Kernel-checked Dominance (`AccessModel.adaptive` Untestability `⪰` `AccessModel.queries`)**:
via `Problems.untestable_of_le queries_le_adaptive`. -/
theorem adaptiveAtTopUntestable_dominates_queries (m : ℕ) (strat : AdaptiveNatStrategy)
    (P : ℕ → ℕ → Prop) (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y) :
    Dominates
      (adaptiveAtTopUntestable_theoremFamily m strat P hbad).toClaimSpec
      { (adaptiveAtTopUntestable_theoremFamily m strat P hbad).toClaimSpec with
        conclusion := fun _ =>
          IsUntestableAt .queries {h : ℕ → ℕ | ∀ᶠ k : ℕ in Filter.atTop, P k (h k)} 0 } :=
  ⟨fun _ h => h, fun _ _ h => untestable_of_le queries_le_adaptive h⟩

/-- **Kernel-checked Dominance (`AccessModel.adaptive` Untestability `⪰` `AccessModel.samples`)**:
via transitivity `samples ≤ queries ≤ adaptive`. -/
theorem adaptiveAtTopUntestable_dominates_samples (m : ℕ) (strat : AdaptiveNatStrategy)
    (P : ℕ → ℕ → Prop) (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y) :
    Dominates
      (adaptiveAtTopUntestable_theoremFamily m strat P hbad).toClaimSpec
      { (adaptiveAtTopUntestable_theoremFamily m strat P hbad).toClaimSpec with
        conclusion := fun _ =>
          IsUntestableAt .samples {h : ℕ → ℕ | ∀ᶠ k : ℕ in Filter.atTop, P k (h k)} 0 } :=
  ⟨fun _ h => h, fun _ _ h => untestable_of_le (samples_le_queries.trans queries_le_adaptive) h⟩

/-- **Kernel-checked Dominance (`AccessModel.adaptive` Untestability `⪰` `AccessModel.fixedDesign`)**:
via transitivity `fixedDesign ≤ queries ≤ adaptive`. -/
theorem adaptiveAtTopUntestable_dominates_fixedDesign (m : ℕ) (strat : AdaptiveNatStrategy)
    (P : ℕ → ℕ → Prop) (hbad : ∀ k : ℕ, ∃ y : ℕ, ¬ P k y) :
    Dominates
      (adaptiveAtTopUntestable_theoremFamily m strat P hbad).toClaimSpec
      { (adaptiveAtTopUntestable_theoremFamily m strat P hbad).toClaimSpec with
        conclusion := fun _ =>
          IsUntestableAt .fixedDesign {h : ℕ → ℕ | ∀ᶠ k : ℕ in Filter.atTop, P k (h k)} 0 } :=
  ⟨fun _ h => h, fun _ _ h =>
    untestable_of_le (fixedDesign_le_queries.trans queries_le_adaptive) h⟩

/-- **`TheoremFamily` (Composite-Mixture Untestability of `GuardedContaminated`, `2 ≤ n`)**. -/
def contaminatedMixtureUntestable_theoremFamily : TheoremFamily ℕ where
  region := {n | 2 ≤ n}
  conclusion := fun n =>
    (∀ (ρ Q : Measure (Unit × Bool)) (ε : ℝ≥0∞),
      ¬ Sampling.GuardedContaminated ρ Q ε (twoDiracMixLaw n)) ∧
    (∀ (φ : (Fin n → Unit × Bool) → ℝ≥0∞), Measurable φ → ∀ α : ℝ≥0∞,
      (∀ μ : Measure (Unit × Bool), IsProbabilityMeasure μ →
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw μ n) ≤ α) →
      (∫⁻ d, φ d ∂twoDiracMixLaw n) ≤ α)
  family := .bridge
  signature := untestableNoGoSignature
  proved := fun _ hn =>
    ⟨(bridge_untestable_contaminated_vs_mixture hn).2.1,
     (bridge_untestable_contaminated_vs_mixture hn).2.2⟩

/-- **`TheoremFamily` (Composite-Mixture Untestability of `BlockIndependent`, `1 ≤ τ, 2 ≤ n / τ`)**. -/
def blockIndependentMixtureUntestable_theoremFamily (τ : ℕ) (hτ : 1 ≤ τ) : TheoremFamily ℕ where
  region := {n | 2 ≤ n / τ}
  conclusion := fun n =>
    (∀ (ρ : Measure (Unit × Bool)), IsProbabilityMeasure ρ →
      ¬ ExpandedAssumptions.BlockIndependent ρ τ hτ (twoDiracMixLaw n)) ∧
    (∀ (φ : (Fin n → Unit × Bool) → ℝ≥0∞), Measurable φ → ∀ α : ℝ≥0∞,
      (∀ μ : Measure (Unit × Bool), IsProbabilityMeasure μ →
        (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw μ n) ≤ α) →
      (∫⁻ d, φ d ∂twoDiracMixLaw n) ≤ α)
  family := .bridge
  signature := untestableNoGoSignature
  proved := fun _ hnt =>
    ⟨(bridge_untestable_blockIndependent_vs_mixture hτ hnt).2.1,
     (bridge_untestable_blockIndependent_vs_mixture hτ hnt).2.2⟩

/-- **`TheoremFamily` (Composite-Mixture Untestability of Deterministic `WithoutReplacement`)**. -/
def worDetMixtureUntestable_theoremFamily : TheoremFamily ℕ where
  region := {n | 1 ≤ n}
  conclusion := fun n =>
    (∀ (f : Fin n → Bool) (hf : Measurable f),
      ¬ Sampling.WithoutReplacement (Kernel.deterministic f hf) (worDetMixLaw n)) ∧
    (∀ (φ : (Fin n → Fin n × Bool) → ℝ≥0∞), Measurable φ → ∀ α : ℝ≥0∞,
      (∀ (f : Fin n → Bool) (hf : Measurable f) (S : BatchSampling (Fin n) Bool n),
        Sampling.WithoutReplacement (Kernel.deterministic f hf) S →
        (∫⁻ d, φ d ∂S) ≤ α) →
      (∫⁻ d, φ d ∂worDetMixLaw n) ≤ α)
  family := .bridge
  signature := untestableNoGoSignature
  proved := fun _ hn => bridge_untestable_wor_det_vs_mixture hn

end TheoremFamiliesAndDominance

end

end OpenTheory.Theorems.Bridge.Propagation
