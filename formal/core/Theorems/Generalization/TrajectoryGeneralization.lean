import Theorems.Optimization.MLPContractive
import Foundations.Geometry.BallCover
import Theorems.Generalization.Covering
import Objects.Setup
import Objects.Derived
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Trajectory-Localized Out-of-Sample Generalization Bounds for Nonlinear MLPs

Layer 5 (`Theorems.Generalization.TrajectoryGeneralization`) grounds trajectory-localized covering
generalization for nonlinear two-layer MLPs directly onto `Objects.BatchSetup`,
`Foundations.Geometry.BallCover`, `Theorems.Generalization.Covering`,
`Theorems.Optimization.MLPContractive`, and `Problems.{TheoremFamily, Dominates}`:

1. **Parameter-Space Perturbation Lipschitz Bound** (`forward_param_diff_le`, `paramLoss_lipschitz`)
   plus `[0, 1]`-bounded clipped squared loss (`clippedSqLoss`);
2. **Explicit Finite Loss Cover of `trajectoryBall`** (`trajectoryBall_loss_cover`) reusing
   `Foundations.Geometry.euclideanBall_net`;
3. **Out-of-Sample Uniform Deviation, Contractive Trajectory & Approximate-ERM Bounds** on
   `Objects.BatchSetup` (`trajectory_uniform_deviation_tail`,
   `contractive_trajectory_generalization_tail`, `approx_erm_trajectory_excess_risk_tail`);
4. **Coupled Same-Sample Contractive Trajectory Generalization**
   (`coupled_contractive_trajectory_generalization_tail`): couples `(X, y) = dat` drawn from the
   SAME IID sample `dat ~ s.sampling` under bounded-support `dataLaw s`, proving that the entire
   contractive GD trajectory trained directly on `dat` stays inside `trajectoryBall` almost surely
   and satisfies the horizon-free out-of-sample generalization tail;
5. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` Edges**.
-/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open OpenTheory.Foundations.Geometry
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Landscape.MLPBatchBounds
open OpenTheory.Theorems.Optimization.MLPBatchTrajectory
open OpenTheory.Theorems.Optimization.MLPContractive
open OpenTheory.Theorems.Generalization.Covering
open scoped BigOperators ENNReal RealInnerProductSpace

namespace OpenTheory.Theorems.Generalization.TrajectoryGeneralization

variable {d m : ℕ}

/-! ## 1. Parameter-Space Perturbation Lipschitz Bounds & Clipped Squared Loss -/

/-- `unflatten` is additive/subtractive on flattened parameter vectors. -/
theorem unflatten_sub (u v : Parameters (m * d)) :
    unflatten (u - v) = unflatten u - unflatten v := by
  ext i j
  rfl

/-- Composing two first-layer displacements adds the displacement matrices. -/
theorem atDisplacement_add (net : SmoothTwoLayerMLP d m) (U V : Matrix (Fin m) (Fin d) ℝ) :
    atDisplacement (atDisplacement net V) U = atDisplacement net (V + U) := by
  cases net
  simp [atDisplacement, add_assoc]

/-- Expressing `atDisplacement net U` as a displacement from `atDisplacement net V`. -/
theorem atDisplacement_sub_cancel (net : SmoothTwoLayerMLP d m) (U V : Matrix (Fin m) (Fin d) ℝ) :
    atDisplacement (atDisplacement net V) (U - V) = atDisplacement net U := by
  rw [atDisplacement_add, add_sub_cancel]

/-- **Parameter-space perturbation Lipschitz bound (`forward_param_diff_le`)**:
for any two flattened first-layer displacements `u, v : Parameters (m * d)` and any input
`x : Fin d → ℝ` with `inputEnergy x ≤ E`, the scalar network output difference is at most
`m * A * L * √E * ‖u - v‖`. -/
theorem forward_param_diff_le (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (u v : Parameters (m * d)) {A L E : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ s, |deriv net.σ s| ≤ L)
    (hx : inputEnergy x ≤ E) :
    |(atDisplacement net (unflatten u)).forward x -
      (atDisplacement net (unflatten v)).forward x| ≤
      m * A * L * Real.sqrt E * ‖u - v‖ := by
  have h1 : atDisplacement net (unflatten u) =
      atDisplacement (atDisplacement net (unflatten v)) (unflatten (u - v)) := by
    rw [unflatten_sub, atDisplacement_sub_cancel]
  rw [h1]
  have hshift : ∀ i : Fin m,
      |preShift (unflatten (u - v)) x i| ≤ ‖u - v‖ * Real.sqrt E := by
    intro i
    exact (preShift_unflatten_le_norm (u - v) x i).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (norm_nonneg (u - v)))
  have hf := forward_change_le (atDisplacement net (unflatten v)) x (unflatten (u - v))
    hA hL hW hσ hshift
  calc
    |(atDisplacement (atDisplacement net (unflatten v)) (unflatten (u - v))).forward x -
        (atDisplacement net (unflatten v)).forward x|
      ≤ m * A * L * (‖u - v‖ * Real.sqrt E) := hf
    _ = m * A * L * Real.sqrt E * ‖u - v‖ := by ring

/-- Parameter-indexed loss on an observation `z : X × Y` induced by `SmoothTwoLayerMLP`. -/
def paramLoss {X Y : Type*} (net : SmoothTwoLayerMLP d m) (xOf : X → Fin d → ℝ) (yOf : Y → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (u : Parameters (m * d)) (z : X × Y) : ℝ :=
  ℓ ((atDisplacement net (unflatten u)).forward (xOf z.1)) (yOf z.2)

/-- Parameter-to-loss Lipschitz constant `L_ℓ * (m * A * L * √E)`. -/
def paramLossLipConst (m : ℕ) (L_ℓ A L E : ℝ) : ℝ :=
  L_ℓ * (m * A * L * Real.sqrt E)

/-- Covering-axis grid count `max 1 ⌈2 * rad * √p / δ⌉₊` matching `BallCover`. -/
def coverAxis (rad δ : ℝ) (p : ℕ) : ℕ :=
  max 1 ⌈2 * rad * Real.sqrt (p : ℝ) / δ⌉₊

/-- Covering cardinality upper bound `(coverAxis rad δ p + 1) ^ p`. -/
def ballCoverCard (rad δ : ℝ) (p : ℕ) : ℕ :=
  (coverAxis rad δ p + 1) ^ p

/-- **Parameter-to-loss Lipschitz bound (`paramLoss_lipschitz`)**:
when `ℓ` is `L_ℓ`-Lipschitz in its prediction argument and `inputEnergy (xOf x) ≤ E`,
`paramLoss` is `paramLossLipConst m L_ℓ A L E`-Lipschitz in `u : Parameters (m * d)`. -/
theorem paramLoss_lipschitz {X Y : Type*} (net : SmoothTwoLayerMLP d m)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {L_ℓ A L E : ℝ} (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hℓ : ∀ p₁ p₂ y, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * |p₁ - p₂|)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ s, |deriv net.σ s| ≤ L)
    (hx : ∀ x, inputEnergy (xOf x) ≤ E)
    (u v : Parameters (m * d)) (z : X × Y) :
    |paramLoss net xOf yOf ℓ u z - paramLoss net xOf yOf ℓ v z| ≤
      paramLossLipConst m L_ℓ A L E * ‖u - v‖ := by
  unfold paramLoss paramLossLipConst
  calc
    |ℓ ((atDisplacement net (unflatten u)).forward (xOf z.1)) (yOf z.2) -
        ℓ ((atDisplacement net (unflatten v)).forward (xOf z.1)) (yOf z.2)|
      ≤ L_ℓ * |(atDisplacement net (unflatten u)).forward (xOf z.1) -
          (atDisplacement net (unflatten v)).forward (xOf z.1)| := hℓ _ _ _
    _ ≤ L_ℓ * (m * A * L * Real.sqrt E * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left
          (forward_param_diff_le net (xOf z.1) u v hA hL hW hσ (hx z.1)) hLℓ
    _ = L_ℓ * (m * A * L * Real.sqrt E) * ‖u - v‖ := by ring

/-- Canonical `[0, 1]`-valued clipped squared loss `min 1 (((pred - y) / B)^2)`. -/
def clippedSqLoss (B : ℝ) (pred y : ℝ) : ℝ :=
  min 1 (((pred - y) / B) ^ 2)

/-- `clippedSqLoss B` satisfies `Assumptions.Learner.Objective.Bounded01` when lifted to `EReal`,
and `paramLoss net xOf yOf (clippedSqLoss B)` lies in `[0, 1]` everywhere. -/
theorem clippedSqLoss_bounded01_and_mem_Icc {X Y : Type*} (net : SmoothTwoLayerMLP d m)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (B : ℝ) (u : Parameters (m * d)) (z : X × Y) :
    Objective.Bounded01 (fun pred y => ((clippedSqLoss B pred y : ℝ) : EReal)) ∧
    paramLoss net xOf yOf (clippedSqLoss B) u z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun pred y => ?_, ?_⟩
  · unfold clippedSqLoss
    constructor
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact le_min zero_le_one (sq_nonneg ((pred - y) / B))
    · rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      exact min_le_left (1 : ℝ) (((pred - y) / B) ^ 2)
  · unfold paramLoss clippedSqLoss
    exact ⟨le_min zero_le_one (sq_nonneg _), min_le_left 1 _⟩

private theorem abs_min_one_sq_sub_le (a b : ℝ) :
    |min (1 : ℝ) (a ^ 2) - min (1 : ℝ) (b ^ 2)| ≤ 2 * |a - b| := by
  have h1 : ∀ u v : ℝ, min (1 : ℝ) (u ^ 2) ≤ min (1 : ℝ) (v ^ 2) + 2 * |u - v| := by
    intro u v
    by_cases hv : |v| ≤ 1
    · by_cases hu : |u| ≤ 1
      · have hmin_u : min (1 : ℝ) (u ^ 2) = u ^ 2 :=
          min_eq_right (by nlinarith [abs_le.mp hu, sq_abs u])
        have hmin_v : min (1 : ℝ) (v ^ 2) = v ^ 2 :=
          min_eq_right (by nlinarith [abs_le.mp hv, sq_abs v])
        rw [hmin_u, hmin_v]
        have hdiff : u ^ 2 - v ^ 2 ≤ |u ^ 2 - v ^ 2| := le_abs_self _
        have hfac : |u ^ 2 - v ^ 2| = |u + v| * |u - v| := by
          rw [← abs_mul]
          ring_nf
        have hsum : |u + v| ≤ 2 := by
          calc |u + v| ≤ |u| + |v| := abs_add_le u v
            _ ≤ 1 + 1 := add_le_add hu hv
            _ = 2 := by norm_num
        have hprod : |u + v| * |u - v| ≤ 2 * |u - v| :=
          mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
        linarith
      · have hu' : 1 < |u| := not_le.mp hu
        have hmin_u : min (1 : ℝ) (u ^ 2) = 1 :=
          min_eq_left (by nlinarith [sq_abs u, le_of_lt hu'])
        have hmin_v : min (1 : ℝ) (v ^ 2) = v ^ 2 :=
          min_eq_right (by nlinarith [abs_le.mp hv, sq_abs v])
        rw [hmin_u, hmin_v]
        have huv : |u| - |v| ≤ |u - v| := abs_sub_abs_le_abs_sub u v
        have hv_sq : 1 - v ^ 2 = (1 + |v|) * (1 - |v|) := by
          rw [← sq_abs v]; ring
        have h1v : 0 ≤ 1 - |v| := by linarith
        have h1v2 : 1 + |v| ≤ 2 := by linarith [abs_nonneg v]
        have hstep1 : (1 + |v|) * (1 - |v|) ≤ 2 * (1 - |v|) :=
          mul_le_mul_of_nonneg_right h1v2 h1v
        have hstep2 : 1 - |v| ≤ |u| - |v| := by linarith
        linarith
    · have hv' : 1 < |v| := not_le.mp hv
      have hmin_v : min (1 : ℝ) (v ^ 2) = 1 :=
        min_eq_left (by nlinarith [sq_abs v, le_of_lt hv'])
      rw [hmin_v]
      have hle1 : min (1 : ℝ) (u ^ 2) ≤ 1 := min_le_left 1 (u ^ 2)
      have hpos : 0 ≤ 2 * |u - v| := mul_nonneg (by norm_num) (abs_nonneg _)
      linarith
  rw [abs_sub_le_iff]
  refine ⟨by linarith [h1 a b], ?_⟩
  have hba := h1 b a
  rw [abs_sub_comm] at hba
  linarith

/-- Parameter-Lipschitz corollary for `clippedSqLoss B` (`B > 0`). -/
theorem clippedSqLoss_param_lipschitz {X Y : Type*} (net : SmoothTwoLayerMLP d m)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) {B A L E : ℝ}
    (hB : 0 < B) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ s, |deriv net.σ s| ≤ L)
    (hx : ∀ x, inputEnergy (xOf x) ≤ E)
    (u v : Parameters (m * d)) (z : X × Y) :
    |paramLoss net xOf yOf (clippedSqLoss B) u z -
      paramLoss net xOf yOf (clippedSqLoss B) v z| ≤
      paramLossLipConst m (2 / B) A L E * ‖u - v‖ := by
  refine paramLoss_lipschitz net xOf yOf (clippedSqLoss B) (div_nonneg (by norm_num) hB.le)
    hA hL ?_ hW hσ hx u v z
  intro p₁ p₂ y
  unfold clippedSqLoss
  have h := abs_min_one_sq_sub_le ((p₁ - y) / B) ((p₂ - y) / B)
  have hdiff : (p₁ - y) / B - (p₂ - y) / B = (p₁ - p₂) / B := by ring
  rw [hdiff, abs_div, abs_of_pos hB] at h
  calc |min 1 (((p₁ - y) / B) ^ 2) - min 1 (((p₂ - y) / B) ^ 2)|
      ≤ 2 * (|p₁ - p₂| / B) := h
    _ = (2 / B) * |p₁ - p₂| := by ring

/-! ## 2. Explicit Finite Loss Cover of the Trajectory Ball -/

/-- Closed Euclidean ball of radius `rad` in parameter space `Parameters p`. -/
def trajectoryBall (p : ℕ) (rad : ℝ) : Set (Parameters p) := {u | ‖u‖ ≤ rad}

@[simp]
theorem mem_trajectoryBall {p : ℕ} {rad : ℝ} {u : Parameters p} :
    u ∈ trajectoryBall p rad ↔ ‖u‖ ≤ rad := Iff.rfl

/-- **Explicit finite loss cover for `trajectoryBall (m * d) rad`** reusing
`Foundations.Geometry.euclideanBall_net`. -/
theorem trajectoryBall_loss_cover {X Y : Type*} (net : SmoothTwoLayerMLP d m)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {L_ℓ A L E rad δ : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hrad : 0 ≤ rad) (hδ : 0 < δ)
    (hℓ : ∀ p₁ p₂ y, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * |p₁ - p₂|)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ s, |deriv net.σ s| ≤ L)
    (hx : ∀ x, inputEnergy (xOf x) ≤ E) :
    ∃ models : Finset (Parameters (m * d)),
      (∀ g ∈ models, g ∈ trajectoryBall (m * d) rad) ∧
      models.card ≤ ballCoverCard rad δ (m * d) ∧
      ∀ u ∈ trajectoryBall (m * d) rad, ∃ g ∈ models, ∀ z,
        |paramLoss net xOf yOf ℓ u z - paramLoss net xOf yOf ℓ g z| ≤
          paramLossLipConst m L_ℓ A L E * δ := by
  obtain ⟨models, hmodels, hcard, hnet⟩ := euclideanBall_net (d := m * d) hrad hδ
  refine ⟨models, hmodels, hcard, ?_⟩
  intro u hu
  obtain ⟨g, hg, hdist⟩ := hnet u hu
  refine ⟨g, hg, fun z => ?_⟩
  have hlip := paramLoss_lipschitz net xOf yOf ℓ hLℓ hA hL hℓ hW hσ hx u g z
  have hlip_nn : 0 ≤ paramLossLipConst m L_ℓ A L E := by
    unfold paramLossLipConst; positivity
  exact hlip.trans (mul_le_mul_of_nonneg_left hdist hlip_nn)

/-! ## 3. Grounding onto `Objects.BatchSetup` & Out-of-Sample Generalization Tails -/

/-- Canonical `BatchSetup` adapter equipping a world/sampling pair with the displaced
`SmoothTwoLayerMLP` predictor and an `EReal`-lifted `[0, 1]`-bounded loss `ℓ`. -/
def mlpBatchSetup {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} (s : BatchSetup X Y ℝ (Parameters (m * d)) U n) : Prop :=
  IsProbabilityMeasure (dataLaw s) ∧
    Sampling.IID (dataLaw s) s.sampling ∧
    Objective.Bounded01 s.loss

/-- **Out-of-sample uniform risk deviation tail (`trajectory_uniform_deviation_tail`)** grounded
directly on `Objects.BatchSetup`. -/
theorem trajectory_uniform_deviation_tail {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup X Y ℝ (Parameters (m * d)) U n) [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (net : SmoothTwoLayerMLP d m) (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (hmodel : ∀ u x, s.model u x = (atDisplacement net (unflatten u)).forward (xOf x))
    (hloss_eq : ∀ o y, (s.loss o y).toReal = ℓ o (yOf y))
    {L_ℓ A L E rad δ ε : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hrad : 0 ≤ rad) (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε)
    (hℓ : ∀ p₁ p₂ y, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * |p₁ - p₂|)
    (hmeas : ∀ u ∈ trajectoryBall (m * d) rad, Measurable (pointLossReal s u))
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hx : ∀ x, inputEnergy (xOf x) ≤ E) :
    s.sampling {dat | ∃ u ∈ trajectoryBall (m * d) rad,
      ε + 2 * (paramLossLipConst m L_ℓ A L E * δ) < |realEmpRisk s dat u - realRisk s u|} ≤
      ENNReal.ofReal (2 * (ballCoverCard rad δ (m * d) : ℝ) * Real.exp (-2 * n * ε ^ 2)) := by
  have hpt : ∀ u z, pointLossReal s u z = paramLoss net xOf yOf ℓ u z := fun u z => by
    simp only [pointLossReal, pointLoss, paramLoss, hmodel, hloss_eq]
  obtain ⟨models, hmodels, hcard, hcover⟩ :=
    trajectoryBall_loss_cover net xOf yOf ℓ hLℓ hA hL hrad hδ hℓ hW hσ hx
  have hcover' : ∀ u ∈ trajectoryBall (m * d) rad, ∃ g ∈ models,
      ∀ z, |pointLossReal s u z - pointLossReal s g z| ≤ paramLossLipConst m L_ℓ A L E * δ := by
    intro u hu
    obtain ⟨g, hg, hcg⟩ := hcover u hu
    exact ⟨g, hg, fun z => by simpa only [hpt] using hcg z⟩
  have htail := uniform_deviation_tail s hIID hloss (trajectoryBall (m * d) rad) models
    hmodels hmeas (paramLossLipConst m L_ℓ A L E * δ) ε hcover' hn hε
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  have hcard_real : (models.card : ℝ) ≤ (ballCoverCard rad δ (m * d) : ℝ) := by
    exact_mod_cast hcard
  have hexp : 0 ≤ Real.exp (-2 * n * ε ^ 2) := Real.exp_nonneg _
  nlinarith

/-- **Contractive trajectory containment (`contractive_trajectory_in_ball`)**:
under `nonlinearRate m n_train η lam A L E < 1`, every iterate `nonlinearBatchTrajectory` lies in
`trajectoryBall (m * d) (uniformNormEnvelope m n_train η lam A L E S)`. -/
theorem contractive_trajectory_in_ball {n_train : ℕ}
    (net : SmoothTwoLayerMLP d m) (X : Fin n_train → Fin d → ℝ)
    (y : Parameters n_train) (η lam : ℝ) {A L E S : ℝ}
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hq : nonlinearRate m n_train η lam A L E < 1)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (T : ℕ) :
    nonlinearBatchTrajectory net X y η lam T ∈
      trajectoryBall (m * d) (uniformNormEnvelope m n_train η lam A L E S) :=
  contractive_norm_le net X y η lam hη hA hL hE hS hq hW hσ hX hinit T

/-- **Horizon-free out-of-sample generalization tail along the contractive trajectory
(`contractive_trajectory_generalization_tail`)** on `Objects.BatchSetup`. -/
theorem contractive_trajectory_generalization_tail {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n n_train : ℕ}
    (s : BatchSetup X Y ℝ (Parameters (m * d)) U n) [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (net : SmoothTwoLayerMLP d m) (X_tr : Fin n_train → Fin d → ℝ)
    (y_tr : Parameters n_train) (η lam : ℝ)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (hmodel : ∀ u x, s.model u x = (atDisplacement net (unflatten u)).forward (xOf x))
    (hloss_eq : ∀ o y, (s.loss o y).toReal = ℓ o (yOf y))
    {L_ℓ A L E S δ ε : ℝ}
    (hη : 0 ≤ η) (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hq : nonlinearRate m n_train η lam A L E < 1)
    (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε)
    (hℓ : ∀ p₁ p₂ y', |ℓ p₁ y' - ℓ p₂ y'| ≤ L_ℓ * |p₁ - p₂|)
    (hmeas : ∀ u ∈ trajectoryBall (m * d) (uniformNormEnvelope m n_train η lam A L E S),
      Measurable (pointLossReal s u))
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hX : ∀ r, inputEnergy (X_tr r) ≤ E)
    (hx : ∀ x, inputEnergy (xOf x) ≤ E)
    (hinit : ‖initialOutput net X_tr - y_tr‖ ≤ S) :
    s.sampling {dat | ∃ T : ℕ,
      ε + 2 * (paramLossLipConst m L_ℓ A L E * δ) <
        |realEmpRisk s dat (nonlinearBatchTrajectory net X_tr y_tr η lam T) -
          realRisk s (nonlinearBatchTrajectory net X_tr y_tr η lam T)|} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard (uniformNormEnvelope m n_train η lam A L E S) δ (m * d) : ℝ) *
          Real.exp (-2 * n * ε ^ 2)) := by
  have hrad : 0 ≤ uniformNormEnvelope m n_train η lam A L E S := by
    unfold uniformNormEnvelope nonlinearStepConst
    have hq_pos : 0 < 1 - nonlinearRate m n_train η lam A L E := sub_pos.mpr hq
    positivity
  apply (measure_mono ?_).trans
    (trajectory_uniform_deviation_tail s hIID hloss net xOf yOf ℓ hmodel hloss_eq
      hLℓ hA hL hrad hδ hn hε hℓ hmeas hW hσ hx)
  intro dat hdat
  obtain ⟨T, hbad⟩ := hdat
  exact ⟨nonlinearBatchTrajectory net X_tr y_tr η lam T,
    contractive_trajectory_in_ball net X_tr y_tr η lam hη hA hL hE hS hq hW hσ hX hinit T,
    hbad⟩

/-! ## 4. Coupled Same-Sample Contractive Trajectory Generalization (`(X, y) = dat`) -/

/-- Bounded-support observation set on `(X × Y)` ensuring bounded input energy and bounded initial
pointwise prediction residual `|net.forward (xOf z.1) - yOf z.2| ≤ R₀`. -/
def coupledSupportSet {X Y : Type*} (net : SmoothTwoLayerMLP d m)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (E R₀ : ℝ) : Set (X × Y) :=
  {z | inputEnergy (xOf z.1) ≤ E ∧ |net.forward (xOf z.1) - yOf z.2| ≤ R₀}

/-- Extract the batch input array `Fin n → Fin d → ℝ` directly from a sample `dat : Fin n → X × Y`. -/
def sampleInputs {X Y : Type*} {n : ℕ} (xOf : X → Fin d → ℝ) (dat : Fin n → X × Y) :
    Fin n → Fin d → ℝ :=
  fun i => xOf (dat i).1

/-- Extract the batch label vector `Parameters n` directly from a sample `dat : Fin n → X × Y`. -/
def sampleLabels {X Y : Type*} {n : ℕ} (yOf : Y → ℝ) (dat : Fin n → X × Y) : Parameters n :=
  WithLp.toLp 2 fun i => yOf (dat i).2

/-- When every observation in `dat` satisfies `|net.forward (xOf (dat i).1) - yOf (dat i).2| ≤ R₀`,
the initial batch residual norm is bounded by `√n * R₀`. -/
theorem initialResidual_le_of_coupledSupport {X Y : Type*} {n : ℕ}
    (net : SmoothTwoLayerMLP d m) (xOf : X → Fin d → ℝ) (yOf : Y → ℝ)
    {E R₀ : ℝ} (hR₀ : 0 ≤ R₀) (dat : Fin n → X × Y)
    (hdat : ∀ i, dat i ∈ coupledSupportSet net xOf yOf E R₀) :
    ‖initialOutput net (sampleInputs xOf dat) - sampleLabels yOf dat‖ ≤ Real.sqrt n * R₀ := by
  have hnn : 0 ≤ Real.sqrt n * R₀ := mul_nonneg (Real.sqrt_nonneg _) hR₀
  have hsq : ‖initialOutput net (sampleInputs xOf dat) - sampleLabels yOf dat‖ ^ 2 ≤
      (Real.sqrt n * R₀) ^ 2 := by
    rw [parameters_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hpt : ∀ i : Fin n,
        ((initialOutput net (sampleInputs xOf dat) - sampleLabels yOf dat) i) ^ 2 ≤ R₀ ^ 2 := by
      intro i
      have hi := (hdat i).2
      change (net.forward (xOf (dat i).1) - yOf (dat i).2) ^ 2 ≤ R₀ ^ 2
      rw [← sq_abs (net.forward (xOf (dat i).1) - yOf (dat i).2)]
      exact (sq_le_sq₀ (abs_nonneg _) hR₀).mpr hi
    calc
      ∑ i : Fin n, ((initialOutput net (sampleInputs xOf dat) - sampleLabels yOf dat) i) ^ 2
        ≤ ∑ _ : Fin n, R₀ ^ 2 := Finset.sum_le_sum fun i _ => hpt i
      _ = (n : ℝ) * R₀ ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

/-- **Coupled same-sample contractive trajectory generalization bound
(`coupled_contractive_trajectory_generalization_tail`)**:
coupling `(X, y) = (sampleInputs xOf dat, sampleLabels yOf dat)` on the **SAME** IID training
sample `dat ~ s.sampling` under bounded-support `dataLaw s` (`(dataLaw s) (coupledSupportSet ...)ᶜ = 0`),
the entire nonlinear GD trajectory trained on `dat` stays inside
`trajectoryBall (m * d) (uniformNormEnvelope m n η lam A L E (√n * R₀))` almost surely and enjoys
a horizon-free out-of-sample generalization tail on `s.sampling`. -/
theorem coupled_contractive_trajectory_generalization_tail {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup X Y ℝ (Parameters (m * d)) U n) [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (net : SmoothTwoLayerMLP d m) (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (hmodel : ∀ u x, s.model u x = (atDisplacement net (unflatten u)).forward (xOf x))
    (hloss_eq : ∀ o y, (s.loss o y).toReal = ℓ o (yOf y))
    {η lam L_ℓ A L E R₀ δ ε : ℝ}
    (hη : 0 ≤ η) (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : 0 ≤ E) (hR₀ : 0 ≤ R₀)
    (hq : nonlinearRate m n η lam A L E < 1)
    (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε)
    (hℓ : ∀ p₁ p₂ y', |ℓ p₁ y' - ℓ p₂ y'| ≤ L_ℓ * |p₁ - p₂|)
    (hmeas : ∀ u ∈ trajectoryBall (m * d) (uniformNormEnvelope m n η lam A L E (Real.sqrt n * R₀)),
      Measurable (pointLossReal s u))
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hx : ∀ x, inputEnergy (xOf x) ≤ E)
    (hsupp_meas : MeasurableSet (coupledSupportSet net xOf yOf E R₀))
    (hsupp : (dataLaw s) (coupledSupportSet net xOf yOf E R₀)ᶜ = 0) :
    s.sampling {dat | ∃ T : ℕ,
      ε + 2 * (paramLossLipConst m L_ℓ A L E * δ) <
        |realEmpRisk s dat
            (nonlinearBatchTrajectory net (sampleInputs xOf dat) (sampleLabels yOf dat) η lam T) -
          realRisk s
            (nonlinearBatchTrajectory net (sampleInputs xOf dat) (sampleLabels yOf dat) η lam T)|} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard (uniformNormEnvelope m n η lam A L E (Real.sqrt n * R₀)) δ (m * d) : ℝ) *
          Real.exp (-2 * n * ε ^ 2)) := by
  have hS : 0 ≤ Real.sqrt n * R₀ := mul_nonneg (Real.sqrt_nonneg _) hR₀
  have hrad : 0 ≤ uniformNormEnvelope m n η lam A L E (Real.sqrt n * R₀) := by
    unfold uniformNormEnvelope nonlinearStepConst
    have hq_pos : 0 < 1 - nonlinearRate m n η lam A L E := sub_pos.mpr hq
    positivity
  let badSupp := {dat : Fin n → X × Y | ∃ i, dat i ∉ coupledSupportSet net xOf yOf E R₀}
  let badDev := {dat : Fin n → X × Y |
    ∃ u ∈ trajectoryBall (m * d) (uniformNormEnvelope m n η lam A L E (Real.sqrt n * R₀)),
      ε + 2 * (paramLossLipConst m L_ℓ A L E * δ) < |realEmpRisk s dat u - realRisk s u|}
  have hbadSupp_zero : s.sampling badSupp = 0 := by
    rw [hIID]
    have hslice : ∀ i, sampleLaw (dataLaw s) n
        ((fun dat : Fin n → X × Y => dat i) ⁻¹' (coupledSupportSet net xOf yOf E R₀)ᶜ) = 0 := by
      intro i
      exact (MeasurePreserving.measure_preimage
        (measurePreserving_eval_sampleLaw (D := dataLaw s) (n := n) i)
        hsupp_meas.compl.nullMeasurableSet).trans hsupp
    have hsub : badSupp ⊆
        ⋃ i, (fun dat : Fin n → X × Y => dat i) ⁻¹' (coupledSupportSet net xOf yOf E R₀)ᶜ := by
      rintro dat ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, by simpa [Set.mem_preimage, Set.mem_compl_iff] using hi⟩
    refine le_antisymm (le_trans (measure_mono hsub) (le_trans (measure_iUnion_le _) ?_)) bot_le
    simp only [hslice, tsum_zero, le_rfl]
  have hsub : {dat | ∃ T : ℕ,
      ε + 2 * (paramLossLipConst m L_ℓ A L E * δ) <
        |realEmpRisk s dat
            (nonlinearBatchTrajectory net (sampleInputs xOf dat) (sampleLabels yOf dat) η lam T) -
          realRisk s
            (nonlinearBatchTrajectory net (sampleInputs xOf dat) (sampleLabels yOf dat) η lam T)|} ⊆
      badSupp ∪ badDev := by
    intro dat hdat
    by_cases hgood : ∀ i, dat i ∈ coupledSupportSet net xOf yOf E R₀
    · refine Or.inr ?_
      obtain ⟨T, hbad⟩ := hdat
      have hX_dat : ∀ r, inputEnergy (sampleInputs xOf dat r) ≤ E := fun r => (hgood r).1
      have hinit_dat : ‖initialOutput net (sampleInputs xOf dat) - sampleLabels yOf dat‖ ≤
          Real.sqrt n * R₀ :=
        initialResidual_le_of_coupledSupport net xOf yOf hR₀ dat hgood
      exact ⟨nonlinearBatchTrajectory net (sampleInputs xOf dat) (sampleLabels yOf dat) η lam T,
        contractive_trajectory_in_ball net (sampleInputs xOf dat) (sampleLabels yOf dat) η lam
          hη hA hL hE hS hq hW hσ hX_dat hinit_dat T,
        hbad⟩
    · refine Or.inl ?_
      simpa [badSupp, not_forall] using hgood
  calc
    s.sampling _ ≤ s.sampling (badSupp ∪ badDev) := measure_mono hsub
    _ ≤ s.sampling badSupp + s.sampling badDev := measure_union_le _ _
    _ = s.sampling badDev := by rw [hbadSupp_zero, zero_add]
    _ ≤ ENNReal.ofReal
          (2 * (ballCoverCard (uniformNormEnvelope m n η lam A L E (Real.sqrt n * R₀)) δ (m * d) : ℝ) *
            Real.exp (-2 * n * ε ^ 2)) :=
        trajectory_uniform_deviation_tail s hIID hloss net xOf yOf ℓ hmodel hloss_eq
          hLℓ hA hL hrad hδ hn hε hℓ hmeas hW hσ hx

/-- **Out-of-sample excess population risk tail for approximate ERM learners in `trajectoryBall`
(`approx_erm_trajectory_excess_risk_tail`)** grounded on `Objects.BatchSetup`. -/
theorem approx_erm_trajectory_excess_risk_tail {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup X Y ℝ (Parameters (m * d)) U n) [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (net : SmoothTwoLayerMLP d m) (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (hmodel : ∀ u x, s.model u x = (atDisplacement net (unflatten u)).forward (xOf x))
    (hloss_eq : ∀ o y, (s.loss o y).toReal = ℓ o (yOf y))
    {L_ℓ A L E rad δ ε η_opt : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hrad : 0 ≤ rad) (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε)
    (hℓ : ∀ p₁ p₂ y, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * |p₁ - p₂|)
    (hmeas : ∀ u ∈ trajectoryBall (m * d) rad, Measurable (pointLossReal s u))
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hx : ∀ x, inputEnergy (xOf x) ≤ E)
    (learner : (Fin n → X × Y) → Parameters (m * d))
    (htrain : ∀ dat, StatLean.StatisticalLearning.IsApproxERM
      (trajectoryBall (m * d) rad) (pointLossReal s) dat η_opt (learner dat)) :
    s.sampling {dat | ∃ u ∈ trajectoryBall (m * d) rad,
      realRisk s u + 2 * ε + 4 * (paramLossLipConst m L_ℓ A L E * δ) + η_opt <
        realRisk s (learner dat)} ≤
      ENNReal.ofReal (2 * (ballCoverCard rad δ (m * d) : ℝ) * Real.exp (-2 * n * ε ^ 2)) := by
  have hpt : ∀ u z, pointLossReal s u z = paramLoss net xOf yOf ℓ u z := fun u z => by
    simp only [pointLossReal, pointLoss, paramLoss, hmodel, hloss_eq]
  obtain ⟨models, hmodels, hcard, hcover⟩ :=
    trajectoryBall_loss_cover net xOf yOf ℓ hLℓ hA hL hrad hδ hℓ hW hσ hx
  have hcover' : ∀ u ∈ trajectoryBall (m * d) rad, ∃ g ∈ models,
      ∀ z, |pointLossReal s u z - pointLossReal s g z| ≤ paramLossLipConst m L_ℓ A L E * δ := by
    intro u hu
    obtain ⟨g, hg, hcg⟩ := hcover u hu
    exact ⟨g, hg, fun z => by simpa only [hpt] using hcg z⟩
  have htail := approx_learner_tail s hIID hloss (trajectoryBall (m * d) rad) models
    hmodels hmeas (paramLossLipConst m L_ℓ A L E * δ) ε η_opt hcover' learner htrain hn hε
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  have hcard_real : (models.card : ℝ) ≤ (ballCoverCard rad δ (m * d) : ℝ) := by
    exact_mod_cast hcard
  have hexp : 0 ≤ Real.exp (-2 * n * ε ^ 2) := Real.exp_nonneg _
  nlinarith

/-! ## 5. First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` -/

section TheoremFamilies

/-- Configuration bundle for trajectory-localized MLP out-of-sample generalization on `BatchSetup`. -/
structure TrajectoryGenConfig (d m n : ℕ) (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] where
  setup : BatchSetup X Y ℝ (Parameters (m * d)) U n
  net : SmoothTwoLayerMLP d m
  xOf : X → Fin d → ℝ
  yOf : Y → ℝ
  ℓ : ℝ → ℝ → ℝ
  L_ℓ : ℝ
  A : ℝ
  L : ℝ
  E : ℝ
  rad : ℝ
  δ : ℝ
  ε : ℝ
  η_opt : ℝ
  learner : (Fin n → X × Y) → Parameters (m * d)

/-- Base region for uniform trajectory-ball deviation on `TrajectoryGenConfig`. -/
def trajectoryBallRegion (d m n : ℕ) (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] :
    Set (TrajectoryGenConfig d m n X Y U) :=
  {c |
    IsProbabilityMeasure (dataLaw c.setup) ∧
    Sampling.IID (dataLaw c.setup) c.setup.sampling ∧
    Objective.Bounded01 c.setup.loss ∧
    (∀ u x, c.setup.model u x = (atDisplacement c.net (unflatten u)).forward (c.xOf x)) ∧
    (∀ o y, (c.setup.loss o y).toReal = c.ℓ o (c.yOf y)) ∧
    0 ≤ c.L_ℓ ∧ 0 ≤ c.A ∧ 0 ≤ c.L ∧ 0 ≤ c.rad ∧ 0 < c.δ ∧ 1 ≤ n ∧ 0 < c.ε ∧
    (∀ p₁ p₂ y, |c.ℓ p₁ y - c.ℓ p₂ y| ≤ c.L_ℓ * |p₁ - p₂|) ∧
    (∀ u ∈ trajectoryBall (m * d) c.rad, Measurable (pointLossReal c.setup u)) ∧
    (∀ i, |c.net.W₂ 0 i| ≤ c.A) ∧
    (∀ v, |deriv c.net.σ v| ≤ c.L) ∧
    (∀ x, inputEnergy (c.xOf x) ≤ c.E)}

/-- Canonical `TheoremFamily`: uniform deviation over `trajectoryBall (m * d) c.rad`. -/
def trajectoryUniformDeviationFamily (d m n : ℕ) (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] :
    TheoremFamily (TrajectoryGenConfig d m n X Y U) where
  region := trajectoryBallRegion d m n X Y U
  conclusion := fun c =>
    c.setup.sampling {dat | ∃ u ∈ trajectoryBall (m * d) c.rad,
      c.ε + 2 * (paramLossLipConst m c.L_ℓ c.A c.L c.E * c.δ) <
        |realEmpRisk c.setup dat u - realRisk c.setup u|} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard c.rad c.δ (m * d) : ℝ) * Real.exp (-2 * n * c.ε ^ 2))
  family := .generalization
  signature := {
    observable := .generalization
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hprob, hIID, hloss, hmod, hleq, hLℓ, hA, hL, hrad, hδ, hn, hε, hℓ, hmeas, hW, hσ, hx⟩
    exact @trajectory_uniform_deviation_tail d m X Y U _ _ _ n c.setup hprob hIID hloss
      c.net c.xOf c.yOf c.ℓ hmod hleq c.L_ℓ c.A c.L c.E c.rad c.δ c.ε
      hLℓ hA hL hrad hδ hn hε hℓ hmeas hW hσ hx

/-- Canonical `TheoremFamily`: approximate-ERM excess risk over `trajectoryBall (m * d) c.rad`. -/
def approxERMTrajectoryExcessFamily (d m n : ℕ) (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] :
    TheoremFamily (TrajectoryGenConfig d m n X Y U) where
  region := {c |
    c ∈ trajectoryBallRegion d m n X Y U ∧
    ∀ dat, StatLean.StatisticalLearning.IsApproxERM
      (trajectoryBall (m * d) c.rad) (pointLossReal c.setup) dat c.η_opt (c.learner dat)}
  conclusion := fun c =>
    c.setup.sampling {dat | ∃ u ∈ trajectoryBall (m * d) c.rad,
      realRisk c.setup u + 2 * c.ε + 4 * (paramLossLipConst m c.L_ℓ c.A c.L c.E * c.δ) + c.η_opt <
        realRisk c.setup (c.learner dat)} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard c.rad c.δ (m * d) : ℝ) * Real.exp (-2 * n * c.ε ^ 2))
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨⟨hprob, hIID, hloss, hmod, hleq, hLℓ, hA, hL, hrad, hδ, hn, hε, hℓ, hmeas, hW, hσ, hx⟩, htrain⟩
    exact @approx_erm_trajectory_excess_risk_tail d m X Y U _ _ _ n c.setup hprob hIID hloss
      c.net c.xOf c.yOf c.ℓ hmod hleq c.L_ℓ c.A c.L c.E c.rad c.δ c.ε c.η_opt
      hLℓ hA hL hrad hδ hn hε hℓ hmeas hW hσ hx c.learner htrain

/-- **Kernel-checked dominance**: uniform deviation over `trajectoryBall` dominates approximate-ERM
excess risk over `trajectoryBall`. -/
theorem trajectoryUniformDeviation_dominates_approxERM (d m n : ℕ) (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] :
    Dominates
      (trajectoryUniformDeviationFamily d m n X Y U).toClaimSpec
      (approxERMTrajectoryExcessFamily d m n X Y U).toClaimSpec := by
  refine ⟨fun c hc => hc.1, fun c hc hunif => ?_⟩
  refine le_trans (measure_mono ?_) hunif
  intro dat hdat
  obtain ⟨u, hu, hbad⟩ := hdat
  by_contra hnone
  have hdev : ∀ g ∈ trajectoryBall (m * d) c.rad,
      |realEmpRisk c.setup dat g - realRisk c.setup g| ≤
        c.ε + 2 * (paramLossLipConst m c.L_ℓ c.A c.L c.E * c.δ) := by
    simpa only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] using hnone
  have ha := abs_le.mp (hdev (c.learner dat) (hc.2 dat).1)
  have hb := abs_le.mp (hdev u hu)
  have ho := (hc.2 dat).2 u hu
  change realEmpRisk c.setup dat (c.learner dat) ≤ realEmpRisk c.setup dat u + c.η_opt at ho
  linarith

/-- Configuration bundle for coupled same-sample contractive trajectory generalization. -/
structure CoupledContractiveConfig (d m n : ℕ) (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] where
  setup : BatchSetup X Y ℝ (Parameters (m * d)) U n
  net : SmoothTwoLayerMLP d m
  xOf : X → Fin d → ℝ
  yOf : Y → ℝ
  ℓ : ℝ → ℝ → ℝ
  η : ℝ
  lam : ℝ
  L_ℓ : ℝ
  A : ℝ
  L : ℝ
  E : ℝ
  R₀ : ℝ
  δ : ℝ
  ε : ℝ

/-- Canonical `TheoremFamily`: coupled same-sample contractive trajectory generalization on
`Objects.BatchSetup` under bounded-support `dataLaw`. -/
def coupledContractiveTrajectoryGenFamily (d m n : ℕ) (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] :
    TheoremFamily (CoupledContractiveConfig d m n X Y U) where
  region := {c |
    IsProbabilityMeasure (dataLaw c.setup) ∧
    Sampling.IID (dataLaw c.setup) c.setup.sampling ∧
    Objective.Bounded01 c.setup.loss ∧
    (∀ u x, c.setup.model u x = (atDisplacement c.net (unflatten u)).forward (c.xOf x)) ∧
    (∀ o y, (c.setup.loss o y).toReal = c.ℓ o (c.yOf y)) ∧
    0 ≤ c.η ∧ 0 ≤ c.L_ℓ ∧ 0 ≤ c.A ∧ 0 ≤ c.L ∧ 0 ≤ c.E ∧ 0 ≤ c.R₀ ∧
    nonlinearRate m n c.η c.lam c.A c.L c.E < 1 ∧
    0 < c.δ ∧ 1 ≤ n ∧ 0 < c.ε ∧
    (∀ p₁ p₂ y', |c.ℓ p₁ y' - c.ℓ p₂ y'| ≤ c.L_ℓ * |p₁ - p₂|) ∧
    (∀ u ∈ trajectoryBall (m * d) (uniformNormEnvelope m n c.η c.lam c.A c.L c.E (Real.sqrt n * c.R₀)),
      Measurable (pointLossReal c.setup u)) ∧
    (∀ i, |c.net.W₂ 0 i| ≤ c.A) ∧
    (∀ v, |deriv c.net.σ v| ≤ c.L) ∧
    (∀ x, inputEnergy (c.xOf x) ≤ c.E) ∧
    MeasurableSet (coupledSupportSet c.net c.xOf c.yOf c.E c.R₀) ∧
    (dataLaw c.setup) (coupledSupportSet c.net c.xOf c.yOf c.E c.R₀)ᶜ = 0}
  conclusion := fun c =>
    c.setup.sampling {dat | ∃ T : ℕ,
      c.ε + 2 * (paramLossLipConst m c.L_ℓ c.A c.L c.E * c.δ) <
        |realEmpRisk c.setup dat
            (nonlinearBatchTrajectory c.net (sampleInputs c.xOf dat) (sampleLabels c.yOf dat)
              c.η c.lam T) -
          realRisk c.setup
            (nonlinearBatchTrajectory c.net (sampleInputs c.xOf dat) (sampleLabels c.yOf dat)
              c.η c.lam T)|} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard
          (uniformNormEnvelope m n c.η c.lam c.A c.L c.E (Real.sqrt n * c.R₀)) c.δ (m * d) : ℝ) *
          Real.exp (-2 * n * c.ε ^ 2))
  family := .generalization
  signature := {
    observable := .generalization
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hprob, hIID, hloss, hmod, hleq, hη, hLℓ, hA, hL, hE, hR₀, hq, hδ, hn, hε,
      hℓ, hmeas, hW, hσ, hx, hsupp_meas, hsupp⟩
    exact @coupled_contractive_trajectory_generalization_tail d m X Y U _ _ _ n c.setup hprob
      hIID hloss c.net c.xOf c.yOf c.ℓ hmod hleq c.η c.lam c.L_ℓ c.A c.L c.E c.R₀ c.δ c.ε
      hη hLℓ hA hL hE hR₀ hq hδ hn hε hℓ hmeas hW hσ hx hsupp_meas hsupp

end TheoremFamilies

end OpenTheory.Theorems.Generalization.TrajectoryGeneralization
