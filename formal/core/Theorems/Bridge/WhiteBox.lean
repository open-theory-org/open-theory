import Objects.Setup
import Objects.Architecture.Syntax
import Objects.Architecture.Features
import Objects.Objective.LossAtom
import Objects.Objective.Combinators
import Objects.Optimizer.Spec
import Assumptions.Lattice
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Assumptions.Learner.Optimizer
import Problems.BridgeContract
import Problems.Dominance

/-! # Systematic White-Box Certification Across All Three Grammars (`Theorems/Bridge/WhiteBox.lean`)

Layer 5 (`Theorems.Bridge.WhiteBox`) systematically inhabits `Problems.WhiteBoxCert` across ALL
three closed Stage 2 grammars and folds the legacy white-box checkability theorems of
`Bridge/Generative/CoreBridgeManifest.lean` directly onto Layer 2–4 types:

1. **Architecture Grammar (`Objects.Architecture.Arch`)**:
   `depthLECert`, `widthLECert`, `numParamsLECert`, composite `depthWidthCert` and
   `depthWidthParamsCert` (via `WhiteBoxCert.and`), plus setup-level `archDepthWidth_whitebox` and
   `archNumParams_whitebox` grounded onto `Assumptions.Learner.Architecture.{DepthLE, WidthLE,
   NumParamsLE}`.
2. **Objective Grammar (`Objects.Objective.{LossAtom, ObjectiveExpr}`)**:
   `lossAtomNonnegCert`, `lossAtomBounded01Cert`, `lossAtomFiniteValuedCert`,
   `lossAtomConvexOutputCert`, `lossAtomC1OutputCert`, `lossAtomSmoothOutputCert`,
   `objectiveExprNonnegCert`, `objectiveExprRegularizedCert`, `objectiveExprMinimaxCert`,
   `objectiveExprVariationalCert`, plus exhaustive finite-domain `finiteLossBounded01Cert` /
   `bounded01_finite_whitebox` on `O → Y → EReal`.
3. **Optimizer Grammar (`Objects.Optimizer.OptimizerSpec`)**:
   `optimizerDeterministicCert`, `optimizerMomentumCert`, `optimizerAdaptivePrecondCert`,
   `optimizerWeightDecayCert`, `optimizerGradClipCert`, `optimizerLoRACert`, and
   `optimizerContinuousTimeCert`.
4. **`Problems.TheoremFamily` Exports & Intra-Bridge Dominance**:
   `archDepthWidth_theoremFamily`, `archDepthLE_theoremFamily`, `lossAtomNonneg_theoremFamily`,
   `lossAtomBounded01_theoremFamily`, `lossAtomNeverBot_theoremFamily`,
   `optimizerDeterministic_theoremFamily`, plus kernel-checked `Problems.Dominates` edges
   (`archDepthLE_dominates_of_le`, `lossAtomNonneg_neverBot_dominates_bounded01`).
-/

noncomputable section

open TorchLean Spec MeasureTheory
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Objective
open OpenTheory.Objects.Optimizer OpenTheory.Assumptions.Lattice OpenTheory.Problems
open OpenTheory.Assumptions.Learner

namespace OpenTheory.Theorems.Bridge.WhiteBox

/-! ## 1. Architecture Grammar White-Box Certificates (`Objects.Architecture.Arch`) -/

section ArchitectureGrammar

variable {ps ins outs : List Shape}

/-- White-box certificate for `t.depth ≤ k` on any closed `Arch` grammar term. -/
def depthLECert (k : ℕ) :
    WhiteBoxCert (fun t : Arch ps ins outs => t.depth ≤ k) where
  check := Architecture.checkDepthLE k
  sound := fun _ h => of_decide_eq_true h

/-- White-box certificate for `t.width ≤ w` on any closed `Arch` grammar term. -/
def widthLECert (w : ℕ) :
    WhiteBoxCert (fun t : Arch ps ins outs => t.width ≤ w) where
  check := Architecture.checkWidthLE w
  sound := fun _ h => of_decide_eq_true h

/-- White-box certificate for `Arch.numParams ps ≤ P` on any closed `Arch` grammar term. -/
def numParamsLECert (P : ℕ) :
    WhiteBoxCert (fun _ : Arch ps ins outs => Arch.numParams ps ≤ P) where
  check := Architecture.checkNumParamsLE P
  sound := fun _ h => of_decide_eq_true h

/-- Composite white-box certificate for joint depth and width bounds via `WhiteBoxCert.and`. -/
def depthWidthCert (k w : ℕ) :
    WhiteBoxCert (fun t : Arch ps ins outs => t.depth ≤ k ∧ t.width ≤ w) :=
  (depthLECert k).and (widthLECert w)

/-- Composite white-box certificate for joint depth, width, and parameter-count bounds. -/
def depthWidthParamsCert (k w P : ℕ) :
    WhiteBoxCert (fun t : Arch ps ins outs =>
      (t.depth ≤ k ∧ t.width ≤ w) ∧ Arch.numParams ps ≤ P) :=
  (depthWidthCert k w).and (numParamsLECert P)

/-- White-box checkability for `Assumptions.Learner.Architecture.{DepthLE, WidthLE}` on a
single-wire model realizing `t : Arch ps [σ] [τ]`. -/
theorem archDepthWidth_whitebox
    {Θ : Type*} {σ τ : Shape}
    (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ)
    (harch : Architecture.ArchitectureIs t model)
    (k w : ℕ)
    (hchk : (depthWidthCert k w).check t = true) :
    Architecture.DepthLE k t model ∧ Architecture.WidthLE w t model := by
  have hdw : t.depth ≤ k ∧ t.width ≤ w := (depthWidthCert k w).sound t hchk
  exact ⟨⟨harch, hdw.1⟩, ⟨harch, hdw.2⟩⟩

/-- White-box checkability for `Assumptions.Learner.Architecture.NumParamsLE` on a single-wire
model realizing `t : Arch ps [σ] [τ]`. -/
theorem archNumParams_whitebox
    {Θ : Type*} {σ τ : Shape}
    (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ)
    (harch : Architecture.ArchitectureIs t model) (P : ℕ)
    (hchk : (numParamsLECert P).check t = true) :
    Architecture.NumParamsLE P t model := by
  have hle : Arch.numParams ps ≤ P := (numParamsLECert P).sound t hchk
  exact ⟨harch, hle⟩

/-- White-box checkability for multi-wire `DepthLEPack`, `WidthLEPack`, and `NumParamsLEPack`. -/
theorem archPack_depthWidthParams_whitebox
    {Θ : Type*}
    (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs)
    (harch : Architecture.ArchitectureIsPack t model)
    (k w P : ℕ)
    (hchk : (depthWidthParamsCert k w P).check t = true) :
    Architecture.DepthLEPack k t model ∧
      Architecture.WidthLEPack w t model ∧
      Architecture.NumParamsLEPack P t model := by
  have h := (depthWidthParamsCert k w P).sound t hchk
  exact ⟨⟨harch, h.1.1⟩, ⟨harch, h.1.2⟩, ⟨harch, h.2⟩⟩

end ArchitectureGrammar

/-! ## 2. Objective Grammar White-Box Certificates (`LossAtom`, `ObjectiveExpr`, Finite Loss) -/

section ObjectiveGrammar

/-- White-box certificate for `Assumptions.Learner.Objective.Nonneg` on `LossAtom`. -/
def lossAtomNonnegCert {O Y : Type} :
    WhiteBoxCert (fun atom : LossAtom O Y => Objective.Nonneg atom.evalEReal) where
  check := LossAtom.isNonneg
  sound := fun _ h => Objective.LossIs.nonneg_of_isNonneg rfl h

/-- White-box certificate for `Assumptions.Learner.Objective.Bounded01` on `LossAtom`. -/
def lossAtomBounded01Cert {O Y : Type} :
    WhiteBoxCert (fun atom : LossAtom O Y => Objective.Bounded01 atom.evalEReal) where
  check := LossAtom.isBounded01
  sound := fun _ h => Objective.LossIs.bounded01_of_isBounded01 rfl h

/-- White-box certificate for `Assumptions.Learner.Objective.FiniteValued` on `LossAtom`. -/
def lossAtomFiniteValuedCert {O Y : Type} :
    WhiteBoxCert (fun atom : LossAtom O Y => Objective.FiniteValued atom.evalEReal) where
  check := LossAtom.isFiniteValued
  sound := fun _ h => Objective.LossIs.finiteValued_of_isFiniteValued rfl h

/-- White-box certificate for convexity in output on `LossAtom`. -/
def lossAtomConvexOutputCert {O Y : Type} :
    WhiteBoxCert (fun atom : LossAtom O Y => atom.HasConvexOutput) where
  check := LossAtom.isConvexInOutput
  sound := fun atom h => LossAtom.isConvexInOutput_sound atom h

/-- White-box certificate for `C¹` smoothness in output on `LossAtom`. -/
def lossAtomC1OutputCert {O Y : Type} :
    WhiteBoxCert (fun atom : LossAtom O Y => atom.HasSmoothOutput 1) where
  check := LossAtom.isC1
  sound := fun atom h => LossAtom.isC1_sound_one atom h

/-- White-box certificate for `C^∞` smoothness in output on `LossAtom`. -/
def lossAtomSmoothOutputCert {O Y : Type} :
    WhiteBoxCert (fun atom : LossAtom O Y => atom.HasSmoothOutput ((⊤ : ℕ∞) : WithTop ℕ∞)) where
  check := LossAtom.isSmooth
  sound := fun atom h => LossAtom.isSmooth_sound atom h

/-- Composite white-box certificate for finite-valued, nonnegative, convex `LossAtom`s. -/
def lossAtomFiniteNonnegConvexCert {O Y : Type} :
    WhiteBoxCert (fun atom : LossAtom O Y =>
      (Objective.FiniteValued atom.evalEReal ∧ Objective.Nonneg atom.evalEReal) ∧
        atom.HasConvexOutput) :=
  (lossAtomFiniteValuedCert.and lossAtomNonnegCert).and lossAtomConvexOutputCert

/-- White-box certificate for `Assumptions.Learner.Objective.ObjNonneg` on `ObjectiveExpr`. -/
def objectiveExprNonnegCert {Θ : Type} :
    WhiteBoxCert (fun expr : ObjectiveExpr Θ => Objective.ObjNonneg expr.eval) where
  check := ObjectiveExpr.isNonneg
  sound := fun _ h => Objective.ObjectiveIs.objNonneg_of_isNonneg rfl h

/-- White-box certificate for `Assumptions.Learner.Objective.IsRegularized` on `ObjectiveExpr`. -/
def objectiveExprRegularizedCert {Θ : Type} :
    WhiteBoxCert (fun expr : ObjectiveExpr Θ => Objective.IsRegularized expr expr.eval) where
  check := ObjectiveExpr.isRegularized
  sound := fun _ h => ⟨rfl, h⟩

/-- White-box certificate for `Assumptions.Learner.Objective.IsMinimax` on `ObjectiveExpr`. -/
def objectiveExprMinimaxCert {Θ : Type} :
    WhiteBoxCert (fun expr : ObjectiveExpr Θ => Objective.IsMinimax expr expr.eval) where
  check := ObjectiveExpr.isMinimax
  sound := fun _ h => ⟨rfl, h⟩

/-- White-box certificate for `Assumptions.Learner.Objective.IsVariational` on `ObjectiveExpr`. -/
def objectiveExprVariationalCert {Θ : Type} :
    WhiteBoxCert (fun expr : ObjectiveExpr Θ => Objective.IsVariational expr expr.eval) where
  check := ObjectiveExpr.isVariational
  sound := fun _ h => ⟨rfl, h⟩

/-- Exhaustive finite-domain white-box certificate for `Objective.Bounded01` on `O → Y → EReal`. -/
def finiteLossBounded01Cert {O Y : Type*} [Fintype O] [Fintype Y]
    [∀ (loss : O → Y → EReal) (o : O) (y : Y), Decidable (0 ≤ loss o y ∧ loss o y ≤ 1)] :
    WhiteBoxCert (fun loss : O → Y → EReal => Objective.Bounded01 loss) where
  check := fun loss => decide (∀ p : O × Y, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1)
  sound := fun _ hchk o y => (of_decide_eq_true hchk) (o, y)

/-- Exhaustive finite-domain white-box checkability for `Objective.Bounded01` on `EReal`-valued
losses (upgrading legacy `bridge_bounded01_finite_whitebox_checkable`). -/
theorem bounded01_finite_whitebox
    {O Y : Type*} [Fintype O] [Fintype Y]
    (loss : O → Y → EReal)
    [∀ o y, Decidable (0 ≤ loss o y ∧ loss o y ≤ 1)]
    (hchk : decide (∀ p : O × Y, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1) = true) :
    Objective.Bounded01 loss := by
  have hall : ∀ p : O × Y, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1 := of_decide_eq_true hchk
  intro o y
  exact hall (o, y)

/-- Exhaustive finite-domain white-box checkability for `Objective.Bounded01 (ofRealLoss loss)` on
real-valued losses. -/
theorem bounded01_finite_real_whitebox
    {O Y : Type*} [Fintype O] [Fintype Y]
    (loss : O → Y → ℝ)
    [∀ o y, Decidable (0 ≤ loss o y ∧ loss o y ≤ 1)]
    (hchk : decide (∀ p : O × Y, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1) = true) :
    Objective.Bounded01 (Objective.ofRealLoss loss) := by
  rw [Objective.ofRealLoss_bounded01_iff]
  have hall : ∀ p : O × Y, 0 ≤ loss p.1 p.2 ∧ loss p.1 p.2 ≤ 1 := of_decide_eq_true hchk
  intro o y
  exact hall (o, y)

end ObjectiveGrammar

/-! ## 3. Optimizer Grammar White-Box Certificates (`Objects.Optimizer.OptimizerSpec`) -/

section OptimizerGrammar

/-- White-box certificate for exact step determinism of every discrete realization of
`spec : OptimizerSpec`. -/
def optimizerDeterministicCert {Z : Type*} {n : ℕ} {ps : List Shape} :
    WhiteBoxCert (fun spec : OptimizerSpec =>
      ∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
        (initParamLaw : Measure (TensorPack ℝ ps))
        (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
        (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
        [MeasurableSpace (spec.StateType ps)],
        Optimizer.Deterministic (spec.evalDiscrete hdisc cfg initParamLaw fullGrad perExGrad)
          (fun t d u => applyOneStep spec cfg t u (fullGrad d (spec.gradEvalPoint u)))) where
  check := OptimizerSpec.isDeterministic
  sound := fun spec hchk hdisc cfg initParamLaw fullGrad perExGrad _ =>
    Optimizer.evalDiscrete_deterministic_sound spec hdisc hchk cfg initParamLaw fullGrad perExGrad

/-- White-box certificate for first-order momentum (`Assumptions.Learner.Optimizer.UsesMomentum`). -/
def optimizerMomentumCert {Z : Type*} {n : ℕ} {ps : List Shape} :
    WhiteBoxCert (fun spec : OptimizerSpec =>
      ∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
        [MeasurableSpace (spec.StateType ps)]
        (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)),
        Optimizer.OptimizerIsDiscrete spec hdisc cfg A →
          Optimizer.UsesMomentum spec hdisc cfg A) where
  check := OptimizerSpec.usesMomentum
  sound := fun _ hchk _ _ _ _ hopt => Optimizer.UsesMomentum.of_check hopt hchk

/-- White-box certificate for adaptive preconditioning (`UsesAdaptivePrecond`). -/
def optimizerAdaptivePrecondCert {Z : Type*} {n : ℕ} {ps : List Shape} :
    WhiteBoxCert (fun spec : OptimizerSpec =>
      ∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
        [MeasurableSpace (spec.StateType ps)]
        (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)),
        Optimizer.OptimizerIsDiscrete spec hdisc cfg A →
          Optimizer.UsesAdaptivePrecond spec hdisc cfg A) where
  check := OptimizerSpec.usesAdaptivePrecond
  sound := fun _ hchk _ _ _ _ hopt => Optimizer.UsesAdaptivePrecond.of_check hopt hchk

/-- White-box certificate for decoupled weight decay (`UsesWeightDecay`). -/
def optimizerWeightDecayCert {Z : Type*} {n : ℕ} {ps : List Shape} :
    WhiteBoxCert (fun spec : OptimizerSpec =>
      ∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
        [MeasurableSpace (spec.StateType ps)]
        (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)),
        Optimizer.OptimizerIsDiscrete spec hdisc cfg A →
          Optimizer.UsesWeightDecay spec hdisc cfg A) where
  check := OptimizerSpec.usesWeightDecay
  sound := fun _ hchk _ _ _ _ hopt => Optimizer.UsesWeightDecay.of_check hopt hchk

/-- White-box certificate for Euclidean gradient clipping (`UsesGradClip`). -/
def optimizerGradClipCert {Z : Type*} {n : ℕ} {ps : List Shape} :
    WhiteBoxCert (fun spec : OptimizerSpec =>
      ∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
        [MeasurableSpace (spec.StateType ps)]
        (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)),
        Optimizer.OptimizerIsDiscrete spec hdisc cfg A →
          Optimizer.UsesGradClip spec hdisc cfg A) where
  check := OptimizerSpec.usesGradClip
  sound := fun _ hchk _ _ _ _ hopt => Optimizer.UsesGradClip.of_check hopt hchk

/-- White-box certificate for frozen-base LoRA adaptation (`UsesLoRA`). -/
def optimizerLoRACert {Z : Type*} {n : ℕ} {ps : List Shape} :
    WhiteBoxCert (fun spec : OptimizerSpec =>
      ∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
        [MeasurableSpace (spec.StateType ps)]
        (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)),
        Optimizer.OptimizerIsDiscrete spec hdisc cfg A →
          Optimizer.UsesLoRA spec hdisc cfg A) where
  check := OptimizerSpec.usesLowRankAdapter
  sound := fun _ hchk _ _ _ _ hopt => Optimizer.UsesLoRA.of_check hopt hchk

/-- White-box certificate for continuous-time optimizer specs (`update = .gradientFlow ∨
horizon = .continuousTime`). -/
def optimizerContinuousTimeCert :
    WhiteBoxCert (fun spec : OptimizerSpec =>
      spec.update = .gradientFlow ∨ spec.horizon = .continuousTime) where
  check := OptimizerSpec.isContinuousTime
  sound := fun spec hchk => by
    unfold OptimizerSpec.isContinuousTime at hchk
    rcases Bool.or_eq_true_iff.mp hchk with hu | hh
    · exact Or.inl (beq_iff_eq.mp hu)
    · exact Or.inr (beq_iff_eq.mp hh)

/-- Composite white-box certificate matching AdamW-style optimizers (momentum + adaptive
preconditioning + weight decay). -/
def optimizerAdamWStyleCert {Z : Type*} {n : ℕ} {ps : List Shape} :
    WhiteBoxCert (fun spec : OptimizerSpec =>
      ((∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
          [MeasurableSpace (spec.StateType ps)]
          (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)),
          Optimizer.OptimizerIsDiscrete spec hdisc cfg A →
            Optimizer.UsesMomentum spec hdisc cfg A) ∧
       (∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
          [MeasurableSpace (spec.StateType ps)]
          (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)),
          Optimizer.OptimizerIsDiscrete spec hdisc cfg A →
            Optimizer.UsesAdaptivePrecond spec hdisc cfg A)) ∧
       (∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
          [MeasurableSpace (spec.StateType ps)]
          (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)),
          Optimizer.OptimizerIsDiscrete spec hdisc cfg A →
            Optimizer.UsesWeightDecay spec hdisc cfg A)) :=
  ((optimizerMomentumCert (Z := Z) (n := n) (ps := ps)).and
    (optimizerAdaptivePrecondCert (Z := Z) (n := n) (ps := ps))).and
    (optimizerWeightDecayCert (Z := Z) (n := n) (ps := ps))

end OptimizerGrammar

/-! ## 4. `Problems.TheoremFamily` Exports and Intra-Bridge Dominance -/

section TheoremFamilies

/-- Shared guarantee signature for deterministic exact white-box bridge certificates. -/
def whiteBoxSignature : GuaranteeSignature where
  observable := .bridgeTestability
  operator := .valueBound
  quantifier := .deterministic
  modality := .exact

/-- `TheoremFamily` for setup-level architecture depth-bound white-box certification. -/
def archDepthLE_theoremFamily {Y Θ U T D : Type*} [Zero T]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {ps : List Shape} {σ τ : Shape} [MeasurableSpace (Tensor ℝ σ)]
    (t : Arch ps [σ] [τ]) (k : ℕ) :
    TheoremFamily (Setup (Tensor ℝ σ) Y (Tensor ℝ τ) Θ U T D) where
  region := Region.ofModel (fun m =>
    Architecture.ArchitectureIs t m ∧ (depthLECert k).check t = true)
  conclusion := fun s => Architecture.DepthLE k t s.model
  family := .bridge
  signature := whiteBoxSignature
  proved := fun _ hs => ⟨hs.1, (depthLECert k).sound t hs.2⟩

/-- `TheoremFamily` for setup-level architecture depth-and-width white-box certification. -/
def archDepthWidth_theoremFamily {Y Θ U T D : Type*} [Zero T]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {ps : List Shape} {σ τ : Shape} [MeasurableSpace (Tensor ℝ σ)]
    (t : Arch ps [σ] [τ]) (k w : ℕ) :
    TheoremFamily (Setup (Tensor ℝ σ) Y (Tensor ℝ τ) Θ U T D) where
  region := Region.ofModel (fun m =>
    Architecture.ArchitectureIs t m ∧ (depthWidthCert k w).check t = true)
  conclusion := fun s => Architecture.DepthLE k t s.model ∧ Architecture.WidthLE w t s.model
  family := .bridge
  signature := whiteBoxSignature
  proved := fun s hs => archDepthWidth_whitebox t s.model hs.1 k w hs.2

/-- `TheoremFamily` certifying `Objective.Nonneg` via white-box `LossAtom.isNonneg`. -/
def lossAtomNonneg_theoremFamily {X Θ U T D : Type*} {O Y : Type} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    TheoremFamily (Setup X Y O Θ U T D) where
  region := Region.ofLoss (fun l =>
    ∃ atom : LossAtom O Y, Objective.LossIs atom l ∧ lossAtomNonnegCert.check atom = true)
  conclusion := fun s => Objective.Nonneg s.loss
  family := .bridge
  signature := whiteBoxSignature
  proved := fun _ hs => by
    obtain ⟨atom, hloss, hchk⟩ := hs
    exact hloss.nonneg_of_isNonneg hchk

/-- `TheoremFamily` certifying `Objective.NeverBot` via white-box `LossAtom.isNonneg`. -/
def lossAtomNonneg_neverBot_theoremFamily {X Θ U T D : Type*} {O Y : Type} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    TheoremFamily (Setup X Y O Θ U T D) where
  region := Region.ofLoss (fun l =>
    ∃ atom : LossAtom O Y, Objective.LossIs atom l ∧ lossAtomNonnegCert.check atom = true)
  conclusion := fun s => Objective.NeverBot s.loss
  family := .bridge
  signature := whiteBoxSignature
  proved := fun _ hs => by
    obtain ⟨atom, hloss, hchk⟩ := hs
    exact (hloss.nonneg_of_isNonneg hchk).neverBot

/-- `TheoremFamily` certifying `Objective.NeverBot` via white-box `LossAtom.isBounded01`. -/
def lossAtomBounded01_neverBot_theoremFamily {X Θ U T D : Type*} {O Y : Type} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    TheoremFamily (Setup X Y O Θ U T D) where
  region := Region.ofLoss (fun l =>
    ∃ atom : LossAtom O Y, Objective.LossIs atom l ∧ lossAtomBounded01Cert.check atom = true)
  conclusion := fun s => Objective.NeverBot s.loss
  family := .bridge
  signature := whiteBoxSignature
  proved := fun _ hs => by
    obtain ⟨atom, hloss, hchk⟩ := hs
    exact (hloss.bounded01_of_isBounded01 hchk).nonneg.neverBot

/-- `TheoremFamily` certifying `Objective.Bounded01` via white-box `LossAtom.isBounded01`. -/
def lossAtomBounded01_theoremFamily {X Θ U T D : Type*} {O Y : Type} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    TheoremFamily (Setup X Y O Θ U T D) where
  region := Region.ofLoss (fun l =>
    ∃ atom : LossAtom O Y, Objective.LossIs atom l ∧ lossAtomBounded01Cert.check atom = true)
  conclusion := fun s => Objective.Bounded01 s.loss
  family := .bridge
  signature := whiteBoxSignature
  proved := fun _ hs => by
    obtain ⟨atom, hloss, hchk⟩ := hs
    exact hloss.bounded01_of_isBounded01 hchk

/-- `TheoremFamily` certifying exact discrete-step determinism of any `OptimizerSpec` setup whose
white-box check `spec.isDeterministic = true` succeeds. -/
def optimizerDeterministic_theoremFamily {X Y O : Type*} {n : ℕ} {ps : List Shape}
    [MeasurableSpace X] [MeasurableSpace Y]
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)] :
    TheoremFamily (BatchSetup X Y O (TensorPack ℝ ps) (spec.StateType ps) n) where
  region := Region.ofAlgorithm (fun A =>
    Optimizer.OptimizerIs spec hdisc cfg A ∧ spec.isDeterministic = true)
  conclusion := fun s =>
    ∃ (initParamLaw : Measure (TensorPack ℝ ps))
      (fullGrad : (Fin n → X × Y) → TensorPack ℝ ps → TensorPack ℝ ps)
      (perExGrad : X × Y → TensorPack ℝ ps → TensorPack ℝ ps),
      s.algorithm = (spec.evalDiscrete hdisc cfg initParamLaw fullGrad perExGrad).toAlgorithm ∧
      Optimizer.Deterministic (spec.evalDiscrete hdisc cfg initParamLaw fullGrad perExGrad)
        (fun t d u => applyOneStep spec cfg t u (fullGrad d (spec.gradEvalPoint u)))
  family := .bridge
  signature := whiteBoxSignature
  proved := fun _ hs => by
    obtain ⟨⟨initParamLaw, fullGrad, perExGrad, hA⟩, hchk⟩ := hs
    exact ⟨initParamLaw, fullGrad, perExGrad, hA,
      Optimizer.evalDiscrete_deterministic_sound spec hdisc hchk cfg initParamLaw fullGrad
        perExGrad⟩

/-- **Intra-Bridge Dominance (White-Box Objective Hierarchy)**:
Every `isBounded01` `LossAtom` passes `isNonneg`, so the `lossAtomNonneg_neverBot_theoremFamily`
strictly subsumes `lossAtomBounded01_neverBot_theoremFamily` under kernel-checked `Dominates`. -/
theorem lossAtomNonneg_neverBot_dominates_bounded01 {X Θ U T D : Type*} {O Y : Type} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    Dominates
      (lossAtomNonneg_neverBot_theoremFamily (X := X) (Θ := Θ) (U := U) (T := T) (D := D)
        (O := O) (Y := Y)).toClaimSpec
      (lossAtomBounded01_neverBot_theoremFamily (X := X) (Θ := Θ) (U := U) (T := T) (D := D)
        (O := O) (Y := Y)).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  intro s hs
  obtain ⟨atom, hloss, hb⟩ := hs
  change atom.isBounded01 = true at hb
  have hnn : atom.isNonneg = true := by
    cases atom <;> simp [LossAtom.isBounded01, LossAtom.isNonneg] at hb ⊢
  exact ⟨atom, hloss, hnn⟩

/-- **Intra-Bridge Dominance (White-Box Architecture Depth-Width Monotonicity)**:
Checking `depth ≤ k ∧ width ≤ w` is a tighter region than checking `depth ≤ k` alone, so for the
depth-only guarantee, `archDepthLE_theoremFamily` dominates any joint depth-width family. -/
theorem archDepthLE_dominates_depthWidth_depth {Y Θ U T D : Type*} [Zero T]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {ps : List Shape} {σ τ : Shape} [MeasurableSpace (Tensor ℝ σ)]
    (t : Arch ps [σ] [τ]) (k w : ℕ) :
    Dominates
      (archDepthLE_theoremFamily (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D) t k).toClaimSpec
      { (archDepthWidth_theoremFamily (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D) t k w).toClaimSpec with
        conclusion := fun s => Architecture.DepthLE k t s.model } := by
  refine ⟨?_, fun _ _ h => h⟩
  intro s hs
  have hboth := Bool.and_eq_true_iff.mp hs.2
  exact ⟨hs.1, hboth.1⟩

end TheoremFamilies

end OpenTheory.Theorems.Bridge.WhiteBox
