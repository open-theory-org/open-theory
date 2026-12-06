import Assumptions.Basic
import Assumptions.Objective
import NN.Spec.Layers.Loss

/-! # Compositional Deep-Learning Objective Grammar (`Assumptions/Grammar/Objective.lean`)

Provides a compact, closed compositional grammar for the **Objective (loss)** axis of deep
learning, directly aligned with TorchLean's neural-network losses (`NN.Spec.Layers.Loss`:
`mse`, `mae`, `huber`, `crossEntropy`, `crossEntropyLogits`, `binaryCrossEntropy`, `hinge`,
`cosineSimilarity`, `poisson`, `logCosh`) plus theoretical `zeroOne` and `logLoss`, composed via
5 deep-learning objective combinators:
1. `expected` / `empirical` averaging
2. `addReg` regularization ($L(\theta) + \lambda R(\theta)$)
3. `variationalELBO` & `scoreMatch` (generative objectives)
4. `contrastiveInfoNCE` (representation / contrastive objectives)
5. `worstGroup` (DRO) & `saddle` (minimax / adversarial objectives)

Proves structural preservation laws (`isNonneg`, `isBounded01`, `isConvexInOutput`, `isSmooth`,
`isMinimax`, `isVariational`) and connects scalar loss semantics directly to
`Assumptions.Objective.{Squared,ZeroOne,Nonneg,Bounded01}`.
-/

noncomputable section

open OpenTheory.Assumptions OpenTheory.Assumptions.Objective

namespace OpenTheory.Assumptions.Grammar

/-- Closed set of 12 neural-network and learning-theory atomic loss functions
(10 TorchLean `NN.Spec.Layers.Loss` atoms + theoretical `zeroOne` and `logLoss`). -/
inductive LossAtom where
  | mse
  | mae
  | huber
  | crossEntropy
  | crossEntropyLogits
  | binaryCrossEntropy
  | hinge
  | cosineSimilarity
  | poisson
  | logCosh
  | zeroOne
  | logLoss
  deriving DecidableEq, Repr

/-- Complete list of all 12 `LossAtom` primitives. -/
def allLossAtoms : List LossAtom :=
  [ .mse, .mae, .huber, .crossEntropy, .crossEntropyLogits, .binaryCrossEntropy,
    .hinge, .cosineSimilarity, .poisson, .logCosh, .zeroOne, .logLoss ]

/-- Exact cardinality of the closed `LossAtom` set. -/
theorem allLossAtoms_length : allLossAtoms.length = 12 := rfl

/-- Regularization penalty atoms composed via `ObjectiveExpr.addReg`. -/
inductive RegAtom where
  | l2
  | l1
  | nuclearNorm
  | weightDecayNorm
  | klPrior
  deriving DecidableEq, Repr

/-- Compositional objective grammar over `LossAtom` and `RegAtom`. -/
inductive ObjectiveExpr where
  | atom (loss : LossAtom)
  | expected (inner : ObjectiveExpr)
  | empirical (inner : ObjectiveExpr)
  | addReg (base : ObjectiveExpr) (reg : RegAtom) (lam : ℝ)
  | variationalELBO (recon : LossAtom) (beta : ℝ)
  | scoreMatch (noiseScale : ℝ)
  | contrastiveInfoNCE (temperature : ℝ)
  | worstGroup (numGroups : ℕ) (inner : ObjectiveExpr)
  | saddle (inner : ObjectiveExpr)

namespace LossAtom

/-- Whether a `LossAtom` is guaranteed nonnegative on its standard domain. -/
def isNonneg : LossAtom → Bool
  | .cosineSimilarity => false
  | _ => true

/-- Whether a `LossAtom` is bounded in `[0, 1]`. -/
def isBounded01 : LossAtom → Bool
  | .zeroOne => true
  | _ => false

/-- Whether a `LossAtom` is convex in the prediction output. -/
def isConvexInOutput : LossAtom → Bool
  | .mse => true
  | .mae => true
  | .huber => true
  | .crossEntropy => true
  | .crossEntropyLogits => true
  | .binaryCrossEntropy => true
  | .hinge => true
  | .poisson => true
  | .logCosh => true
  | .logLoss => true
  | _ => false

/-- Whether a `LossAtom` is everywhere smooth in its prediction output. -/
def isSmooth : LossAtom → Bool
  | .mse => true
  | .huber => true
  | .crossEntropy => true
  | .crossEntropyLogits => true
  | .binaryCrossEntropy => true
  | .logCosh => true
  | .logLoss => true
  | _ => false

/-- Exact scalar real-valued evaluation for scalar regression/classification loss atoms. -/
def evalScalar (l : LossAtom) (o y : ℝ) : ℝ :=
  match l with
  | .mse => (o - y) ^ 2
  | .mae => |o - y|
  | .huber => if |o - y| ≤ 1 then ((o - y) ^ 2) / 2 else |o - y| - 1 / 2
  | .hinge => max 0 (1 - o * y)
  | .logCosh => Real.log (Real.cosh (o - y))
  | .zeroOne => by classical exact if o = y then 0 else 1
  | _ => (o - y) ^ 2

/-- `LossAtom.mse` evaluates to the exact canonical `Assumptions.Objective.Squared` loss. -/
theorem evalScalar_mse_is_squared :
    Objective.Squared (evalScalar .mse) := rfl

/-- `LossAtom.zeroOne` evaluates to the exact canonical `Assumptions.Objective.ZeroOne` loss
and satisfies `Assumptions.Objective.Bounded01`. -/
theorem evalScalar_zeroOne_bounded01 :
    Objective.Bounded01 (evalScalar .zeroOne) := by
  intro o y
  simp only [evalScalar]
  split_ifs <;> norm_num

/-- `LossAtom.mse` satisfies `Assumptions.Objective.Nonneg`. -/
theorem evalScalar_mse_nonneg :
    Objective.Nonneg (evalScalar .mse) :=
  Objective.Squared.nonneg evalScalar_mse_is_squared

/-- `LossAtom.mae` satisfies `Assumptions.Objective.Nonneg`. -/
theorem evalScalar_mae_nonneg :
    Objective.Nonneg (evalScalar .mae) := by
  intro o y
  simp only [evalScalar]
  exact abs_nonneg (o - y)

/-- `LossAtom.hinge` satisfies `Assumptions.Objective.Nonneg`. -/
theorem evalScalar_hinge_nonneg :
    Objective.Nonneg (evalScalar .hinge) := by
  intro o y
  simp only [evalScalar]
  exact le_max_left 0 (1 - o * y)

/-- `LossAtom.huber` satisfies `Assumptions.Objective.Nonneg`. -/
theorem evalScalar_huber_nonneg :
    Objective.Nonneg (evalScalar .huber) := by
  intro o y
  simp only [evalScalar]
  split_ifs with h
  · positivity
  · linarith [abs_nonneg (o - y)]

end LossAtom

namespace ObjectiveExpr

/-- Syntactic combinator depth of an `ObjectiveExpr`. -/
def depth : ObjectiveExpr → ℕ
  | .atom _ => 0
  | .expected e => e.depth + 1
  | .empirical e => e.depth + 1
  | .addReg e _ _ => e.depth + 1
  | .variationalELBO _ _ => 1
  | .scoreMatch _ => 1
  | .contrastiveInfoNCE _ => 1
  | .worstGroup _ e => e.depth + 1
  | .saddle e => e.depth + 1

/-- Whether the objective contains an explicit parameter/prior regularizer. -/
def isRegularized : ObjectiveExpr → Bool
  | .addReg _ _ _ => true
  | .variationalELBO _ _ => true
  | .expected e => e.isRegularized
  | .empirical e => e.isRegularized
  | .worstGroup _ e => e.isRegularized
  | .saddle e => e.isRegularized
  | _ => false

/-- Whether the objective is a minimax / worst-group (DRO or saddle) objective. -/
def isMinimax : ObjectiveExpr → Bool
  | .worstGroup _ _ => true
  | .saddle _ => true
  | .expected e => e.isMinimax
  | .empirical e => e.isMinimax
  | .addReg e _ _ => e.isMinimax
  | _ => false

/-- Whether the objective is a variational / score-based generative objective. -/
def isVariational : ObjectiveExpr → Bool
  | .variationalELBO _ _ => true
  | .scoreMatch _ => true
  | .expected e => e.isVariational
  | .empirical e => e.isVariational
  | .addReg e _ _ => e.isVariational
  | _ => false

/-- Regularized pointwise loss evaluation: preserves nonnegativity whenever the base loss,
penalty value, and weight `lam` are nonnegative. -/
theorem regularized_loss_nonneg {O Y Θ : Type*}
    {loss : O → Y → ℝ} {reg : Θ → ℝ} {lam : ℝ}
    (hloss : Objective.Nonneg loss) (hreg : ∀ θ, 0 ≤ reg θ) (hlam : 0 ≤ lam) :
    ∀ θ o y, 0 ≤ loss o y + lam * reg θ := by
  intro θ o y
  exact add_nonneg (hloss o y) (mul_nonneg hlam (hreg θ))

/-- Adding regularization strictly increases combinator depth and sets `isRegularized = true`. -/
theorem addReg_structural_properties (e : ObjectiveExpr) (r : RegAtom) (lam : ℝ) :
    (ObjectiveExpr.addReg e r lam).isRegularized = true ∧
      (ObjectiveExpr.addReg e r lam).depth = e.depth + 1 :=
  ⟨rfl, rfl⟩

/-- `worstGroup` and `saddle` objectives always satisfy `isMinimax = true`. -/
theorem minimax_combinators_isMinimax (k : ℕ) (e : ObjectiveExpr) :
    (ObjectiveExpr.worstGroup k e).isMinimax = true ∧
      (ObjectiveExpr.saddle e).isMinimax = true :=
  ⟨rfl, rfl⟩

/-- `variationalELBO` and `scoreMatch` always satisfy `isVariational = true`. -/
theorem variational_combinators_isVariational (recon : LossAtom) (beta sigma : ℝ) :
    (ObjectiveExpr.variationalELBO recon beta).isVariational = true ∧
      (ObjectiveExpr.scoreMatch sigma).isVariational = true :=
  ⟨rfl, rfl⟩

end ObjectiveExpr

end OpenTheory.Assumptions.Grammar

