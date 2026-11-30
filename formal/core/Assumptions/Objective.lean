import Assumptions.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Objective axis: the loss

Primitives on `loss : O → Y → ℝ`.

| Primitive | Meaning |
| --- | --- |
| `Bounded01` | values in `[0, 1]` (what Hoeffding, PAC-Bayes and binomial bounds need) |
| `Nonneg` | nonnegative |
| `Squared` | `(o - y)²` |
| `ZeroOne` | `0` on a correct prediction, `1` otherwise |
| `LogLoss` | `-log p(y)` for a predicted probability vector `p` (generative and classification) |
| `ConvexInOutput`, `LipschitzInOutput` | regularity in the prediction | -/

noncomputable section

namespace OpenTheory.Assumptions.Objective

variable {O Y : Type*}

def Bounded01 (loss : O → Y → ℝ) : Prop := ∀ o y, 0 ≤ loss o y ∧ loss o y ≤ 1

def Nonneg (loss : O → Y → ℝ) : Prop := ∀ o y, 0 ≤ loss o y

def Squared (loss : ℝ → ℝ → ℝ) : Prop := loss = fun o y => (o - y) ^ 2

def ZeroOne [DecidableEq Y] (loss : Y → Y → ℝ) : Prop :=
  loss = fun o y => if o = y then 0 else 1

def LogLoss (loss : (Y → ℝ) → Y → ℝ) : Prop := loss = fun p y => -Real.log (p y)

def ConvexInOutput {E : Type*} [AddCommGroup E] [Module ℝ E] (loss : E → Y → ℝ) : Prop :=
  ∀ y, ConvexOn ℝ Set.univ fun o => loss o y

def LipschitzInOutput [PseudoEMetricSpace O] (L : NNReal) (loss : O → Y → ℝ) : Prop :=
  ∀ y, LipschitzWith L fun o => loss o y

theorem Bounded01.nonneg {loss : O → Y → ℝ} (h : Bounded01 loss) : Nonneg loss :=
  fun o y => (h o y).1

theorem ZeroOne.bounded01 [DecidableEq Y] {loss : Y → Y → ℝ} (h : ZeroOne loss) :
    Bounded01 loss := by
  intro o y
  subst h
  dsimp only
  split_ifs <;> norm_num

theorem Squared.nonneg {loss : ℝ → ℝ → ℝ} (h : Squared loss) : Nonneg loss := by
  intro o y
  subst h
  positivity

end OpenTheory.Assumptions.Objective
