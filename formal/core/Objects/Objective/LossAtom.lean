import NN.Spec.Layers.Loss
import NN.Proofs.Analysis.Softmax
import NN.Proofs.Tensor.Euclidean
import Mathlib.Data.EReal.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Domain-Typed Atomic Loss Functions (`Objects/Objective/LossAtom.lean`)

Layer 2 (`formal/core/Objects/Objective/`) domain-indexed GADT `LossAtom : Type → Type → Type 1`
covering all 19 neural-network and statistical-learning atomic loss functions, with:

1. **Zero catch-all fallback**: every constructor indexes its exact prediction type `O` and label
   type `Y`, so exhaustive dependent pattern matching eliminates silent `_ => (o - y) ^ 2` bugs.
2. **`EReal` / `ℝ≥0∞`-safe semantics** (`evalEReal`, `evalENN`, `evalReal`): seals `Real.log 0 = 0`
   junk by returning `⊤` on boundary/support violations (`poissonDeviance` at `y < 0`,
   `binaryCrossEntropy` at boundary errors or outside `[0, 1]`, `crossEntropyProb` at `p y = 0`),
   and never returns `⊥`.
3. **Accurate structural classifiers with kernel-proved semantic soundness**:
   - `isNonneg` (`false` on raw signed TorchLean `poisson`, `true` on `poissonDeviance` and
     `tensorCosine` — with an explicit negative witness for `poisson` and `[0, 2]` proof for
     `tensorCosine`),
   - `isBounded01` (`zeroOne` and `argmaxZeroOne`),
   - `isFiniteValued`,
   - `isConvexInOutput` (backed by universal `isConvexInOutput_sound` across all 16 convex atoms,
     including `crossEntropyLogits`, `crossEntropySoftLogits`, `crossEntropyProb`, and `klDivLoss`),
   - `smoothOrder : WithTop ℕ∞`, `isC1` (`≥ C¹`, true on `huber`/`tensorHuber`), and `isSmooth`
     (`C^∞`, false on `huber`/`tensorHuber`), backed by universal `isC1_sound` / `isSmooth_sound`
     plus a formal proof that `huber` is `C¹` and NOT `C²`.
4. **Exact TorchLean spec bridges**: connects `crossEntropyLogits` and `crossEntropySoftLogits`
   to `Spec.crossEntropyLogitsSpec`, and `tensorMse`/`tensorMae`/`tensorHuber` to coordinatewise
   averages of scalar `mse`/`mae`/`huber`.
-/

noncomputable section

open Spec TorchLean MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace

namespace OpenTheory.Objects.Objective

/-- Domain-indexed closed GADT of neural-network and learning-theory atomic losses.
Every constructor fixes its exact prediction output type `O` and target label type `Y`;
no silent catch-all fallback can exist. -/
inductive LossAtom : Type → Type → Type 1 where
  -- Scalar regression / margin / likelihood (O = ℝ)
  | mse : LossAtom ℝ ℝ
  | mae : LossAtom ℝ ℝ
  | huber (δ : ℝ) (hδ : 0 < δ) : LossAtom ℝ ℝ
  | hinge : LossAtom ℝ ℝ
  | logCosh : LossAtom ℝ ℝ
  | poisson : LossAtom ℝ ℝ                         -- Raw TorchLean NLL: exp(o) - y * o (signed)
  | poissonDeviance : LossAtom ℝ ℝ                 -- Full Bregman deviance ≥ 0 on y ≥ 0, ⊤ on y < 0
  | binaryCrossEntropy : LossAtom ℝ Bool           -- Prob o ∈ [0,1] vs Bool, EReal/ℝ≥0∞-safe
  | binaryCrossEntropyLogits : LossAtom ℝ Bool     -- log(1 + exp(-s*o)) (s = ±1), C^∞ & convex
  -- Tensor-valued regression & cosine (O = Tensor ℝ s)
  | tensorMse (s : Shape) : LossAtom (Tensor ℝ s) (Tensor ℝ s)
  | tensorMae (s : Shape) : LossAtom (Tensor ℝ s) (Tensor ℝ s)
  | tensorHuber (s : Shape) (δ : ℝ) (hδ : 0 < δ) : LossAtom (Tensor ℝ s) (Tensor ℝ s)
  | tensorCosine (s : Shape) (ε : ℝ) (hε : 0 < ε) : LossAtom (Tensor ℝ s) (Tensor ℝ s)
  -- Multi-class logits & probability distributions
  | crossEntropyLogits (k : ℕ) (hk : 0 < k) : LossAtom (Tensor ℝ [k]) (Fin k)
  | crossEntropySoftLogits (k : ℕ) (hk : 0 < k) : LossAtom (Tensor ℝ [k]) (PMF (Fin k))
  | crossEntropyProb (Y : Type) : LossAtom (PMF Y) Y
  | klDivLoss (Y : Type) [MeasurableSpace Y] : LossAtom (Measure Y) (Measure Y)
  -- Discrete classification (0-1 and strict-margin logits 0-1)
  | zeroOne (Y : Type) [DecidableEq Y] : LossAtom Y Y
  | argmaxZeroOne (k : ℕ) (hk : 0 < k) : LossAtom (Tensor ℝ [k]) (Fin k)

namespace LossAtom

/-- Exact `EReal`-valued pointwise semantics of every `LossAtom`.
Zero silent fallbacks, zero `Real.log 0 = 0` junk, and never evaluates to `⊥`. -/
def evalEReal : {O Y : Type} → LossAtom O Y → O → Y → EReal
  | _, _, .mse, o, y => (((o - y) ^ 2 : ℝ) : EReal)
  | _, _, .mae, o, y => ((|o - y| : ℝ) : EReal)
  | _, _, .huber δ _, o, y =>
      ((if |o - y| ≤ δ then (o - y) ^ 2 / 2 else δ * (|o - y| - δ / 2) : ℝ) : EReal)
  | _, _, .hinge, o, y => ((max (0 : ℝ) (1 - o * y) : ℝ) : EReal)
  | _, _, .logCosh, o, y => ((Real.log (Real.cosh (o - y)) : ℝ) : EReal)
  | _, _, .poisson, o, y => ((Real.exp o - y * o : ℝ) : EReal)
  | _, _, .poissonDeviance, o, y =>
      if y < 0 then ⊤
      else if y = 0 then ((Real.exp o : ℝ) : EReal)
      else ((Real.exp o - y * o + y * Real.log y - y : ℝ) : EReal)
  | _, _, .binaryCrossEntropy, o, y =>
      if o < 0 ∨ 1 < o then ⊤
      else if o = 0 then (if y then ⊤ else 0)
      else if o = 1 then (if y then 0 else ⊤)
      else if y then ((-Real.log o : ℝ) : EReal) else ((-Real.log (1 - o) : ℝ) : EReal)
  | _, _, .binaryCrossEntropyLogits, o, y =>
      let s : ℝ := if y then 1 else -1
      ((Real.log (1 + Real.exp (-s * o)) : ℝ) : EReal)
  | _, _, .tensorMse _, o, y => ((Spec.mseSpec o y : ℝ) : EReal)
  | _, _, .tensorMae _, o, y => ((Spec.maeSpec o y : ℝ) : EReal)
  | _, _, .tensorHuber _ δ _, o, y => ((Spec.huberSpec o y δ : ℝ) : EReal)
  | _, _, .tensorCosine _ ε _, o, y => ((Spec.cosineSimilaritySpec o y ε : ℝ) : EReal)
  | _, _, .crossEntropyLogits k _, o, y =>
      ((Real.log (∑ c : Fin k, Real.exp (Tensor.getScalar o c)) - Tensor.getScalar o y : ℝ) : EReal)
  | _, _, .crossEntropySoftLogits k _, o, y =>
      let lse : ℝ := Real.log (∑ j : Fin k, Real.exp (Tensor.getScalar o j))
      ((∑ c : Fin k, (y c).toReal * (lse - Tensor.getScalar o c) : ℝ) : EReal)
  | _, _, .crossEntropyProb _, p, y =>
      if p y = 0 then ⊤ else ((-Real.log (p y).toReal : ℝ) : EReal)
  | _, _, @LossAtom.klDivLoss _ _, pred, target => (InformationTheory.klDiv target pred : EReal)
  | _, _, @LossAtom.zeroOne _ _, o, y => ((if o = y then (0 : ℝ) else 1 : ℝ) : EReal)
  | _, _, .argmaxZeroOne k _, o, y =>
      by classical
      exact ((if ∀ c : Fin k, c ≠ y → Tensor.getScalar o c < Tensor.getScalar o y
              then (0 : ℝ) else 1 : ℝ) : EReal)

/-- `ℝ≥0∞`-valued evaluation (`EReal.toENNReal`), lossless for all `isNonneg` atoms. -/
def evalENN {O Y : Type} (l : LossAtom O Y) (o : O) (y : Y) : ℝ≥0∞ :=
  (l.evalEReal o y).toENNReal

/-- `ℝ`-valued evaluation (`EReal.toReal`), lossless for all `isFiniteValued` atoms. -/
def evalReal {O Y : Type} (l : LossAtom O Y) (o : O) (y : Y) : ℝ :=
  (l.evalEReal o y).toReal

/-! ### Syntactic Structural Classifiers -/

/-- Whether the atom is guaranteed nonnegative everywhere on its domain (`false` only on raw
signed TorchLean `poisson`; `true` on `poissonDeviance` and `tensorCosine`). -/
def isNonneg : {O Y : Type} → LossAtom O Y → Bool
  | _, _, .poisson => false
  | _, _, _ => true

/-- Whether the atom takes values strictly inside `[0, 1]`. -/
def isBounded01 : {O Y : Type} → LossAtom O Y → Bool
  | _, _, @LossAtom.zeroOne _ _ => true
  | _, _, .argmaxZeroOne _ _ => true
  | _, _, _ => false

/-- Whether the atom never evaluates to `⊤` (`false` on extended-real likelihood/KL atoms). -/
def isFiniteValued : {O Y : Type} → LossAtom O Y → Bool
  | _, _, .poissonDeviance => false
  | _, _, .binaryCrossEntropy => false
  | _, _, .crossEntropyProb _ => false
  | _, _, @LossAtom.klDivLoss _ _ => false
  | _, _, _ => true

/-- Whether the atom is convex in its prediction output `o` on its effective domain. -/
def isConvexInOutput : {O Y : Type} → LossAtom O Y → Bool
  | _, _, .tensorCosine _ _ _ => false
  | _, _, @LossAtom.zeroOne _ _ => false
  | _, _, .argmaxZeroOne _ _ => false
  | _, _, _ => true

/-- Exact differentiability order (`ℕ∞ω := WithTop ℕ∞`) in the prediction output `o`:
`((⊤ : ℕ∞) : WithTop ℕ∞)` (`C^∞`) for smooth losses, `((1 : ℕ∞) : WithTop ℕ∞)` (`C¹`) for Huber,
and `((0 : ℕ∞) : WithTop ℕ∞)` otherwise. -/
def smoothOrder : {O Y : Type} → LossAtom O Y → WithTop ℕ∞
  | _, _, .mse | _, _, .logCosh | _, _, .poisson | _, _, .binaryCrossEntropyLogits
  | _, _, .tensorMse _ | _, _, .crossEntropyLogits _ _
  | _, _, .crossEntropySoftLogits _ _ => ((⊤ : ℕ∞) : WithTop ℕ∞)
  | _, _, .huber _ _ | _, _, .tensorHuber _ _ _ => ((1 : ℕ∞) : WithTop ℕ∞)
  | _, _, _ => ((0 : ℕ∞) : WithTop ℕ∞)

/-- Whether the atom is at least continuously differentiable (`C¹`) in its prediction output `o`
(`true` on `huber`/`tensorHuber` AND all `C^∞` atoms). -/
def isC1 : {O Y : Type} → LossAtom O Y → Bool
  | _, _, .mse | _, _, .logCosh | _, _, .poisson | _, _, .binaryCrossEntropyLogits
  | _, _, .tensorMse _ | _, _, .crossEntropyLogits _ _ | _, _, .crossEntropySoftLogits _ _
  | _, _, .huber _ _ | _, _, .tensorHuber _ _ _ => true
  | _, _, _ => false

/-- Whether the atom is infinitely differentiable (`C^∞`) in its prediction output `o`
(`false` on `huber`/`tensorHuber`, which are only `C¹`). -/
def isSmooth : {O Y : Type} → LossAtom O Y → Bool
  | _, _, .mse | _, _, .logCosh | _, _, .poisson | _, _, .binaryCrossEntropyLogits
  | _, _, .tensorMse _ | _, _, .crossEntropyLogits _ _
  | _, _, .crossEntropySoftLogits _ _ => true
  | _, _, _ => false

theorem isC1_of_isSmooth {O Y : Type} (l : LossAtom O Y) (h : l.isSmooth = true) :
    l.isC1 = true := by
  cases l <;> simp [isSmooth, isC1] at h ⊢

theorem smoothOrder_eq_infty_of_isSmooth {O Y : Type} (l : LossAtom O Y) (h : l.isSmooth = true) :
    l.smoothOrder = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  cases l <;> simp [isSmooth, smoothOrder] at h ⊢

theorem one_le_smoothOrder_of_isC1 {O Y : Type} (l : LossAtom O Y) (h : l.isC1 = true) :
    ((1 : ℕ∞) : WithTop ℕ∞) ≤ l.smoothOrder := by
  cases l <;> simp [isC1, smoothOrder] at h ⊢

theorem huber_isC1_not_isSmooth (δ : ℝ) (hδ : 0 < δ) :
    (LossAtom.huber δ hδ).isC1 = true ∧ (LossAtom.huber δ hδ).isSmooth = false :=
  ⟨rfl, rfl⟩

theorem tensorHuber_isC1_not_isSmooth (s : Shape) (δ : ℝ) (hδ : 0 < δ) :
    (LossAtom.tensorHuber s δ hδ).isC1 = true ∧ (LossAtom.tensorHuber s δ hδ).isSmooth = false :=
  ⟨rfl, rfl⟩

/-! ### Helper Lemmas for Scalar Huber, Log-Sum-Exp, and Tensor Reductions -/

private theorem huber_evalReal_eq (δ : ℝ) (hδ : 0 < δ) (o y : ℝ) :
    (LossAtom.huber δ hδ).evalReal o y =
      if |o - y| ≤ δ then (o - y) ^ 2 / 2 else δ * (|o - y| - δ / 2) := rfl

private theorem huber_lt_eq_evalReal (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    (if |x| < δ then |x| * |x| / 2 else δ * (|x| - δ / 2)) =
      (LossAtom.huber δ hδ).evalReal x 0 := by
  rw [huber_evalReal_eq, sub_zero]
  by_cases hlt : |x| < δ
  · have hle : |x| ≤ δ := hlt.le
    rw [ite_eq_left hlt, ite_eq_left hle, ← sq, sq_abs]
  · rw [ite_eq_right hlt]
    by_cases hle : |x| ≤ δ
    · have heq : |x| = δ := le_antisymm hle (not_lt.mp hlt)
      rw [ite_eq_left hle, heq, ← sq_abs, heq]
      ring
    · rw [ite_eq_right hle]

private theorem huber_evalReal_nonneg (δ : ℝ) (hδ : 0 < δ) (o y : ℝ) :
    0 ≤ (LossAtom.huber δ hδ).evalReal o y := by
  rw [huber_evalReal_eq]
  split_ifs with h
  · positivity
  · have hgt : δ < |o - y| := not_le.mp h
    nlinarith

private theorem hasDerivAt_huber_zero (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (fun t => (LossAtom.huber δ hδ).evalReal t 0) (max (-δ) (min δ x)) x := by
  have hfn : ∀ t : ℝ, (LossAtom.huber δ hδ).evalReal t 0 =
      if |t| ≤ δ then t ^ 2 / 2 else δ * (|t| - δ / 2) := fun t => by
    rw [huber_evalReal_eq, sub_zero]
  by_cases hgt : δ < x
  · have hder : max (-δ) (min δ x) = δ := by
      rw [min_eq_left hgt.le, max_eq_right (by linarith)]
    rw [hder]
    have heq : (fun t => (LossAtom.huber δ hδ).evalReal t 0) =ᶠ[nhds x] fun t => δ * (t - δ / 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      have ht' : δ < t := Set.mem_Ioi.mp ht
      have hpos : 0 < t := hδ.trans ht'
      have hnot : ¬ |t| ≤ δ := by rw [abs_of_pos hpos]; exact not_le.mpr ht'
      rw [hfn t, ite_eq_right hnot, abs_of_pos hpos]
    have hbase : HasDerivAt (fun t : ℝ => δ * (t - δ / 2)) δ x := by
      simpa using ((hasDerivAt_id x).sub_const (δ / 2)).const_mul δ
    exact hbase.congr_of_eventuallyEq heq
  · by_cases hlt : x < -δ
    · have hder : max (-δ) (min δ x) = -δ := by
        rw [min_eq_right (by linarith), max_eq_left hlt.le]
      rw [hder]
      have heq : (fun t => (LossAtom.huber δ hδ).evalReal t 0) =ᶠ[nhds x]
          fun t => δ * (-t - δ / 2) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        have ht' : t < -δ := Set.mem_Iio.mp ht
        have hneg : t < 0 := ht'.trans (by linarith)
        have hnot : ¬ |t| ≤ δ := by rw [abs_of_neg hneg]; linarith
        rw [hfn t, ite_eq_right hnot, abs_of_neg hneg]
      have hbase : HasDerivAt (fun t : ℝ => δ * (-t - δ / 2)) (-δ) x := by
        simpa using (((hasDerivAt_id x).neg).sub_const (δ / 2)).const_mul δ
      exact hbase.congr_of_eventuallyEq heq
    · by_cases hxδ : x = δ
      · rw [hxδ]
        have hder : max (-δ) (min δ δ) = δ := by
          rw [min_self, max_eq_right (by linarith)]
        rw [hder]
        have hleft : HasDerivWithinAt (fun t => (LossAtom.huber δ hδ).evalReal t 0) δ
            (Set.Iic δ) δ := by
          have heq : (fun t => (LossAtom.huber δ hδ).evalReal t 0) =ᶠ[nhdsWithin δ (Set.Iic δ)]
              fun t => t ^ 2 / 2 := by
            have hmem : Set.Ioi (-δ) ∈ nhds δ := Ioi_mem_nhds (by linarith)
            filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht1 ht2
            have habs : |t| ≤ δ := abs_le.mpr ⟨(Set.mem_Ioi.mp ht1).le, Set.mem_Iic.mp ht2⟩
            rw [hfn t, ite_eq_left habs]
          have hbase : HasDerivWithinAt (fun t : ℝ => t ^ 2 / 2) δ (Set.Iic δ) δ := by
            have h1 := ((hasDerivAt_pow 2 δ).div_const 2).hasDerivWithinAt (s := Set.Iic δ)
            simpa using h1
          exact hbase.congr_of_eventuallyEq heq (by rw [hfn δ, ite_eq_left (by rw [abs_of_pos hδ])])
        have hright : HasDerivWithinAt (fun t => (LossAtom.huber δ hδ).evalReal t 0) δ
            (Set.Ici δ) δ := by
          have heq : (fun t => (LossAtom.huber δ hδ).evalReal t 0) =ᶠ[nhdsWithin δ (Set.Ici δ)]
              fun t => δ * (t - δ / 2) := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have ht' : δ ≤ t := Set.mem_Ici.mp ht
            have ht0 : 0 ≤ t := hδ.le.trans ht'
            rw [hfn t]
            by_cases hle : |t| ≤ δ
            · rw [ite_eq_left hle]
              have hteq : t = δ := le_antisymm (by rwa [abs_of_nonneg ht0] at hle) ht'
              rw [hteq]; ring
            · rw [ite_eq_right hle, abs_of_nonneg ht0]
          have hbase : HasDerivWithinAt (fun t : ℝ => δ * (t - δ / 2)) δ (Set.Ici δ) δ := by
            simpa using (((hasDerivAt_id δ).sub_const (δ / 2)).const_mul δ).hasDerivWithinAt
          have hval : (LossAtom.huber δ hδ).evalReal δ 0 = δ * (δ - δ / 2) := by
            rw [hfn δ, ite_eq_left (by rw [abs_of_pos hδ])]; ring
          exact hbase.congr_of_eventuallyEq heq hval
        have hunion := hleft.union hright
        rw [Set.Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion
      · by_cases hxmδ : x = -δ
        · rw [hxmδ]
          have hder : max (-δ) (min δ (-δ)) = -δ := by
            rw [min_eq_right (by linarith), max_self]
          rw [hder]
          have hleft : HasDerivWithinAt (fun t => (LossAtom.huber δ hδ).evalReal t 0) (-δ)
              (Set.Iic (-δ)) (-δ) := by
            have heq : (fun t => (LossAtom.huber δ hδ).evalReal t 0) =ᶠ[nhdsWithin (-δ) (Set.Iic (-δ))]
                fun t => δ * (-t - δ / 2) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht' : t ≤ -δ := Set.mem_Iic.mp ht
              have ht0 : t ≤ 0 := ht'.trans (by linarith)
              rw [hfn t]
              by_cases hle : |t| ≤ δ
              · rw [ite_eq_left hle]
                have hteq : t = -δ := le_antisymm ht' (by rw [abs_of_nonpos ht0] at hle; linarith)
                rw [hteq]; ring
              · rw [ite_eq_right hle, abs_of_nonpos ht0]
            have hbase : HasDerivWithinAt (fun t : ℝ => δ * (-t - δ / 2)) (-δ)
                (Set.Iic (-δ)) (-δ) := by
              simpa using ((((hasDerivAt_id (-δ)).neg).sub_const (δ / 2)).const_mul δ).hasDerivWithinAt
            have hval : (LossAtom.huber δ hδ).evalReal (-δ) 0 = δ * (-(-δ) - δ / 2) := by
              rw [hfn (-δ), ite_eq_left (by rw [abs_neg, abs_of_pos hδ])]; ring
            exact hbase.congr_of_eventuallyEq heq hval
          have hright : HasDerivWithinAt (fun t => (LossAtom.huber δ hδ).evalReal t 0) (-δ)
              (Set.Ici (-δ)) (-δ) := by
            have heq : (fun t => (LossAtom.huber δ hδ).evalReal t 0) =ᶠ[nhdsWithin (-δ) (Set.Ici (-δ))]
                fun t => t ^ 2 / 2 := by
              have hmem : Set.Iio δ ∈ nhds (-δ) := Iio_mem_nhds (by linarith)
              filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht1 ht2
              have habs : |t| ≤ δ := abs_le.mpr ⟨Set.mem_Ici.mp ht2, (Set.mem_Iio.mp ht1).le⟩
              rw [hfn t, ite_eq_left habs]
            have hbase : HasDerivWithinAt (fun t : ℝ => t ^ 2 / 2) (-δ) (Set.Ici (-δ)) (-δ) := by
              have h1 := ((hasDerivAt_pow 2 (-δ)).div_const 2).hasDerivWithinAt (s := Set.Ici (-δ))
              convert h1 using 1
              ring
            exact hbase.congr_of_eventuallyEq heq
              (by rw [hfn (-δ), ite_eq_left (by rw [abs_neg, abs_of_pos hδ])])
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici] at hunion
          exact hasDerivWithinAt_univ.mp hunion
        · have hx_lt : x < δ := lt_of_le_of_ne (not_lt.mp hgt) hxδ
          have hx_gt : -δ < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxmδ)
          have hder : max (-δ) (min δ x) = x := by
            rw [min_eq_right hx_lt.le, max_eq_right hx_gt.le]
          rw [hder]
          have heq : (fun t => (LossAtom.huber δ hδ).evalReal t 0) =ᶠ[nhds x] fun t => t ^ 2 / 2 := by
            filter_upwards [Ioo_mem_nhds hx_gt hx_lt] with t ht
            have habs : |t| ≤ δ := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
            rw [hfn t, ite_eq_left habs]
          have hbase : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
            simpa using (hasDerivAt_pow 2 x).div_const 2
          exact hbase.congr_of_eventuallyEq heq

private theorem contDiff_one_huber_zero (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun t => (LossAtom.huber δ hδ).evalReal t 0) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_huber_zero δ hδ x).differentiableAt, ?_⟩
  have hderiv : deriv (fun t => (LossAtom.huber δ hδ).evalReal t 0) =
      fun x => max (-δ) (min δ x) :=
    funext fun x => (hasDerivAt_huber_zero δ hδ x).deriv
  rw [hderiv]
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem convexOn_huber_zero (δ : ℝ) (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (fun t => (LossAtom.huber δ hδ).evalReal t 0) := by
  have hdiff : Differentiable ℝ (fun t => (LossAtom.huber δ hδ).evalReal t 0) :=
    fun x => (hasDerivAt_huber_zero δ hδ x).differentiableAt
  have hderiv : deriv (fun t => (LossAtom.huber δ hδ).evalReal t 0) =
      fun x => max (-δ) (min δ x) :=
    funext fun x => (hasDerivAt_huber_zero δ hδ x).deriv
  have hmono : MonotoneOn (deriv (fun t => (LossAtom.huber δ hδ).evalReal t 0))
      (interior Set.univ) := by
    rw [hderiv]
    intro a _ b _ hab
    exact max_le_max le_rfl (min_le_min le_rfl hab)
  exact hmono.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn

private def tensorCoordCLM (s : Shape) (c : s.Coord) : Tensor ℝ s →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => t c
      map_add' := fun x y => TorchLean.Tensor.Internal.Rep.hAdd_apply x y c
      map_smul' := fun r t => TorchLean.Tensor.Internal.Rep.smul_apply r t c }

private def vectorCoordCLM (k : ℕ) (c : Fin k) : Tensor ℝ [k] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => Tensor.getScalar t c
      map_add' := fun x y => by
        change (TorchLean.Tensor.vectorLinearEquiv k (x + y)) c = _
        rw [map_add]; rfl
      map_smul' := fun r x => by
        change (TorchLean.Tensor.vectorLinearEquiv k (r • x)) c = _
        rw [map_smul]; rfl }

/-- Exact coordinatewise reduction of `Spec.mseSpec` to average scalar `LossAtom.mse`. -/
theorem tensorMse_eq_sum_div (s : Shape) (o y : Tensor ℝ s) :
    Spec.mseSpec o y =
      (∑ c : s.Coord, LossAtom.mse.evalReal (o c) (y c)) / (Tensor.meanDenominator s : ℝ) := by
  unfold Spec.mseSpec Tensor.meanSquaredError Tensor.meanSpec
  dsimp only
  rw [Spec.sum_spec_eq_coord_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [evalReal, evalEReal, EReal.toReal_coe, Tensor.mulSpec, Tensor.subSpec,
    Tensor.map2Spec, TorchLean.Tensor.Internal.Rep.zipWith_apply]
  ring

/-- Exact coordinatewise reduction of `Spec.maeSpec` to average scalar `LossAtom.mae`. -/
theorem tensorMae_eq_sum_div (s : Shape) (o y : Tensor ℝ s) :
    Spec.maeSpec o y =
      (∑ c : s.Coord, LossAtom.mae.evalReal (o c) (y c)) / (Tensor.meanDenominator s : ℝ) := by
  unfold Spec.maeSpec Tensor.meanSpec
  dsimp only
  rw [Spec.sum_spec_eq_coord_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [evalReal, evalEReal, EReal.toReal_coe, Tensor.absSpec, Tensor.subSpec,
    Tensor.map2Spec, Tensor.map, TorchLean.Tensor.Internal.Rep.map_apply,
    TorchLean.Tensor.Internal.Rep.zipWith_apply]
  rfl

/-- Exact coordinatewise reduction of `Spec.huberSpec` to average scalar `LossAtom.huber`. -/
theorem tensorHuber_eq_sum_div (s : Shape) (δ : ℝ) (hδ : 0 < δ) (o y : Tensor ℝ s) :
    Spec.huberSpec o y δ =
      (∑ c : s.Coord, (LossAtom.huber δ hδ).evalReal (o c) (y c)) /
        (Tensor.meanDenominator s : ℝ) := by
  unfold Spec.huberSpec Tensor.meanSpec
  dsimp only
  rw [Spec.sum_spec_eq_coord_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : (Tensor.map
      (fun x => if x < δ then x * x / 2 else δ * (x - δ / 2))
      (Tensor.absSpec (Tensor.subSpec o y))) c =
      if |o c - y c| < δ then |o c - y c| * |o c - y c| / 2 else δ * (|o c - y c| - δ / 2) := by
    simp [Tensor.map, Tensor.absSpec, Tensor.subSpec, Tensor.map2Spec]
  rw [h1, huber_lt_eq_evalReal δ hδ (o c - y c), huber_evalReal_eq, huber_evalReal_eq, sub_zero]

private theorem tensorCosine_bounds {s : Shape} {ε : ℝ} (hε : 0 < ε) (o y : Tensor ℝ s) :
    0 ≤ Spec.cosineSimilaritySpec o y ε ∧ Spec.cosineSimilaritySpec o y ε ≤ 2 := by
  unfold Spec.cosineSimilaritySpec
  dsimp only
  have hdot : Tensor.sumSpec (Tensor.mulSpec o y) = inner ℝ o y := by
    rw [Spec.sum_spec_eq_coord_sum, TorchLean.Tensor.inner_eq_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Tensor.mulSpec, Tensor.map2Spec]
  have hno : MathFunctions.sqrt (Tensor.sumSpec (Tensor.mulSpec o o)) = ‖o‖ := by
    rw [Proofs.mathfunc_sqrt_eq_rsqrt, Spec.sum_spec_eq_coord_sum,
      TorchLean.Tensor.norm_eq_sqrt_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Tensor.mulSpec, Tensor.map2Spec, TorchLean.Tensor.Internal.Rep.zipWith_apply]
    ring
  have hny : MathFunctions.sqrt (Tensor.sumSpec (Tensor.mulSpec y y)) = ‖y‖ := by
    rw [Proofs.mathfunc_sqrt_eq_rsqrt, Spec.sum_spec_eq_coord_sum,
      TorchLean.Tensor.norm_eq_sqrt_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Tensor.mulSpec, Tensor.map2Spec, TorchLean.Tensor.Internal.Rep.zipWith_apply]
    ring
  rw [hdot, hno, hny]
  set po : ℝ := if ‖o‖ > ε then ‖o‖ else ε
  set py : ℝ := if ‖y‖ > ε then ‖y‖ else ε
  have hpo_pos : 0 < po := by
    unfold po; split_ifs with h <;> linarith
  have hpy_pos : 0 < py := by
    unfold py; split_ifs with h <;> linarith
  have hpo_ge : ‖o‖ ≤ po := by
    unfold po; split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h
  have hpy_ge : ‖y‖ ≤ py := by
    unfold py; split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h
  have hdenom_pos : 0 < po * py := mul_pos hpo_pos hpy_pos
  have hcs : |inner ℝ o y| ≤ po * py := by
    calc |inner ℝ o y| ≤ ‖o‖ * ‖y‖ := abs_real_inner_le_norm o y
      _ ≤ po * py := mul_le_mul hpo_ge hpy_ge (norm_nonneg y) hpo_pos.le
  have hcs_le : inner ℝ o y ≤ po * py := (le_abs_self _).trans hcs
  have hcs_ge : -(po * py) ≤ inner ℝ o y := neg_le_of_abs_le hcs
  have hdiv_le : inner ℝ o y / (po * py) ≤ 1 := (div_le_one hdenom_pos).mpr hcs_le
  have hdiv_ge : -1 ≤ inner ℝ o y / (po * py) := by
    rw [le_div_iff₀ hdenom_pos]
    linarith
  exact ⟨by linarith, by linarith⟩

private theorem logSumExp_sub_nonneg {k : ℕ} (o : Tensor ℝ [k]) (y : Fin k) :
    0 ≤ Real.log (∑ c : Fin k, Real.exp (Tensor.getScalar o c)) - Tensor.getScalar o y := by
  have hle : Real.exp (Tensor.getScalar o y) ≤ ∑ c : Fin k, Real.exp (Tensor.getScalar o c) :=
    Finset.single_le_sum (fun c _ => (Real.exp_pos _).le) (Finset.mem_univ y)
  have hlog : Tensor.getScalar o y ≤ Real.log (∑ c : Fin k, Real.exp (Tensor.getScalar o c)) := by
    calc Tensor.getScalar o y = Real.log (Real.exp (Tensor.getScalar o y)) :=
          (Real.log_exp _).symm
      _ ≤ Real.log (∑ c : Fin k, Real.exp (Tensor.getScalar o c)) :=
          Real.log_le_log (Real.exp_pos _) hle
  linarith

private theorem convexOn_logSumExp {k : ℕ} (hk : 0 < k) :
    ConvexOn ℝ Set.univ (fun o : Tensor ℝ [k] =>
      Real.log (∑ c : Fin k, Real.exp (Tensor.getScalar o c))) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  set A : ℝ := ∑ c : Fin k, Real.exp (Tensor.getScalar u c)
  set B : ℝ := ∑ c : Fin k, Real.exp (Tensor.getScalar v c)
  have hA : 0 < A := Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
  have hB : 0 < B := Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
  have hAB : 0 < A ^ a * B ^ b := mul_pos (Real.rpow_pos_of_pos hA a) (Real.rpow_pos_of_pos hB b)
  have hlin : ∀ c : Fin k,
      Tensor.getScalar (a • u + b • v) c =
        a * Tensor.getScalar u c + b * Tensor.getScalar v c := fun c => by
    change (TorchLean.Tensor.vectorLinearEquiv k (a • u + b • v)) c = _
    rw [map_add, map_smul, map_smul]; rfl
  have hsum_le : ∑ c : Fin k, Real.exp (Tensor.getScalar (a • u + b • v) c) ≤ A ^ a * B ^ b := by
    have hterm : ∀ c : Fin k,
        Real.exp (Tensor.getScalar (a • u + b • v) c) / (A ^ a * B ^ b) ≤
          a * (Real.exp (Tensor.getScalar u c) / A) +
            b * (Real.exp (Tensor.getScalar v c) / B) := by
      intro c
      have hpu : 0 ≤ Real.exp (Tensor.getScalar u c) / A := div_nonneg (Real.exp_pos _).le hA.le
      have hpv : 0 ≤ Real.exp (Tensor.getScalar v c) / B := div_nonneg (Real.exp_pos _).le hB.le
      have hgm := Real.geom_mean_le_arith_mean2_weighted ha hb hpu hpv hab
      have hrew : Real.exp (Tensor.getScalar (a • u + b • v) c) / (A ^ a * B ^ b) =
          (Real.exp (Tensor.getScalar u c) / A) ^ a *
            (Real.exp (Tensor.getScalar v c) / B) ^ b := by
        rw [hlin c, Real.exp_add, Real.div_rpow (Real.exp_pos _).le hA.le,
          Real.div_rpow (Real.exp_pos _).le hB.le,
          ← Real.exp_mul, ← Real.exp_mul, mul_comm (Tensor.getScalar u c) a,
          mul_comm (Tensor.getScalar v c) b, div_mul_div_comm]
      rw [hrew]
      exact hgm
    have hdiv : (∑ c : Fin k, Real.exp (Tensor.getScalar (a • u + b • v) c)) / (A ^ a * B ^ b) ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ c : Fin k, Real.exp (Tensor.getScalar (a • u + b • v) c) / (A ^ a * B ^ b)
          ≤ ∑ c : Fin k, (a * (Real.exp (Tensor.getScalar u c) / A) +
              b * (Real.exp (Tensor.getScalar v c) / B)) := Finset.sum_le_sum fun c _ => hterm c
        _ = a * ((∑ c : Fin k, Real.exp (Tensor.getScalar u c)) / A) +
              b * ((∑ c : Fin k, Real.exp (Tensor.getScalar v c)) / B) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.sum_div, ← Finset.sum_div]
        _ = a * 1 + b * 1 := by rw [div_self hA.ne', div_self hB.ne']
        _ = 1 := by linarith
    exact (div_le_one hAB).mp hdiv
  have hsum_pos : 0 < ∑ c : Fin k, Real.exp (Tensor.getScalar (a • u + b • v) c) :=
    Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
  calc Real.log (∑ c : Fin k, Real.exp (Tensor.getScalar (a • u + b • v) c))
      ≤ Real.log (A ^ a * B ^ b) := Real.log_le_log hsum_pos hsum_le
    _ = a * Real.log A + b * Real.log B := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hA a).ne' (Real.rpow_pos_of_pos hB b).ne',
          Real.log_rpow hA, Real.log_rpow hB]

private theorem convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ S, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x => ∑ i ∈ S, f i x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => (hf i hi).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab

private theorem convexOn_smul_nonneg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x => c * f x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have h := hf.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith

/-! ### Mandatory Kernel-Proved Soundness Theorems -/

/-- No `LossAtom` ever evaluates to `⊥`. -/
theorem evalEReal_ne_bot {O Y : Type} (l : LossAtom O Y) (o : O) (y : Y) :
    l.evalEReal o y ≠ ⊥ := by
  cases l with
  | mse => exact EReal.coe_ne_bot _
  | mae => exact EReal.coe_ne_bot _
  | huber δ hδ => exact EReal.coe_ne_bot _
  | hinge => exact EReal.coe_ne_bot _
  | logCosh => exact EReal.coe_ne_bot _
  | poisson => exact EReal.coe_ne_bot _
  | poissonDeviance =>
      simp only [evalEReal]
      split_ifs
      · exact top_ne_bot
      · exact EReal.coe_ne_bot _
      · exact EReal.coe_ne_bot _
  | binaryCrossEntropy =>
      simp only [evalEReal]
      split_ifs
      · exact top_ne_bot
      · exact top_ne_bot
      · exact EReal.zero_ne_bot
      · exact EReal.zero_ne_bot
      · exact top_ne_bot
      · exact EReal.coe_ne_bot _
      · exact EReal.coe_ne_bot _
  | binaryCrossEntropyLogits => exact EReal.coe_ne_bot _
  | tensorMse s => exact EReal.coe_ne_bot _
  | tensorMae s => exact EReal.coe_ne_bot _
  | tensorHuber s δ hδ => exact EReal.coe_ne_bot _
  | tensorCosine s ε hε => exact EReal.coe_ne_bot _
  | crossEntropyLogits k hk => exact EReal.coe_ne_bot _
  | crossEntropySoftLogits k hk => exact EReal.coe_ne_bot _
  | crossEntropyProb Y =>
      simp only [evalEReal]
      split_ifs
      · exact top_ne_bot
      · exact EReal.coe_ne_bot _
  | klDivLoss Y =>
      simp only [evalEReal]
      exact EReal.coe_ennreal_ne_bot _
  | zeroOne Y => exact EReal.coe_ne_bot _
  | argmaxZeroOne k hk => exact EReal.coe_ne_bot _

/-- Soundness of `isNonneg`: every atom with `isNonneg = true` evaluates to `≥ 0` everywhere. -/
theorem evalEReal_nonneg_of_isNonneg {O Y : Type} (l : LossAtom O Y) (h : l.isNonneg = true)
    (o : O) (y : Y) : 0 ≤ l.evalEReal o y := by
  cases l with
  | mse =>
      exact EReal.coe_nonneg.mpr (sq_nonneg _)
  | mae =>
      exact EReal.coe_nonneg.mpr (abs_nonneg _)
  | huber δ hδ =>
      exact EReal.coe_nonneg.mpr (huber_evalReal_nonneg δ hδ o y)
  | hinge =>
      exact EReal.coe_nonneg.mpr (le_max_left 0 _)
  | logCosh =>
      exact EReal.coe_nonneg.mpr (Real.log_nonneg (Real.one_le_cosh _))
  | poisson =>
      simp [isNonneg] at h
  | poissonDeviance =>
      simp only [evalEReal]
      split_ifs with hlt heq
      · exact le_top
      · exact EReal.coe_nonneg.mpr (Real.exp_pos o).le
      · have hypos : 0 < y := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        refine EReal.coe_nonneg.mpr ?_
        have hstep := Real.add_one_le_exp (o - Real.log y)
        have hexp : y * Real.exp (o - Real.log y) = Real.exp o := by
          rw [Real.exp_sub, Real.exp_log hypos, mul_div_cancel₀ _ hypos.ne']
        have hmul := mul_le_mul_of_nonneg_left hstep hypos.le
        rw [hexp] at hmul
        linarith
  | binaryCrossEntropy =>
      simp only [evalEReal]
      split_ifs with h_out h0 hy1 h1 hy2 hy3
      · exact le_top
      · exact le_top
      · exact le_rfl
      · exact le_rfl
      · exact le_top
      · have ho0 : 0 ≤ o := not_lt.mp (fun hlt => h_out (Or.inl hlt))
        have ho1 : o ≤ 1 := not_lt.mp (fun hgt => h_out (Or.inr hgt))
        have hopos : 0 < o := lt_of_le_of_ne ho0 (Ne.symm h0)
        exact EReal.coe_nonneg.mpr (neg_nonneg.mpr (Real.log_nonpos hopos.le ho1))
      · have ho0 : 0 ≤ o := not_lt.mp (fun hlt => h_out (Or.inl hlt))
        have ho1 : o ≤ 1 := not_lt.mp (fun hgt => h_out (Or.inr hgt))
        have h1mo : 0 ≤ 1 - o := by linarith
        exact EReal.coe_nonneg.mpr (neg_nonneg.mpr (Real.log_nonpos h1mo (by linarith)))
  | binaryCrossEntropyLogits =>
      simp only [evalEReal]
      refine EReal.coe_nonneg.mpr (Real.log_nonneg ?_)
      linarith [Real.exp_pos (-(if y then (1 : ℝ) else -1) * o)]
  | tensorMse s =>
      simp only [evalEReal, tensorMse_eq_sum_div]
      refine EReal.coe_nonneg.mpr (div_nonneg ?_ (Nat.cast_nonneg _))
      exact Finset.sum_nonneg fun c _ => by
        simp only [evalReal, evalEReal, EReal.toReal_coe]
        exact sq_nonneg _
  | tensorMae s =>
      simp only [evalEReal, tensorMae_eq_sum_div]
      refine EReal.coe_nonneg.mpr (div_nonneg ?_ (Nat.cast_nonneg _))
      exact Finset.sum_nonneg fun c _ => by
        simp only [evalReal, evalEReal, EReal.toReal_coe]
        exact abs_nonneg _
  | tensorHuber s δ hδ =>
      simp only [evalEReal, tensorHuber_eq_sum_div s δ hδ]
      refine EReal.coe_nonneg.mpr (div_nonneg ?_ (Nat.cast_nonneg _))
      exact Finset.sum_nonneg fun c _ => huber_evalReal_nonneg δ hδ (o c) (y c)
  | tensorCosine s ε hε =>
      exact EReal.coe_nonneg.mpr (tensorCosine_bounds hε o y).1
  | crossEntropyLogits k hk =>
      exact EReal.coe_nonneg.mpr (logSumExp_sub_nonneg o y)
  | crossEntropySoftLogits k hk =>
      simp only [evalEReal]
      refine EReal.coe_nonneg.mpr (Finset.sum_nonneg fun c _ => ?_)
      exact mul_nonneg ENNReal.toReal_nonneg (logSumExp_sub_nonneg o c)
  | crossEntropyProb Y =>
      simp only [evalEReal]
      split_ifs with h0
      · exact le_top
      · have hle1 : (o y).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one o y)
        exact EReal.coe_nonneg.mpr (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hle1))
  | klDivLoss Y =>
      simp only [evalEReal]
      exact EReal.coe_ennreal_nonneg _
  | zeroOne Y =>
      simp only [evalEReal]
      split_ifs <;> norm_num
  | argmaxZeroOne k hk =>
      simp only [evalEReal]
      split_ifs <;> norm_num

/-- Sharpness witness for `isNonneg`: raw TorchLean `poisson` (`exp(o) - y * o`) is strictly
negative at `(o, y) = (1, 4)`, confirming `poisson.isNonneg = false` (unlike `poissonDeviance`). -/
theorem not_isNonneg_poisson_witness :
    ∃ o y : ℝ, LossAtom.poisson.evalEReal o y < 0 := by
  refine ⟨1, 4, ?_⟩
  simp only [evalEReal]
  have hzero : (0 : EReal) = ((0 : ℝ) : EReal) := rfl
  rw [hzero, EReal.coe_lt_coe_iff]
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  linarith

/-- Lossless round-trip into `ℝ≥0∞` for every `isNonneg` atom. -/
theorem evalENN_coe_eq_of_isNonneg {O Y : Type} (l : LossAtom O Y) (h : l.isNonneg = true)
    (o : O) (y : Y) : ((l.evalENN o y : ℝ≥0∞) : EReal) = l.evalEReal o y :=
  EReal.coe_toENNReal (evalEReal_nonneg_of_isNonneg l h o y)

/-- Nonnegativity of `evalReal` for every `isNonneg` atom. -/
theorem evalReal_nonneg_of_isNonneg {O Y : Type} (l : LossAtom O Y) (h : l.isNonneg = true)
    (o : O) (y : Y) : 0 ≤ l.evalReal o y :=
  EReal.toReal_nonneg (evalEReal_nonneg_of_isNonneg l h o y)

/-- `tensorCosine` lies in `[0, 2]` for every `ε > 0` (fixing the legacy inverted flag). -/
theorem evalReal_tensorCosine_mem_Icc (s : Shape) (ε : ℝ) (hε : 0 < ε) (o y : Tensor ℝ s) :
    0 ≤ (LossAtom.tensorCosine s ε hε).evalReal o y ∧
      (LossAtom.tensorCosine s ε hε).evalReal o y ≤ 2 := by
  simpa only [evalReal, evalEReal, EReal.toReal_coe] using tensorCosine_bounds hε o y

/-- Soundness of `isBounded01` in `ℝ`: every bounded-`[0, 1]` atom satisfies `0 ≤ evalReal ≤ 1`. -/
theorem evalReal_bounded01_of_isBounded01 {O Y : Type} (l : LossAtom O Y) (h : l.isBounded01 = true)
    (o : O) (y : Y) : 0 ≤ l.evalReal o y ∧ l.evalReal o y ≤ 1 := by
  cases l with
  | zeroOne Y =>
      simp only [evalReal, evalEReal, EReal.toReal_coe]
      split_ifs <;> norm_num
  | argmaxZeroOne k hk =>
      simp only [evalReal, evalEReal, EReal.toReal_coe]
      split_ifs <;> norm_num
  | _ => simp [isBounded01] at h

/-- Soundness of `isBounded01` in `ℝ≥0∞`: every bounded-`[0, 1]` atom satisfies `evalENN ≤ 1`. -/
theorem evalENN_le_one_of_isBounded01 {O Y : Type} (l : LossAtom O Y) (h : l.isBounded01 = true)
    (o : O) (y : Y) : l.evalENN o y ≤ 1 := by
  cases l with
  | zeroOne Y =>
      simp only [evalENN, evalEReal, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
        EReal.toReal_coe]
      split_ifs <;> simp
  | argmaxZeroOne k hk =>
      simp only [evalENN, evalEReal, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
        EReal.toReal_coe]
      split_ifs <;> simp
  | _ => simp [isBounded01] at h

/-- Soundness of `isFiniteValued`: every finite-valued atom never returns `⊤`. -/
theorem evalEReal_ne_top_of_isFiniteValued {O Y : Type} (l : LossAtom O Y)
    (h : l.isFiniteValued = true) (o : O) (y : Y) : l.evalEReal o y ≠ ⊤ := by
  cases l <;> (simp only [isFiniteValued, evalEReal] at h ⊢; first | contradiction | exact EReal.coe_ne_top _)

/-- Lossless round-trip into `ℝ` for every `isFiniteValued` atom. -/
theorem evalReal_coe_eq_of_isFiniteValued {O Y : Type} (l : LossAtom O Y)
    (h : l.isFiniteValued = true) (o : O) (y : Y) :
    ((l.evalReal o y : ℝ) : EReal) = l.evalEReal o y :=
  EReal.coe_toReal (evalEReal_ne_top_of_isFiniteValued l h o y) (evalEReal_ne_bot l o y)

/-- Agreement of `evalENN` and `ENNReal.ofReal ∘ evalReal` on finite-valued atoms. -/
theorem evalENN_eq_ofReal_evalReal {O Y : Type} (l : LossAtom O Y)
    (hfin : l.isFiniteValued = true) (o : O) (y : Y) :
    l.evalENN o y = ENNReal.ofReal (l.evalReal o y) :=
  EReal.toENNReal_of_ne_top (evalEReal_ne_top_of_isFiniteValued l hfin o y)

/-! ### Convexity Soundness (`isConvexInOutput`) -/

private theorem convexOn_abs : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ => ?_⟩
  simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
    abs_add_le (a * u) (b * v)

private theorem convexOn_logCosh_base : ConvexOn ℝ Set.univ (fun x : ℝ => Real.log (Real.cosh x)) := by
  have hhas : ∀ x : ℝ, HasDerivAt (fun t => Real.log (Real.cosh t)) (Real.sinh x / Real.cosh x) x :=
    fun x => (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  have hdiff : Differentiable ℝ (fun t : ℝ => Real.log (Real.cosh t)) :=
    fun x => (hhas x).differentiableAt
  have hderiv : deriv (fun t : ℝ => Real.log (Real.cosh t)) = fun x => Real.sinh x / Real.cosh x :=
    funext fun x => (hhas x).deriv
  have hderiv2 : ∀ x : ℝ, HasDerivAt (fun t => Real.sinh t / Real.cosh t)
      (1 / Real.cosh x ^ 2) x := by
    intro x
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    convert h using 1
    have hcs := Real.cosh_sq_sub_sinh_sq x
    field_simp [(Real.cosh_pos x).ne']
    nlinarith
  have hmono : MonotoneOn (deriv (fun t : ℝ => Real.log (Real.cosh t))) (interior Set.univ) := by
    rw [hderiv, interior_univ]
    exact (monotone_of_deriv_nonneg (fun x => (hderiv2 x).differentiableAt) fun x => by
      rw [(hderiv2 x).deriv]; positivity).monotoneOn Set.univ
  exact hmono.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn hdiff.differentiableOn

private theorem convexOn_softplus (s : ℝ) :
    ConvexOn ℝ Set.univ (fun o : ℝ => Real.log (1 + Real.exp (-s * o))) := by
  have hpos : ∀ t : ℝ, 0 < 1 + Real.exp (-s * t) := fun t => by linarith [Real.exp_pos (-s * t)]
  have hhas1 : ∀ x : ℝ, HasDerivAt (fun t => Real.log (1 + Real.exp (-s * t)))
      ((-s * Real.exp (-s * x)) / (1 + Real.exp (-s * x))) x := by
    intro x
    have he : HasDerivAt (fun t : ℝ => 1 + Real.exp (-s * t)) (-s * Real.exp (-s * x)) x := by
      have h1 := ((hasDerivAt_id x).const_mul (-s)).exp
      simpa [mul_comm] using h1.const_add 1
    exact he.log (hpos x).ne'
  have hdiff : Differentiable ℝ (fun t : ℝ => Real.log (1 + Real.exp (-s * t))) :=
    fun x => (hhas1 x).differentiableAt
  have hderiv : deriv (fun t : ℝ => Real.log (1 + Real.exp (-s * t))) =
      fun x => (-s * Real.exp (-s * x)) / (1 + Real.exp (-s * x)) :=
    funext fun x => (hhas1 x).deriv
  have hhas2 : ∀ x : ℝ, HasDerivAt (fun t => (-s * Real.exp (-s * t)) / (1 + Real.exp (-s * t)))
      (s ^ 2 * Real.exp (-s * x) / (1 + Real.exp (-s * x)) ^ 2) x := by
    intro x
    have he : HasDerivAt (fun t : ℝ => Real.exp (-s * t)) (-s * Real.exp (-s * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-s)).exp
    have hnum : HasDerivAt (fun t : ℝ => -s * Real.exp (-s * t))
        (-s * (-s * Real.exp (-s * x))) x := he.const_mul (-s)
    have hden : HasDerivAt (fun t : ℝ => 1 + Real.exp (-s * t)) (-s * Real.exp (-s * x)) x :=
      he.const_add 1
    have hdiv := hnum.div hden (hpos x).ne'
    convert hdiv using 1
    ring
  have hmono : MonotoneOn (deriv (fun t : ℝ => Real.log (1 + Real.exp (-s * t))))
      (interior Set.univ) := by
    rw [hderiv, interior_univ]
    exact (monotone_of_deriv_nonneg (fun x => (hhas2 x).differentiableAt) fun x => by
      rw [(hhas2 x).deriv]; positivity).monotoneOn Set.univ
  exact hmono.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn hdiff.differentiableOn

private theorem convexOn_comp_sub_const {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun o => f (o - y)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have hsub : a * u + b * v - y = a * (u - y) + b * (v - y) := by
    calc a * u + b * v - y = a * u + b * v - (a + b) * y := by rw [hab, one_mul]
      _ = a * (u - y) + b * (v - y) := by ring
  simpa only [smul_eq_mul, hsub] using hf.2 (Set.mem_univ (u - y)) (Set.mem_univ (v - y)) ha hb hab

theorem evalReal_convex_mse (y : ℝ) :
    ConvexOn ℝ Set.univ (fun o => LossAtom.mse.evalReal o y) := by
  have hfun : (fun o => LossAtom.mse.evalReal o y) = fun o => (o - y) ^ 2 := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  have hsq : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := by
    simpa using (even_two.convexOn_pow (𝕜 := ℝ))
  exact convexOn_comp_sub_const hsq y

theorem evalReal_convex_mae (y : ℝ) :
    ConvexOn ℝ Set.univ (fun o => LossAtom.mae.evalReal o y) := by
  have hfun : (fun o => LossAtom.mae.evalReal o y) = fun o => |o - y| := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  exact convexOn_comp_sub_const convexOn_abs y

theorem evalReal_convex_huber (δ : ℝ) (hδ : 0 < δ) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun o => (LossAtom.huber δ hδ).evalReal o y) := by
  have hfun : (fun o => (LossAtom.huber δ hδ).evalReal o y) =
      fun o => (LossAtom.huber δ hδ).evalReal (o - y) 0 := by
    funext o; simp [huber_evalReal_eq]
  rw [hfun]
  exact convexOn_comp_sub_const (convexOn_huber_zero δ hδ) y

theorem evalReal_convex_hinge (y : ℝ) :
    ConvexOn ℝ Set.univ (fun o => LossAtom.hinge.evalReal o y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [evalReal, evalEReal, EReal.toReal_coe, smul_eq_mul]
  apply max_le
  · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
  · have hlin : 1 - (a * u + b * v) * y = a * (1 - u * y) + b * (1 - v * y) := by
      calc 1 - (a * u + b * v) * y = (a + b) * 1 - (a * u + b * v) * y := by rw [hab, one_mul]
        _ = a * (1 - u * y) + b * (1 - v * y) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

theorem evalReal_convex_logCosh (y : ℝ) :
    ConvexOn ℝ Set.univ (fun o => LossAtom.logCosh.evalReal o y) := by
  have hfun : (fun o => LossAtom.logCosh.evalReal o y) = fun o => Real.log (Real.cosh (o - y)) := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  exact convexOn_comp_sub_const convexOn_logCosh_base y

theorem evalReal_convex_poisson (y : ℝ) :
    ConvexOn ℝ Set.univ (fun o => LossAtom.poisson.evalReal o y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [evalReal, evalEReal, EReal.toReal_coe, smul_eq_mul]
  have hexp := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hexp
  linarith

/-- `poissonDeviance` is convex in `o` for every valid nonnegative target `y ≥ 0`. -/
theorem evalReal_convex_poissonDeviance_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    ConvexOn ℝ Set.univ (fun o => LossAtom.poissonDeviance.evalReal o y) := by
  by_cases hy0 : y = 0
  · subst hy0
    have hfun : (fun o => LossAtom.poissonDeviance.evalReal o 0) = Real.exp := by
      funext o; simp only [evalReal, evalEReal, lt_irrefl, ↓reduceIte, EReal.toReal_coe]
    rw [hfun]
    exact convexOn_exp
  · have hnot : ¬ y < 0 := not_lt.mpr hy
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    simp only [evalReal, evalEReal, ite_eq_right hnot, ite_eq_right hy0, EReal.toReal_coe,
      smul_eq_mul]
    have hexp := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    simp only [smul_eq_mul] at hexp
    have hconst : (a + b) * (y * Real.log y - y) = y * Real.log y - y := by rw [hab, one_mul]
    linarith

/-- `binaryCrossEntropy` is convex on its interior probability domain `(0, 1)`. -/
theorem evalReal_convex_binaryCrossEntropy_Ioo (y : Bool) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun o => LossAtom.binaryCrossEntropy.evalReal o y) := by
  have hlog : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => -Real.log t) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  cases y with
  | true =>
      have hconv : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun o : ℝ => -Real.log o) :=
        hlog.subset (fun x hx => hx.1) (convex_Ioo 0 1)
      refine hconv.congr fun o ho => ?_
      have hnot : ¬ (o < 0 ∨ 1 < o) := by push Not; exact ⟨ho.1.le, ho.2.le⟩
      simp only [evalReal, evalEReal, ite_eq_right hnot, ite_eq_right ho.1.ne',
        ite_eq_right ho.2.ne, ↓reduceIte, EReal.toReal_coe]
  | false =>
      have hconv : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun o : ℝ => -Real.log (1 - o)) := by
        refine ⟨convex_Ioo 0 1, fun u hu v hv a b ha hb hab => ?_⟩
        have h1 : 1 - (a * u + b * v) = a * (1 - u) + b * (1 - v) := by
          calc 1 - (a * u + b * v) = (a + b) * 1 - (a * u + b * v) := by rw [hab, one_mul]
            _ = a * (1 - u) + b * (1 - v) := by ring
        simpa only [smul_eq_mul, h1] using
          hlog.2 (show 0 < 1 - u by linarith [hu.2]) (show 0 < 1 - v by linarith [hv.2]) ha hb hab
      refine hconv.congr fun o ho => ?_
      have hnot : ¬ (o < 0 ∨ 1 < o) := by push Not; exact ⟨ho.1.le, ho.2.le⟩
      simp only [evalReal, evalEReal, ite_eq_right hnot, ite_eq_right ho.1.ne',
        ite_eq_right ho.2.ne, Bool.false_eq_true, ↓reduceIte, EReal.toReal_coe]

/-- Convexity soundness for `binaryCrossEntropyLogits`. -/
theorem evalReal_convex_binaryCrossEntropyLogits (y : Bool) :
    ConvexOn ℝ Set.univ (fun o => LossAtom.binaryCrossEntropyLogits.evalReal o y) := by
  have hfun : (fun o => LossAtom.binaryCrossEntropyLogits.evalReal o y) =
      fun o => Real.log (1 + Real.exp (-(if y then (1 : ℝ) else -1) * o)) := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  exact convexOn_softplus (if y then 1 else -1)

/-- Convexity soundness for `crossEntropyLogits`. -/
theorem evalReal_convex_crossEntropyLogits {k : ℕ} (hk : 0 < k) (y : Fin k) :
    ConvexOn ℝ Set.univ (fun o : Tensor ℝ [k] => (LossAtom.crossEntropyLogits k hk).evalReal o y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [evalReal, evalEReal, EReal.toReal_coe, smul_eq_mul]
  have hlse := (convexOn_logSumExp hk).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hlse
  have hcoord : Tensor.getScalar (a • u + b • v) y =
      a * Tensor.getScalar u y + b * Tensor.getScalar v y := by
    change (TorchLean.Tensor.vectorLinearEquiv k (a • u + b • v)) y = _
    rw [map_add, map_smul, map_smul]; rfl
  rw [hcoord]
  linarith

/-- Convexity soundness for `crossEntropySoftLogits`. -/
theorem evalReal_convex_crossEntropySoftLogits {k : ℕ} (hk : 0 < k) (y : PMF (Fin k)) :
    ConvexOn ℝ Set.univ
      (fun o : Tensor ℝ [k] => (LossAtom.crossEntropySoftLogits k hk).evalReal o y) := by
  have hfun : (fun o : Tensor ℝ [k] => (LossAtom.crossEntropySoftLogits k hk).evalReal o y) =
      fun o => ∑ c : Fin k, (y c).toReal * (LossAtom.crossEntropyLogits k hk).evalReal o c := by
    funext o
    simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  exact convexOn_finset_sum fun c _ =>
    convexOn_smul_nonneg (evalReal_convex_crossEntropyLogits hk c) (ENNReal.toReal_nonneg (a := y c))

private theorem convexOn_tensor_coord_comp {s : Shape} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (y : Tensor ℝ s) (c : s.Coord) :
    ConvexOn ℝ Set.univ (fun o : Tensor ℝ s => f (o c - y c)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have hcoord : (a • u + b • v) c = a * u c + b * v c := by
    rw [TorchLean.Tensor.Internal.Rep.hAdd_apply,
      TorchLean.Tensor.Internal.Rep.smul_apply, TorchLean.Tensor.Internal.Rep.smul_apply]
    simp only [smul_eq_mul]
  have hsub : (a • u + b • v) c - y c = a * (u c - y c) + b * (v c - y c) := by
    rw [hcoord]
    calc a * u c + b * v c - y c = a * u c + b * v c - (a + b) * y c := by rw [hab, one_mul]
      _ = a * (u c - y c) + b * (v c - y c) := by ring
  simpa only [smul_eq_mul, hsub] using
    hf.2 (Set.mem_univ (u c - y c)) (Set.mem_univ (v c - y c)) ha hb hab

/-- Convexity soundness for `tensorMse`. -/
theorem evalReal_convex_tensorMse (s : Shape) (y : Tensor ℝ s) :
    ConvexOn ℝ Set.univ (fun o : Tensor ℝ s => (LossAtom.tensorMse s).evalReal o y) := by
  have hfun : (fun o : Tensor ℝ s => (LossAtom.tensorMse s).evalReal o y) =
      fun o => (Tensor.meanDenominator s : ℝ)⁻¹ * ∑ c : s.Coord, (o c - y c) ^ 2 := by
    funext o
    simp only [evalReal, evalEReal, EReal.toReal_coe, tensorMse_eq_sum_div, div_eq_inv_mul]
  rw [hfun]
  have hsq : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := by
    simpa using (even_two.convexOn_pow (𝕜 := ℝ))
  exact convexOn_smul_nonneg
    (convexOn_finset_sum fun c _ => convexOn_tensor_coord_comp hsq y c)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Convexity soundness for `tensorMae`. -/
theorem evalReal_convex_tensorMae (s : Shape) (y : Tensor ℝ s) :
    ConvexOn ℝ Set.univ (fun o : Tensor ℝ s => (LossAtom.tensorMae s).evalReal o y) := by
  have hfun : (fun o : Tensor ℝ s => (LossAtom.tensorMae s).evalReal o y) =
      fun o => (Tensor.meanDenominator s : ℝ)⁻¹ * ∑ c : s.Coord, |o c - y c| := by
    funext o
    simp only [evalReal, evalEReal, EReal.toReal_coe, tensorMae_eq_sum_div, div_eq_inv_mul]
  rw [hfun]
  exact convexOn_smul_nonneg
    (convexOn_finset_sum fun c _ => convexOn_tensor_coord_comp convexOn_abs y c)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Convexity soundness for `tensorHuber`. -/
theorem evalReal_convex_tensorHuber (s : Shape) (δ : ℝ) (hδ : 0 < δ) (y : Tensor ℝ s) :
    ConvexOn ℝ Set.univ (fun o : Tensor ℝ s => (LossAtom.tensorHuber s δ hδ).evalReal o y) := by
  have hfun : (fun o : Tensor ℝ s => (LossAtom.tensorHuber s δ hδ).evalReal o y) =
      fun o => (Tensor.meanDenominator s : ℝ)⁻¹ *
        ∑ c : s.Coord, (LossAtom.huber δ hδ).evalReal (o c - y c) 0 := by
    funext o
    simp only [evalReal, evalEReal, EReal.toReal_coe, tensorHuber_eq_sum_div s δ hδ, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp
  rw [hfun]
  exact convexOn_smul_nonneg
    (convexOn_finset_sum fun c _ => convexOn_tensor_coord_comp (convexOn_huber_zero δ hδ) y c)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Convexity soundness for `crossEntropyProb` on mixtures of `PMF`s in `ℝ≥0∞`. -/
theorem evalENN_convex_crossEntropyProb {Y : Type} (y : Y) (p q r : PMF Y)
    {a b : ℝ≥0} (hab : a + b = 1) (hr : r y = (a : ℝ≥0∞) * p y + (b : ℝ≥0∞) * q y) :
    (LossAtom.crossEntropyProb Y).evalENN r y ≤
      (a : ℝ≥0∞) * (LossAtom.crossEntropyProb Y).evalENN p y +
        (b : ℝ≥0∞) * (LossAtom.crossEntropyProb Y).evalENN q y := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by simpa using hab
    subst hb1
    simp only [ENNReal.coe_zero, zero_mul, zero_add, ENNReal.coe_one, one_mul] at hr ⊢
    simp [evalENN, evalEReal, hr]
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by simpa using hab
      subst ha1
      simp only [ENNReal.coe_zero, zero_mul, add_zero, ENNReal.coe_one, one_mul] at hr ⊢
      simp [evalENN, evalEReal, hr]
    · by_cases hp0 : p y = 0
      · have htop : (LossAtom.crossEntropyProb Y).evalENN p y = ⊤ := by simp [evalENN, evalEReal, hp0]
        rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha0), top_add]
        exact le_top
      · by_cases hq0 : q y = 0
        · have htop : (LossAtom.crossEntropyProb Y).evalENN q y = ⊤ := by simp [evalENN, evalEReal, hq0]
          rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb0), add_top]
          exact le_top
        · have hp_lt : p y < ⊤ := (PMF.coe_le_one p y).trans_lt ENNReal.one_lt_top
          have hq_lt : q y < ⊤ := (PMF.coe_le_one q y).trans_lt ENNReal.one_lt_top
          have hr_lt : r y < ⊤ := (PMF.coe_le_one r y).trans_lt ENNReal.one_lt_top
          have hr0 : r y ≠ 0 := by
            rw [hr]
            intro hzero
            have h1 := (add_eq_zero.mp hzero).1
            exact (mul_ne_zero (ENNReal.coe_ne_zero.mpr ha0) hp0) h1
          have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos hp0 hp_lt.ne
          have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hq0 hq_lt.ne
          have hr_real : (r y).toReal = (a : ℝ) * (p y).toReal + (b : ℝ) * (q y).toReal := by
            rw [hr, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hp_lt.ne)
              (ENNReal.mul_ne_top ENNReal.coe_ne_top hq_lt.ne),
              ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
          have hlog : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => -Real.log t) :=
            strictConcaveOn_log_Ioi.concaveOn.neg
          have hhabR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
          have hineq := hlog.2 hp_pos hq_pos a.coe_nonneg b.coe_nonneg hhabR
          simp only [smul_eq_mul] at hineq
          have hp_nn : 0 ≤ -Real.log (p y).toReal := by
            have hle1 : (p y).toReal ≤ 1 := by
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p y)
            exact neg_nonneg.mpr (Real.log_nonpos hp_pos.le hle1)
          have hq_nn : 0 ≤ -Real.log (q y).toReal := by
            have hle1 : (q y).toReal ≤ 1 := by
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one q y)
            exact neg_nonneg.mpr (Real.log_nonpos hq_pos.le hle1)
          simp only [evalENN, evalEReal, ite_eq_right hr0, ite_eq_right hp0, ite_eq_right hq0,
            EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
          rw [hr_real]
          calc ENNReal.ofReal (-Real.log ((a : ℝ) * (p y).toReal + (b : ℝ) * (q y).toReal))
              ≤ ENNReal.ofReal ((a : ℝ) * (-Real.log (p y).toReal) +
                  (b : ℝ) * (-Real.log (q y).toReal)) := ENNReal.ofReal_le_ofReal hineq
            _ = (a : ℝ≥0∞) * ENNReal.ofReal (-Real.log (p y).toReal) +
                  (b : ℝ≥0∞) * ENNReal.ofReal (-Real.log (q y).toReal) := by
                rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg hp_nn) (mul_nonneg b.coe_nonneg hq_nn),
                  ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
                  ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- Convexity soundness for `klDivLoss` in the predicted measure (for finite measures) in `ℝ≥0∞`. -/
theorem evalENN_convex_klDivLoss {Y : Type} [MeasurableSpace Y]
    (target pred₁ pred₂ : Measure Y)
    [IsFiniteMeasure target] [IsFiniteMeasure pred₁] [IsFiniteMeasure pred₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    (LossAtom.klDivLoss Y).evalENN ((a : ℝ≥0∞) • pred₁ + (b : ℝ≥0∞) • pred₂) target ≤
      (a : ℝ≥0∞) * (LossAtom.klDivLoss Y).evalENN pred₁ target +
        (b : ℝ≥0∞) * (LossAtom.klDivLoss Y).evalENN pred₂ target := by
  simp only [evalENN, evalEReal, EReal.toENNReal_coe]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by simpa using hab
    subst hb1
    simp
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by simpa using hab
      subst ha1
      simp
    · by_cases h1 : target ≪ pred₁ ∧ Integrable (llr target pred₁) target
      · by_cases h2 : target ≪ pred₂ ∧ Integrable (llr target pred₂) target
        · set ν : Measure Y := (a : ℝ≥0∞) • pred₁ + (b : ℝ≥0∞) • pred₂
          have : IsFiniteMeasure ((a : ℝ≥0∞) • pred₁) :=
            ⟨by simp [ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top pred₁ Set.univ)]⟩
          have : IsFiniteMeasure ((b : ℝ≥0∞) • pred₂) :=
            ⟨by simp [ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top pred₂ Set.univ)]⟩
          have : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (_ + _))
          have hhabR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
          have hν_ac : target ≪ ν := by
            intro s hs
            have hadd := add_eq_zero.mp hs
            have hp1 : pred₁ s = 0 := by
              have := mul_eq_zero.mp hadd.1
              exact this.resolve_left (ENNReal.coe_ne_zero.mpr ha0)
            exact h1.1 hp1
          have hrn_add : ν.rnDeriv target =ᵐ[target]
              fun x => (a : ℝ≥0∞) * pred₁.rnDeriv target x +
                (b : ℝ≥0∞) * pred₂.rnDeriv target x := by
            have hsum := Measure.rnDeriv_add ((a : ℝ≥0∞) • pred₁) ((b : ℝ≥0∞) • pred₂) target
            have hsm1 := Measure.rnDeriv_smul_left_of_ne_top pred₁ target (r := (a : ℝ≥0∞))
              ENNReal.coe_ne_top
            have hsm2 := Measure.rnDeriv_smul_left_of_ne_top pred₂ target (r := (b : ℝ≥0∞))
              ENNReal.coe_ne_top
            filter_upwards [hsum, hsm1, hsm2] with x hx h1x h2x
            show ((a : ℝ≥0∞) • pred₁ + (b : ℝ≥0∞) • pred₂).rnDeriv target x =
              (a : ℝ≥0∞) * pred₁.rnDeriv target x + (b : ℝ≥0∞) * pred₂.rnDeriv target x
            rw [hx, Pi.add_apply, h1x, h2x]
            rfl
          have hllr_le : llr target ν ≤ᵐ[target]
              fun x => (a : ℝ) * llr target pred₁ x + (b : ℝ) * llr target pred₂ x := by
            have hlog : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => -Real.log t) :=
              strictConcaveOn_log_Ioi.concaveOn.neg
            filter_upwards [hrn_add, Measure.rnDeriv_lt_top pred₁ target,
              Measure.rnDeriv_lt_top pred₂ target, exp_neg_llr hν_ac,
              exp_neg_llr h1.1, exp_neg_llr h2.1] with x hadd hlt1 hlt2 hexpν hexp1 hexp2
            have hlin : Real.exp (-llr target ν x) =
                (a : ℝ) * Real.exp (-llr target pred₁ x) +
                  (b : ℝ) * Real.exp (-llr target pred₂ x) := by
              rw [hexpν, hadd,
                ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt1.ne)
                  (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt2.ne),
                ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
                ← hexp1, ← hexp2]
            have hineq := hlog.2 (Real.exp_pos (-llr target pred₁ x))
              (Real.exp_pos (-llr target pred₂ x)) a.coe_nonneg b.coe_nonneg hhabR
            simp only [smul_eq_mul, Real.log_exp, neg_neg] at hineq
            have hrew : -Real.log (Real.exp (-llr target ν x)) = llr target ν x := by
              rw [Real.log_exp, neg_neg]
            rw [← hrew, hlin]
            exact hineq
          have hllr_ge : (fun x => 1 - (ν.rnDeriv target x).toReal) ≤ᵐ[target] llr target ν := by
            filter_upwards [exp_neg_llr hν_ac] with x hexp
            have hstep := Real.add_one_le_exp (-llr target ν x)
            rw [hexp] at hstep
            linarith
          have hint_upper : Integrable
              (fun x => (a : ℝ) * llr target pred₁ x + (b : ℝ) * llr target pred₂ x) target :=
            (h1.2.const_mul (a : ℝ)).add (h2.2.const_mul (b : ℝ))
          have hint_lower : Integrable (fun x => 1 - (ν.rnDeriv target x).toReal) target :=
            (integrable_const (1 : ℝ)).sub (Measure.integrable_toReal_rnDeriv)
          have hint_ν : Integrable (llr target ν) target := by
            refine Integrable.mono' (hint_lower.norm.add hint_upper.norm)
              (stronglyMeasurable_llr target ν).aestronglyMeasurable ?_
            filter_upwards [hllr_ge, hllr_le] with x hlo hhi
            simp only [Pi.add_apply, Real.norm_eq_abs]
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le (1 - (ν.rnDeriv target x).toReal),
                abs_nonneg ((a : ℝ) * llr target pred₁ x + (b : ℝ) * llr target pred₂ x)],
              by linarith [le_abs_self ((a : ℝ) * llr target pred₁ x + (b : ℝ) * llr target pred₂ x),
                abs_nonneg (1 - (ν.rnDeriv target x).toReal)]⟩
          have hint_le : ∫ x, llr target ν x ∂target ≤
              (a : ℝ) * ∫ x, llr target pred₁ x ∂target +
                (b : ℝ) * ∫ x, llr target pred₂ x ∂target := by
            calc ∫ x, llr target ν x ∂target
                ≤ ∫ x, ((a : ℝ) * llr target pred₁ x + (b : ℝ) * llr target pred₂ x) ∂target :=
                    integral_mono_ae hint_ν hint_upper hllr_le
              _ = (a : ℝ) * ∫ x, llr target pred₁ x ∂target +
                    (b : ℝ) * ∫ x, llr target pred₂ x ∂target := by
                    rw [integral_add (h1.2.const_mul _) (h2.2.const_mul _),
                      integral_const_mul, integral_const_mul]
          have hν_real : ν.real Set.univ = (a : ℝ) * pred₁.real Set.univ + (b : ℝ) * pred₂.real Set.univ := by
            simp only [ν, Measure.real, Measure.coe_add, Measure.coe_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]
            rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top pred₁ _))
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top pred₂ _)),
              ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
          have hkl1_nn : 0 ≤ ∫ x, llr target pred₁ x ∂target + pred₁.real Set.univ - target.real Set.univ :=
            InformationTheory.integral_llr_add_sub_measure_univ_nonneg h1.1 h1.2
          have hkl2_nn : 0 ≤ ∫ x, llr target pred₂ x ∂target + pred₂.real Set.univ - target.real Set.univ :=
            InformationTheory.integral_llr_add_sub_measure_univ_nonneg h2.1 h2.2
          rw [InformationTheory.klDiv_of_ac_of_integrable hν_ac hint_ν,
            InformationTheory.klDiv_of_ac_of_integrable h1.1 h1.2,
            InformationTheory.klDiv_of_ac_of_integrable h2.1 h2.2]
          have hcomb :
              ∫ x, llr target ν x ∂target + ν.real Set.univ - target.real Set.univ ≤
                (a : ℝ) * (∫ x, llr target pred₁ x ∂target + pred₁.real Set.univ - target.real Set.univ) +
                (b : ℝ) * (∫ x, llr target pred₂ x ∂target + pred₂.real Set.univ - target.real Set.univ) := by
            have ht : (a : ℝ) * target.real Set.univ + (b : ℝ) * target.real Set.univ =
                target.real Set.univ := by
              rw [← add_mul, hhabR, one_mul]
            linarith
          calc ENNReal.ofReal (∫ x, llr target ν x ∂target + ν.real Set.univ - target.real Set.univ)
              ≤ ENNReal.ofReal
                  ((a : ℝ) * (∫ x, llr target pred₁ x ∂target + pred₁.real Set.univ - target.real Set.univ) +
                   (b : ℝ) * (∫ x, llr target pred₂ x ∂target + pred₂.real Set.univ - target.real Set.univ)) :=
                  ENNReal.ofReal_le_ofReal hcomb
            _ = (a : ℝ≥0∞) * ENNReal.ofReal
                    (∫ x, llr target pred₁ x ∂target + pred₁.real Set.univ - target.real Set.univ) +
                (b : ℝ≥0∞) * ENNReal.ofReal
                    (∫ x, llr target pred₂ x ∂target + pred₂.real Set.univ - target.real Set.univ) := by
                  rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg hkl1_nn)
                      (mul_nonneg b.coe_nonneg hkl2_nn),
                    ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
                    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
        · have htop : InformationTheory.klDiv target pred₂ = ⊤ := by
            rw [InformationTheory.klDiv_def, ite_eq_right h2]
          rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb0), add_top]
          exact le_top
      · have htop : InformationTheory.klDiv target pred₁ = ⊤ := by
          rw [InformationTheory.klDiv_def, ite_eq_right h1]
        rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha0), top_add]
        exact le_top

/-- Exact semantic convexity property on each `LossAtom`'s canonical output domain
(vector-space `ConvexOn` for scalar/tensor/logit atoms, `PMF` mixture convexity for
`crossEntropyProb`, and finite-measure mixture convexity for `klDivLoss`). -/
def HasConvexOutput : {O Y : Type} → LossAtom O Y → Prop
  | _, _, .mse => ∀ y, ConvexOn ℝ Set.univ (fun o => LossAtom.mse.evalReal o y)
  | _, _, .mae => ∀ y, ConvexOn ℝ Set.univ (fun o => LossAtom.mae.evalReal o y)
  | _, _, .huber δ hδ => ∀ y, ConvexOn ℝ Set.univ (fun o => (LossAtom.huber δ hδ).evalReal o y)
  | _, _, .hinge => ∀ y, ConvexOn ℝ Set.univ (fun o => LossAtom.hinge.evalReal o y)
  | _, _, .logCosh => ∀ y, ConvexOn ℝ Set.univ (fun o => LossAtom.logCosh.evalReal o y)
  | _, _, .poisson => ∀ y, ConvexOn ℝ Set.univ (fun o => LossAtom.poisson.evalReal o y)
  | _, _, .poissonDeviance =>
      ∀ y, 0 ≤ y → ConvexOn ℝ Set.univ (fun o => LossAtom.poissonDeviance.evalReal o y)
  | _, _, .binaryCrossEntropy =>
      ∀ y, ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun o => LossAtom.binaryCrossEntropy.evalReal o y)
  | _, _, .binaryCrossEntropyLogits =>
      ∀ y, ConvexOn ℝ Set.univ (fun o => LossAtom.binaryCrossEntropyLogits.evalReal o y)
  | _, _, .tensorMse s => ∀ y, ConvexOn ℝ Set.univ (fun o => (LossAtom.tensorMse s).evalReal o y)
  | _, _, .tensorMae s => ∀ y, ConvexOn ℝ Set.univ (fun o => (LossAtom.tensorMae s).evalReal o y)
  | _, _, .tensorHuber s δ hδ =>
      ∀ y, ConvexOn ℝ Set.univ (fun o => (LossAtom.tensorHuber s δ hδ).evalReal o y)
  | _, _, .crossEntropyLogits k hk =>
      ∀ y, ConvexOn ℝ Set.univ (fun o => (LossAtom.crossEntropyLogits k hk).evalReal o y)
  | _, _, .crossEntropySoftLogits k hk =>
      ∀ y, ConvexOn ℝ Set.univ (fun o => (LossAtom.crossEntropySoftLogits k hk).evalReal o y)
  | _, _, .crossEntropyProb Y =>
      ∀ (y : Y) (p q r : PMF Y) (a b : ℝ≥0), a + b = 1 →
        r y = (a : ℝ≥0∞) * p y + (b : ℝ≥0∞) * q y →
        (LossAtom.crossEntropyProb Y).evalENN r y ≤
          (a : ℝ≥0∞) * (LossAtom.crossEntropyProb Y).evalENN p y +
            (b : ℝ≥0∞) * (LossAtom.crossEntropyProb Y).evalENN q y
  | _, _, @LossAtom.klDivLoss Y _ =>
      ∀ (target pred₁ pred₂ : Measure Y)
        [IsFiniteMeasure target] [IsFiniteMeasure pred₁] [IsFiniteMeasure pred₂]
        (a b : ℝ≥0), a + b = 1 →
        (LossAtom.klDivLoss Y).evalENN ((a : ℝ≥0∞) • pred₁ + (b : ℝ≥0∞) • pred₂) target ≤
          (a : ℝ≥0∞) * (LossAtom.klDivLoss Y).evalENN pred₁ target +
            (b : ℝ≥0∞) * (LossAtom.klDivLoss Y).evalENN pred₂ target
  | _, _, .tensorCosine _ _ _ => False
  | _, _, @LossAtom.zeroOne _ _ => False
  | _, _, .argmaxZeroOne _ _ => False

/-- Universal convexity soundness theorem: `l.isConvexInOutput = true` implies `l.HasConvexOutput`
for ALL 16 convex `LossAtom` constructors. -/
theorem isConvexInOutput_sound {O Y : Type} (l : LossAtom O Y) (h : l.isConvexInOutput = true) :
    l.HasConvexOutput := by
  cases l with
  | mse => exact evalReal_convex_mse
  | mae => exact evalReal_convex_mae
  | huber δ hδ => exact evalReal_convex_huber δ hδ
  | hinge => exact evalReal_convex_hinge
  | logCosh => exact evalReal_convex_logCosh
  | poisson => exact evalReal_convex_poisson
  | poissonDeviance => exact fun _ hy => evalReal_convex_poissonDeviance_of_nonneg hy
  | binaryCrossEntropy => exact evalReal_convex_binaryCrossEntropy_Ioo
  | binaryCrossEntropyLogits => exact evalReal_convex_binaryCrossEntropyLogits
  | tensorMse s => exact evalReal_convex_tensorMse s
  | tensorMae s => exact evalReal_convex_tensorMae s
  | tensorHuber s δ hδ => exact evalReal_convex_tensorHuber s δ hδ
  | tensorCosine _ _ _ => simp [isConvexInOutput] at h
  | crossEntropyLogits k hk => exact evalReal_convex_crossEntropyLogits hk
  | crossEntropySoftLogits k hk => exact evalReal_convex_crossEntropySoftLogits hk
  | crossEntropyProb Y => exact fun y p q r _ _ hab hr => evalENN_convex_crossEntropyProb y p q r hab hr
  | klDivLoss Y => exact fun t p₁ p₂ _ _ _ _ _ hab => evalENN_convex_klDivLoss t p₁ p₂ hab
  | zeroOne _ => simp [isConvexInOutput] at h
  | argmaxZeroOne _ _ => simp [isConvexInOutput] at h

/-! ### Smoothness Soundness (`smoothOrder`, `isC1`, `isSmooth`) -/

theorem evalReal_contDiff_mse (y : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun o => LossAtom.mse.evalReal o y) := by
  have hfun : (fun o => LossAtom.mse.evalReal o y) = fun o => (o - y) ^ 2 := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  exact (contDiff_id.sub contDiff_const).pow 2

theorem evalReal_contDiff_huber (δ : ℝ) (hδ : 0 < δ) (y : ℝ) :
    ContDiff ℝ 1 (fun o => (LossAtom.huber δ hδ).evalReal o y) := by
  have hfun : (fun o => (LossAtom.huber δ hδ).evalReal o y) =
      fun o => (LossAtom.huber δ hδ).evalReal (o - y) 0 := by
    funext o; simp [huber_evalReal_eq]
  rw [hfun]
  exact (contDiff_one_huber_zero δ hδ).comp (contDiff_id.sub contDiff_const)

theorem evalReal_contDiff_logCosh (y : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun o => LossAtom.logCosh.evalReal o y) := by
  have hfun : (fun o => LossAtom.logCosh.evalReal o y) = fun o => Real.log (Real.cosh (o - y)) := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  exact (Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const)).log
    fun o => (Real.cosh_pos _).ne'

theorem evalReal_contDiff_poisson (y : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun o => LossAtom.poisson.evalReal o y) := by
  have hfun : (fun o => LossAtom.poisson.evalReal o y) = fun o => Real.exp o - y * o := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  exact Real.contDiff_exp.sub (contDiff_const.mul contDiff_id)

/-- Sharpness witness for `isSmooth` vs `isC1`: `huber δ` is `C¹` everywhere, yet its derivative
is NOT differentiable at the transition point `y + δ` (so `huber` is strictly NOT `C²`). -/
theorem not_differentiableAt_deriv_huber (δ : ℝ) (hδ : 0 < δ) (y : ℝ) :
    ¬ DifferentiableAt ℝ (deriv (fun o => (LossAtom.huber δ hδ).evalReal o y)) (y + δ) := by
  have hderiv : deriv (fun o => (LossAtom.huber δ hδ).evalReal o y) =
      fun o => max (-δ) (min δ (o - y)) := by
    funext o
    have hfun : (fun t => (LossAtom.huber δ hδ).evalReal t y) =
        (fun t => (LossAtom.huber δ hδ).evalReal t 0) ∘ fun t => t - y := by
      funext t; simp [Function.comp_apply, huber_evalReal_eq]
    rw [hfun]
    have hd : HasDerivAt ((fun t => (LossAtom.huber δ hδ).evalReal t 0) ∘ fun t => t - y)
        (max (-δ) (min δ (o - y))) o := by
      simpa using (hasDerivAt_huber_zero δ hδ (o - y)).comp o ((hasDerivAt_id o).sub_const y)
    exact hd.deriv
  rw [hderiv]
  intro hdiff
  have hright : HasDerivWithinAt (fun o => max (-δ) (min δ (o - y))) 0
      (Set.Ici (y + δ)) (y + δ) := by
    have heq : (fun o => max (-δ) (min δ (o - y))) =ᶠ[nhdsWithin (y + δ) (Set.Ici (y + δ))]
        fun _ => δ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : y + δ ≤ t := Set.mem_Ici.mp ht
      rw [min_eq_left (by linarith : δ ≤ t - y), max_eq_right (by linarith)]
    have hval : max (-δ) (min δ (y + δ - y)) = δ := by
      rw [add_sub_cancel_left, min_self, max_eq_right (by linarith)]
    exact (hasDerivWithinAt_const (y + δ) (Set.Ici (y + δ)) δ).congr_of_eventuallyEq heq hval
  have hleft : HasDerivWithinAt (fun o => max (-δ) (min δ (o - y))) 1
      (Set.Iic (y + δ)) (y + δ) := by
    have heq : (fun o => max (-δ) (min δ (o - y))) =ᶠ[nhdsWithin (y + δ) (Set.Iic (y + δ))]
        fun t => t - y := by
      have hmem : Set.Ioi (y - δ) ∈ nhds (y + δ) := Ioi_mem_nhds (by linarith)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht1 ht2
      have h1 : y - δ < t := Set.mem_Ioi.mp ht1
      have h2 : t ≤ y + δ := Set.mem_Iic.mp ht2
      rw [min_eq_right (by linarith : t - y ≤ δ), max_eq_right (by linarith : -δ ≤ t - y)]
    have hval : max (-δ) (min δ (y + δ - y)) = y + δ - y := by
      rw [add_sub_cancel_left, min_self, max_eq_right (by linarith)]
    exact (((hasDerivAt_id (y + δ)).sub_const y).hasDerivWithinAt).congr_of_eventuallyEq heq hval
  have hd_r1 := hright.derivWithin (uniqueDiffWithinAt_Ici _)
  have hd_r2 := (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici (y + δ))).derivWithin
    (uniqueDiffWithinAt_Ici _)
  have hd_l1 := hleft.derivWithin (uniqueDiffWithinAt_Iic _)
  have hd_l2 := (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iic (y + δ))).derivWithin
    (uniqueDiffWithinAt_Iic _)
  linarith

/-- Smoothness soundness (`C^∞`) for `binaryCrossEntropyLogits`. -/
theorem evalReal_contDiff_binaryCrossEntropyLogits (y : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun o => LossAtom.binaryCrossEntropyLogits.evalReal o y) := by
  set s : ℝ := if y then 1 else -1
  have hfun : (fun o => LossAtom.binaryCrossEntropyLogits.evalReal o y) =
      fun o => Real.log (1 + Real.exp (-s * o)) := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe, s]
  rw [hfun]
  have hinner : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun o : ℝ => 1 + Real.exp (-s * o)) :=
    contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact hinner.log fun o => by linarith [Real.exp_pos (-s * o)]

private theorem contDiff_logSumExp {k : ℕ} (hk : 0 < k) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun o : Tensor ℝ [k] => Real.log (∑ c : Fin k, Real.exp (Tensor.getScalar o c))) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsum : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun o : Tensor ℝ [k] => ∑ c : Fin k, Real.exp (Tensor.getScalar o c)) :=
    ContDiff.sum fun c _ => Real.contDiff_exp.comp (vectorCoordCLM k c).contDiff
  exact hsum.log fun o =>
    (Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Smoothness soundness (`C^∞`) for `crossEntropyLogits`. -/
theorem evalReal_contDiff_crossEntropyLogits {k : ℕ} (hk : 0 < k) (y : Fin k) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun o : Tensor ℝ [k] => (LossAtom.crossEntropyLogits k hk).evalReal o y) := by
  have hfun : (fun o : Tensor ℝ [k] => (LossAtom.crossEntropyLogits k hk).evalReal o y) =
      fun o => Real.log (∑ c : Fin k, Real.exp (Tensor.getScalar o c)) - Tensor.getScalar o y := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  exact (contDiff_logSumExp hk).sub (vectorCoordCLM k y).contDiff

/-- Smoothness soundness (`C^∞`) for `crossEntropySoftLogits`. -/
theorem evalReal_contDiff_crossEntropySoftLogits {k : ℕ} (hk : 0 < k) (y : PMF (Fin k)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun o : Tensor ℝ [k] => (LossAtom.crossEntropySoftLogits k hk).evalReal o y) := by
  have hfun : (fun o : Tensor ℝ [k] => (LossAtom.crossEntropySoftLogits k hk).evalReal o y) =
      fun o => ∑ c : Fin k, (y c).toReal * (LossAtom.crossEntropyLogits k hk).evalReal o c := by
    funext o; simp only [evalReal, evalEReal, EReal.toReal_coe]
  rw [hfun]
  exact ContDiff.sum fun c _ => contDiff_const.mul (evalReal_contDiff_crossEntropyLogits hk c)

/-- Smoothness soundness (`C^∞`) for `tensorMse`. -/
theorem evalReal_contDiff_tensorMse (s : Shape) (y : Tensor ℝ s) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun o : Tensor ℝ s => (LossAtom.tensorMse s).evalReal o y) := by
  have hfun : (fun o : Tensor ℝ s => (LossAtom.tensorMse s).evalReal o y) =
      fun o => (∑ c : s.Coord, (tensorCoordCLM s c o - y c) ^ 2) /
        (Tensor.meanDenominator s : ℝ) := by
    funext o
    simp only [evalReal, evalEReal, EReal.toReal_coe, tensorMse_eq_sum_div]
    rfl
  rw [hfun]
  exact (ContDiff.sum fun c _ =>
    ((tensorCoordCLM s c).contDiff.sub contDiff_const).pow 2).div_const _

/-- Smoothness soundness (`C¹`) for `tensorHuber`. -/
theorem evalReal_contDiff_tensorHuber (s : Shape) (δ : ℝ) (hδ : 0 < δ) (y : Tensor ℝ s) :
    ContDiff ℝ 1
      (fun o : Tensor ℝ s => (LossAtom.tensorHuber s δ hδ).evalReal o y) := by
  have hfun : (fun o : Tensor ℝ s => (LossAtom.tensorHuber s δ hδ).evalReal o y) =
      fun o => (∑ c : s.Coord, (LossAtom.huber δ hδ).evalReal (tensorCoordCLM s c o - y c) 0) /
        (Tensor.meanDenominator s : ℝ) := by
    funext o
    simp only [evalReal, evalEReal, EReal.toReal_coe, tensorHuber_eq_sum_div s δ hδ]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    change (LossAtom.huber δ hδ).evalReal (o c) (y c) =
      (LossAtom.huber δ hδ).evalReal (o c - y c) 0
    simp only [huber_evalReal_eq, sub_zero]
  rw [hfun]
  refine (ContDiff.sum fun c _ => ?_).div_const _
  exact (contDiff_one_huber_zero δ hδ).comp ((tensorCoordCLM s c).contDiff.sub contDiff_const)

/-- Exact semantic `ContDiff ℝ n` smoothness property on each smoothable `LossAtom`'s canonical
output space. -/
def HasSmoothOutput : {O Y : Type} → LossAtom O Y → WithTop ℕ∞ → Prop
  | _, _, .mse, n => ∀ y, ContDiff ℝ n (fun o => LossAtom.mse.evalReal o y)
  | _, _, .huber δ hδ, n => ∀ y, ContDiff ℝ n (fun o => (LossAtom.huber δ hδ).evalReal o y)
  | _, _, .logCosh, n => ∀ y, ContDiff ℝ n (fun o => LossAtom.logCosh.evalReal o y)
  | _, _, .poisson, n => ∀ y, ContDiff ℝ n (fun o => LossAtom.poisson.evalReal o y)
  | _, _, .binaryCrossEntropyLogits, n =>
      ∀ y, ContDiff ℝ n (fun o => LossAtom.binaryCrossEntropyLogits.evalReal o y)
  | _, _, .tensorMse s, n => ∀ y, ContDiff ℝ n (fun o => (LossAtom.tensorMse s).evalReal o y)
  | _, _, .tensorHuber s δ hδ, n =>
      ∀ y, ContDiff ℝ n (fun o => (LossAtom.tensorHuber s δ hδ).evalReal o y)
  | _, _, .crossEntropyLogits k hk, n =>
      ∀ y, ContDiff ℝ n (fun o => (LossAtom.crossEntropyLogits k hk).evalReal o y)
  | _, _, .crossEntropySoftLogits k hk, n =>
      ∀ y, ContDiff ℝ n (fun o => (LossAtom.crossEntropySoftLogits k hk).evalReal o y)
  | _, _, _, _ => False

theorem HasSmoothOutput.of_le {O Y : Type} {l : LossAtom O Y} {m n : WithTop ℕ∞}
    (h : l.HasSmoothOutput n) (hmn : m ≤ n) : l.HasSmoothOutput m := by
  cases l <;> first | exact False.elim h | exact fun y => (h y).of_le hmn

/-- Universal `isC1` / `smoothOrder` soundness theorem: every `isC1` atom is `ContDiff` of order
`l.smoothOrder` (`C^∞` for smooth atoms, `C¹` for `huber`/`tensorHuber`). -/
theorem isC1_sound {O Y : Type} (l : LossAtom O Y) (hc1 : l.isC1 = true) :
    l.HasSmoothOutput l.smoothOrder := by
  cases l with
  | mse => exact evalReal_contDiff_mse
  | huber δ hδ => exact evalReal_contDiff_huber δ hδ
  | logCosh => exact evalReal_contDiff_logCosh
  | poisson => exact evalReal_contDiff_poisson
  | binaryCrossEntropyLogits => exact evalReal_contDiff_binaryCrossEntropyLogits
  | tensorMse s => exact evalReal_contDiff_tensorMse s
  | tensorHuber s δ hδ => exact evalReal_contDiff_tensorHuber s δ hδ
  | crossEntropyLogits k hk => exact evalReal_contDiff_crossEntropyLogits hk
  | crossEntropySoftLogits k hk => exact evalReal_contDiff_crossEntropySoftLogits hk
  | _ => simp [isC1] at hc1

/-- Universal `C¹` soundness theorem: every `isC1` atom is `ContDiff ℝ 1`. -/
theorem isC1_sound_one {O Y : Type} (l : LossAtom O Y) (hc1 : l.isC1 = true) :
    l.HasSmoothOutput 1 :=
  (isC1_sound l hc1).of_le (one_le_smoothOrder_of_isC1 l hc1)

/-- Universal `C^∞` soundness theorem: every `isSmooth` atom is `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`
(excluding `huber`/`tensorHuber`, which are strictly `C¹`). -/
theorem isSmooth_sound {O Y : Type} (l : LossAtom O Y) (hsm : l.isSmooth = true) :
    l.HasSmoothOutput ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h := isC1_sound l (isC1_of_isSmooth l hsm)
  rwa [smoothOrder_eq_infty_of_isSmooth l hsm] at h

/-! ### Exact TorchLean & Extended-Real Boundary Bridges -/

private theorem getScalar_dim_scalar {k : ℕ} (f : Fin k → ℝ) (c : Fin k) :
    Tensor.getScalar (Tensor.dim fun j : Fin k => Tensor.scalar (f j)) c = f c := by
  simp only [Tensor.getScalar, Tensor.dim, Spec.get, Tensor.unstack, Tensor.item,
    TorchLean.Tensor.Internal.Rep.unstack_stack, Tensor.scalar_apply]

/-- Exact bridge connecting `LossAtom.crossEntropyLogits` to TorchLean's `Spec.crossEntropyLogitsSpec`
on one-hot targets (via `Proofs.getScalar_logSoftmaxVecSpec_eq_sub_log`). -/
theorem crossEntropyLogits_eq_torchSpec {k : ℕ} (hk : 0 < k)
    (logits : Tensor ℝ [k]) (y : Fin k) :
    (LossAtom.crossEntropyLogits k hk).evalReal logits y =
      Spec.crossEntropyLogitsSpec (s := [k]) 0 logits
        (Tensor.dim fun c : Fin k => Tensor.scalar (if c = y then (1 : ℝ) else 0)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' hk
  simp only [evalReal, evalEReal, EReal.toReal_coe, Spec.crossEntropyLogitsSpec,
    Spec.meanOverAxisSlices, Spec.axisMeanDenom, Tensor.meanDenominator,
    Spec.Shape.size, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, div_one,
    Proofs.logSoftmaxSpec_zero_vec, Spec.sum_spec_vec, Spec.getScalar_mul_spec,
    getScalar_dim_scalar]
  simp_rw [Proofs.getScalar_logSoftmaxVecSpec_eq_sub_log]
  have hsum :
      (∑ c : Fin (m + 1),
        (if c = y then (1 : ℝ) else 0) *
          (Tensor.getScalar logits c -
            Real.log (∑ j : Fin (m + 1), Real.exp (Tensor.getScalar logits j)))) =
        Tensor.getScalar logits y -
          Real.log (∑ j : Fin (m + 1), Real.exp (Tensor.getScalar logits j)) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro c _ hcy
      simp [hcy]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  rw [hsum]
  ring

/-- Exact bridge connecting `LossAtom.crossEntropySoftLogits` to TorchLean's
`Spec.crossEntropyLogitsSpec` on soft probability targets. -/
theorem crossEntropySoftLogits_eq_torchSpec {k : ℕ} (hk : 0 < k)
    (logits : Tensor ℝ [k]) (y : PMF (Fin k)) :
    (LossAtom.crossEntropySoftLogits k hk).evalReal logits y =
      Spec.crossEntropyLogitsSpec (s := [k]) 0 logits
        (Tensor.dim fun c : Fin k => Tensor.scalar (y c).toReal) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' hk
  simp only [evalReal, evalEReal, EReal.toReal_coe, Spec.crossEntropyLogitsSpec,
    Spec.meanOverAxisSlices, Spec.axisMeanDenom, Tensor.meanDenominator,
    Spec.Shape.size, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, div_one,
    Proofs.logSoftmaxSpec_zero_vec, Spec.sum_spec_vec, Spec.getScalar_mul_spec,
    getScalar_dim_scalar]
  simp_rw [Proofs.getScalar_logSoftmaxVecSpec_eq_sub_log]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- `Real.log 0 = 0` sealing: `crossEntropyProb` evaluates to `⊤` whenever `p y = 0`. -/
theorem crossEntropyProb_eq_top_of_zero {Y : Type} (p : PMF Y) (y : Y) (h : p y = 0) :
    (LossAtom.crossEntropyProb Y).evalENN p y = ⊤ := by
  simp [evalENN, evalEReal, h]

/-- `Real.log 0 = 0` sealing: `binaryCrossEntropy` evaluates to `⊤` at confident wrong predictions. -/
theorem binaryCrossEntropy_eq_top_of_boundary_error :
    LossAtom.binaryCrossEntropy.evalENN 0 true = ⊤ ∧
      LossAtom.binaryCrossEntropy.evalENN 1 false = ⊤ := by
  constructor <;> norm_num [evalENN, evalEReal]

/-- Domain sealing: `poissonDeviance` evaluates to `⊤` on invalid negative targets `y < 0`. -/
theorem poissonDeviance_eq_top_of_neg {o y : ℝ} (hy : y < 0) :
    LossAtom.poissonDeviance.evalENN o y = ⊤ := by
  simp [evalENN, evalEReal, hy]

end LossAtom

end OpenTheory.Objects.Objective
