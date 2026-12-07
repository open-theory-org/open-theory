import Objects.Optimizer.Algorithm
import Objects.Architecture.EuclideanPack
import Foundations.Optimization.Optimizers
import NN.Spec.Core.Context.Real
import NN.Runtime.Optim.Optimizers
import NN.MLTheory.Optimization.OptimizerLaws
import NN.MLTheory.Optimization.FirstOrder
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Compositional Neural-Network Optimizer Specification and Semantic Evaluation

Layer 2 (`Objects.Optimizer`) compositional optimizer specification (`OptimizerSpec`) with real
semantic evaluation into `DiscreteAlgorithm` (`T = ℕ`) and `FlowAlgorithm` (`T = ℝ≥0`), lifting
TorchLean's verified per-tensor optimizers (`Optim.SGD`, `Optim.MomentumSGD`, `Optim.Adam`,
`Optim.AdamW`, `Optim.RMSProp`, `Optim.AdaGrad`, `Optim.Adadelta`, `Optim.Muon`, `Optim.GaLore`)
plus `signGD`, `diagPrecondGD`, and continuous-time `gradientFlow` onto `TensorPack ℝ ps`.

Key components:
* `PackState`, `PackScalars`, `PackMask`, and `applyPackMask` for heterogeneous per-tensor state,
  layerwise learning rates, and frozen-layer training masks;
* Quantitative Yang–Hu `ABCParam` unifying Standard (`sp`), `ntk`, `mup` (`mupAbsorbed`), and
  `meanField` width scalings;
* All 13 `UpdateAtom`s, `UpdateConfig`, `ScheduleSpec` (with real `eval : ℕ → ℝ`),
  `ParamModifier` (`weightDecay`, `gradClip`, `lora`, `ema`, `projection`), `BatchSpec` (with real
  probability-measure `gradMeasure`), `InitSpec` (with real Borel probability-measure
  `evalMeasure`), and `HorizonSpec`;
* Real semantic `OptimizerSpec.evalDiscrete` and `OptimizerSpec.evalContinuous` preserving
  TorchLean's dependent `AdamPowers` cache across learning-rate schedule updates;
* Kernel-proved semantic soundness theorems for determinism, momentum recurrences, adaptive
  preconditioning, decoupled weight decay, `AdamW(wd = 0) = Adam`, GD ↔ Hilbert-space step,
  gradient clipping, LoRA base-weight invariance, continuous-time gradient-flow dissipation,
  frozen-layer mask invariance, and `signGD` ↔ `diagPrecondGD` equivalence.
-/

noncomputable section

open Spec TorchLean MeasureTheory ProbabilityTheory
open OpenTheory.Objects.Architecture
open scoped NNReal ENNReal RealInnerProductSpace

namespace OpenTheory.Objects.Optimizer

/-! ## Heterogeneous Per-Tensor Packs, Masks, and Yang–Hu `abc`-Parameterization -/

/-- Heterogeneous per-tensor optimizer state pack aligned with `TensorPack ℝ ps`. -/
inductive PackState (F : Shape → Type) : List Shape → Type where
  | nil : PackState F []
  | cons {s : Shape} {ss : List Shape} : F s → PackState F ss → PackState F (s :: ss)

namespace PackState

/-- Map a shape-polymorphic function across a `PackState`. -/
def map {F G : Shape → Type} (f : {s : Shape} → F s → G s) :
    {ps : List Shape} → PackState F ps → PackState G ps
  | [], .nil => .nil
  | _ :: _, .cons x xs => .cons (f x) (map f xs)

/-- Zip two `PackState` values of the same shape list. -/
def zipWith {F G H : Shape → Type} (f : {s : Shape} → F s → G s → H s) :
    {ps : List Shape} → PackState F ps → PackState G ps → PackState H ps
  | [], .nil, .nil => .nil
  | _ :: _, .cons x xs, .cons y ys => .cons (f x y) (zipWith f xs ys)

/-- Index the `i`-th entry of a `PackState`. -/
def get {F : Shape → Type} : {ps : List Shape} → PackState F ps → (i : Fin ps.length) → F (ps.get i)
  | _ :: _, .cons x _, ⟨0, _⟩ => x
  | _ :: _, .cons _ xs, ⟨i + 1, hi⟩ => get xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩

@[simp]
theorem map_id {F : Shape → Type} {ps : List Shape} (x : PackState F ps) :
    x.map (fun a => a) = x := by
  induction ps with
  | nil =>
    cases x
    rfl
  | cons _ _ ih =>
    cases x with
    | cons a as =>
      simp only [map, ih as]

theorem map_comp {F G H : Shape → Type}
    (f : {s : Shape} → F s → G s) (g : {s : Shape} → G s → H s)
    {ps : List Shape} (x : PackState F ps) :
    (x.map f).map g = x.map (fun a => g (f a)) := by
  induction ps with
  | nil =>
    cases x
    rfl
  | cons _ _ ih =>
    cases x with
    | cons a as =>
      simp only [map, ih as]

end PackState

/-- Index the `i`-th tensor of a `TensorPack ℝ ps` (parallel to `PackState.get`). -/
def tensorPackGet : {ps : List Shape} → TensorPack ℝ ps → (i : Fin ps.length) → Tensor ℝ (ps.get i)
  | _ :: _, .cons x _, ⟨0, _⟩ => x
  | _ :: _, .cons _ xs, ⟨i + 1, hi⟩ => tensorPackGet xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Per-tensor real scalar pack (layerwise LRs, init scales, `abc`-parameterization exponents). -/
abbrev PackScalars (ps : List Shape) := PackState (fun _ => ℝ) ps

/-- Per-tensor boolean trainable-layer mask (`false` freezes a tensor's gradient and weights). -/
abbrev PackMask (ps : List Shape) := PackState (fun _ => Bool) ps

/-- Constant scalar across all tensors in `ps`. -/
def PackScalars.const : (ps : List Shape) → ℝ → PackScalars ps
  | [], _ => .nil
  | _ :: ss, c => .cons c (PackScalars.const ss c)

/-- Scale every per-tensor scalar by `r`. -/
def PackScalars.scale (r : ℝ) {ps : List Shape} (s : PackScalars ps) : PackScalars ps :=
  s.map (fun x => r * x)

/-- Read the per-tensor scalar associated with a flat coordinate `c : PackCoord ps`. -/
def PackScalars.getCoord : {ps : List Shape} → PackScalars ps → PackCoord ps → ℝ
  | [], .nil, i => Empty.elim i
  | _ :: _, .cons x _, .inl _ => x
  | _ :: _, .cons _ xs, .inr c => PackScalars.getCoord xs c

theorem PackScalars.map_const {ps : List Shape} (s : PackScalars ps) (r : ℝ) :
    s.map (fun _ => r) = PackScalars.const ps r := by
  induction ps with
  | nil =>
    cases s
    rfl
  | cons _ _ ih =>
    cases s with
    | cons _ xs =>
      simp only [PackState.map, PackScalars.const, ih xs]

@[simp]
theorem PackScalars.getCoord_const {ps : List Shape} (r : ℝ) (c : PackCoord ps) :
    (PackScalars.const ps r).getCoord c = r := by
  induction ps with
  | nil => exact Empty.elim c
  | cons _ _ ih =>
    cases c with
    | inl _ => rfl
    | inr c => exact ih c

@[simp]
theorem PackScalars.getCoord_map {ps : List Shape} (f : ℝ → ℝ) (s : PackScalars ps)
    (c : PackCoord ps) :
    PackScalars.getCoord (s.map (fun x => f x)) c = f (s.getCoord c) := by
  induction ps with
  | nil => exact Empty.elim c
  | cons _ _ ih =>
    cases s with
    | cons x xs =>
      cases c with
      | inl _ => rfl
      | inr c => exact ih xs c

@[simp]
theorem PackScalars.getCoord_scale {ps : List Shape} (r : ℝ) (s : PackScalars ps)
    (c : PackCoord ps) :
    (s.scale r).getCoord c = r * s.getCoord c :=
  PackScalars.getCoord_map (fun x => r * x) s c

/-- Trainable mask marking every tensor trainable. -/
def PackMask.allTrue : (ps : List Shape) → PackMask ps
  | [] => .nil
  | _ :: ss => .cons true (PackMask.allTrue ss)

/-- Trainable mask freezing every tensor. -/
def PackMask.allFalse : (ps : List Shape) → PackMask ps
  | [] => .nil
  | _ :: ss => .cons false (PackMask.allFalse ss)

/-- Read the per-tensor trainability bit associated with a flat coordinate `c : PackCoord ps`. -/
def PackMask.getCoord : {ps : List Shape} → PackMask ps → PackCoord ps → Bool
  | [], .nil, i => Empty.elim i
  | _ :: _, .cons b _, .inl _ => b
  | _ :: _, .cons _ bs, .inr c => PackMask.getCoord bs c

@[simp]
theorem PackMask.getCoord_allTrue {ps : List Shape} (c : PackCoord ps) :
    (PackMask.allTrue ps).getCoord c = true := by
  induction ps with
  | nil => exact Empty.elim c
  | cons _ _ ih =>
    cases c with
    | inl _ => rfl
    | inr c => exact ih c

@[simp]
theorem PackMask.getCoord_allFalse {ps : List Shape} (c : PackCoord ps) :
    (PackMask.allFalse ps).getCoord c = false := by
  induction ps with
  | nil => exact Empty.elim c
  | cons _ _ ih =>
    cases c with
    | inl _ => rfl
    | inr c => exact ih c

private theorem tensor_zero_get {s : Shape} (c : TorchLean.Tensor.Internal.Coord s) :
    (0 : Tensor ℝ s) c = 0 := by
  rw [← TorchLean.Tensor.toEuclidean_apply, map_zero]
  rfl

/-- Zeroes gradients on every frozen tensor (`mask = false`). -/
def applyPackMask : {ps : List Shape} → PackMask ps → TensorPack ℝ ps → TensorPack ℝ ps
  | [], .nil, .nil => .nil
  | _ :: _, .cons true ms, .cons g gs => .cons g (applyPackMask ms gs)
  | s :: _, .cons false ms, .cons _ gs => .cons (Tensor.full s 0) (applyPackMask ms gs)

@[simp]
theorem applyPackMask_allTrue {ps : List Shape} (g : TensorPack ℝ ps) :
    applyPackMask (PackMask.allTrue ps) g = g := by
  induction ps with
  | nil =>
    cases g
    rfl
  | cons _ _ ih =>
    cases g with
    | cons x xs =>
      simp only [PackMask.allTrue, applyPackMask, ih xs]

theorem packCoordGet_applyPackMask {ps : List Shape} (m : PackMask ps)
    (g : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (applyPackMask m g) c = if m.getCoord c then packCoordGet g c else 0 := by
  induction ps with
  | nil => exact Empty.elim c
  | cons s _ ih =>
    cases m with
    | cons b bs =>
      cases g with
      | cons x xs =>
        cases b with
        | true =>
          cases c with
          | inl _ => rfl
          | inr c => exact ih bs xs c
        | false =>
          cases c with
          | inl c =>
            simp only [applyPackMask, packCoordGet, PackMask.getCoord, Bool.false_eq_true,
              ↓reduceIte]
            exact TorchLean.Tensor.full_apply s (0 : ℝ) c
          | inr c => exact ih bs xs c

@[simp]
theorem applyPackMask_zero {ps : List Shape} (m : PackMask ps) :
    applyPackMask m (0 : TensorPack ℝ ps) = 0 := by
  apply pack_ext
  intro c
  rw [packCoordGet_applyPackMask, packCoordGet_zero]
  split_ifs <;> rfl

/-- Blend updated tensors (`next`) with previous tensors (`old`), preserving frozen tensors
(`mask = false`) identically. -/
def blendByPackMask :
    {ps : List Shape} → PackMask ps → TensorPack ℝ ps → TensorPack ℝ ps → TensorPack ℝ ps
  | [], .nil, .nil, .nil => .nil
  | _ :: _, .cons true ms, .cons nextP nextPs, .cons _ oldPs =>
      .cons nextP (blendByPackMask ms nextPs oldPs)
  | _ :: _, .cons false ms, .cons _ nextPs, .cons oldP oldPs =>
      .cons oldP (blendByPackMask ms nextPs oldPs)

@[simp]
theorem blendByPackMask_allTrue {ps : List Shape} (nextP oldP : TensorPack ℝ ps) :
    blendByPackMask (PackMask.allTrue ps) nextP oldP = nextP := by
  induction ps with
  | nil =>
    cases nextP
    cases oldP
    rfl
  | cons _ _ ih =>
    cases nextP with
    | cons nx nxs =>
      cases oldP with
      | cons _ oxs =>
        simp only [PackMask.allTrue, blendByPackMask, ih nxs oxs]

theorem packCoordGet_blendByPackMask {ps : List Shape} (m : PackMask ps)
    (nextP oldP : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (blendByPackMask m nextP oldP) c =
      if m.getCoord c then packCoordGet nextP c else packCoordGet oldP c := by
  induction ps with
  | nil => exact Empty.elim c
  | cons _ _ ih =>
    cases m with
    | cons b bs =>
      cases nextP with
      | cons nx nxs =>
        cases oldP with
        | cons ox oxs =>
          cases b with
          | true =>
            cases c with
            | inl _ => rfl
            | inr c => exact ih bs nxs oxs c
          | false =>
            cases c with
            | inl _ => rfl
            | inr c => exact ih bs nxs oxs c

/-- Helper assigning distinct scalars to interior (hidden) and final (readout) parameter tensors. -/
def PackScalars.byLayerRoleAux (hidVal outVal : ℝ) : (ps : List Shape) → PackScalars ps
  | [] => .nil
  | [_] => .cons outVal .nil
  | _ :: s :: ss => .cons hidVal (byLayerRoleAux hidVal outVal (s :: ss))

/-- Assign scalars by layer role: `inVal` for the first tensor, `hidVal` for interior tensors,
and `outVal` for the final readout tensor (for a single-tensor pack, uses `inVal`). -/
def PackScalars.byLayerRole (inVal hidVal outVal : ℝ) : (ps : List Shape) → PackScalars ps
  | [] => .nil
  | [_] => .cons inVal .nil
  | _ :: s :: ss => .cons inVal (PackScalars.byLayerRoleAux hidVal outVal (s :: ss))

/-- **Quantitative Yang–Hu `abc`-Parameterization (`S2-GAP-2`)**:
Per-tensor scaling exponents `(a_ℓ, b_ℓ, c_ℓ)` as a function of width `m > 0`:
* output/weight multiplier `m ^ (-a_ℓ)`,
* initialization standard deviation `m ^ (-b_ℓ)`,
* per-tensor learning rate `baseLr * m ^ (-c_ℓ)`.

Unifies Standard Parameterization (`sp`), Neural Tangent Kernel (`ntk`), Maximal Update (`mup` /
`mupAbsorbed`), and Mean-Field (`meanField`) scalings across arbitrary tensor-pack architectures. -/
structure ABCParam (ps : List Shape) where
  a : PackScalars ps
  b : PackScalars ps
  c : PackScalars ps

namespace ABCParam

/-- Build an `ABCParam` with identical `(a₀, b₀, c₀)` across every tensor in `ps`. -/
def uniform (ps : List Shape) (a₀ b₀ c₀ : ℝ) : ABCParam ps where
  a := PackScalars.const ps a₀
  b := PackScalars.const ps b₀
  c := PackScalars.const ps c₀

/-- Build an `ABCParam` from `(input, hidden, readout)` layer-role exponents. -/
def byLayerRole (ps : List Shape)
    (aIn aHid aOut bIn bHid bOut cIn cHid cOut : ℝ) : ABCParam ps where
  a := PackScalars.byLayerRole aIn aHid aOut ps
  b := PackScalars.byLayerRole bIn bHid bOut ps
  c := PackScalars.byLayerRole cIn cHid cOut ps

/-- Standard Parameterization (`SP`): `a = (0, 0, 0)`, `b = (0, 1/2, 1/2)`, `c = (0, 0, 0)`. -/
def sp (ps : List Shape) : ABCParam ps :=
  byLayerRole ps 0 0 0 0 (1 / 2) (1 / 2) 0 0 0

/-- Neural Tangent Kernel parameterization (`NTK`):
`a = (0, 1/2, 1/2)`, `b = (0, 0, 0)`, `c = (0, 0, 0)`. -/
def ntk (ps : List Shape) : ABCParam ps :=
  byLayerRole ps 0 (1 / 2) (1 / 2) 0 0 0 0 0 0

/-- Yang–Hu Maximal Update Parameterization (`μP`, SGD canonical form):
`a = (-1/2, 0, 1/2)`, `b = (1/2, 1/2, 1/2)`, `c = (0, 0, 0)`. -/
def mup (ps : List Shape) : ABCParam ps :=
  byLayerRole ps (-(1 / 2)) 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 0 0

/-- Absorbed `a = 0` Maximal Update Parameterization (`μP` with explicit layerwise LRs):
`a = (0, 0, 0)`, `b = (0, 1/2, 1)`, `c = (-1, 0, 1)`, yielding
`init_std = (1, m^{-1/2}, m^{-1})` and `lr = (baseLr * m, baseLr, baseLr / m)`. -/
def mupAbsorbed (ps : List Shape) : ABCParam ps :=
  byLayerRole ps 0 0 0 0 (1 / 2) 1 (-1) 0 1

/-- Mean-Field parameterization (`MF`):
`a = (0, 1/2, 1)`, `b = (0, 0, 0)`, `c = (-1, 0, -1)` (readout multiplier `1/m`, `O(m)` LR). -/
def meanField (ps : List Shape) : ABCParam ps :=
  byLayerRole ps 0 (1 / 2) 1 0 0 0 (-1) 0 (-1)

/-- Per-tensor weight/output multiplier pack `m ^ (-a_ℓ)`. -/
def weightScalePack {ps : List Shape} (p : ABCParam ps) (m : ℝ) : PackScalars ps :=
  p.a.map (fun x => m ^ (-x))

/-- Per-tensor initialization standard deviation pack `m ^ (-b_ℓ)`. -/
def initScalePack {ps : List Shape} (p : ABCParam ps) (m : ℝ) : PackScalars ps :=
  p.b.map (fun x => m ^ (-x))

/-- Per-tensor effective initial weight scale `m ^ (-(a_ℓ + b_ℓ))`. -/
def effectiveInitScalePack {ps : List Shape} (p : ABCParam ps) (m : ℝ) : PackScalars ps :=
  PackState.zipWith (fun x y => m ^ (-(x + y))) p.a p.b

/-- Per-tensor learning rate pack `baseLr * m ^ (-c_ℓ)`. -/
def lrPack {ps : List Shape} (p : ABCParam ps) (baseLr m : ℝ) : PackScalars ps :=
  p.c.map (fun x => baseLr * m ^ (-x))

/-- At unit width `m = 1`, every `ABCParam` reduces to constant initialization scale `1`. -/
theorem initScalePack_one {ps : List Shape} (p : ABCParam ps) :
    p.initScalePack 1 = PackScalars.const ps 1 := by
  unfold initScalePack
  simp only [Real.one_rpow]
  exact PackScalars.map_const p.b 1

/-- At unit width `m = 1`, every `ABCParam` reduces to constant learning rate `baseLr`. -/
theorem lrPack_one {ps : List Shape} (p : ABCParam ps) (baseLr : ℝ) :
    p.lrPack baseLr 1 = PackScalars.const ps baseLr := by
  unfold lrPack
  simp only [Real.one_rpow, mul_one]
  exact PackScalars.map_const p.c baseLr

/-- For any two-layer architecture `[s₁, s₂]` and width `m > 0`, canonical `mup` and `mupAbsorbed`
have identical effective initial weight scales `(1, m⁻¹)`. -/
theorem mup_twoLayer_effectiveInitScale (s₁ s₂ : Shape) (m : ℝ) :
    (mup [s₁, s₂]).effectiveInitScalePack m = (mupAbsorbed [s₁, s₂]).effectiveInitScalePack m ∧
      (mupAbsorbed [s₁, s₂]).initScalePack m =
        PackState.cons (1 : ℝ) (PackState.cons m⁻¹ PackState.nil) := by
  constructor
  · simp only [mup, mupAbsorbed, byLayerRole, PackScalars.byLayerRole, PackScalars.byLayerRoleAux,
      effectiveInitScalePack, PackState.zipWith]
    norm_num
  · simp only [mupAbsorbed, byLayerRole, PackScalars.byLayerRole, PackScalars.byLayerRoleAux,
      initScalePack, PackState.map, neg_zero, Real.rpow_zero, Real.rpow_neg_one]

/-- For any two-layer architecture `[s₁, s₂]`, `mupAbsorbed` assigns layerwise learning rates
`(baseLr * m, baseLr * m⁻¹)`. -/
theorem mupAbsorbed_twoLayer_lrPack (s₁ s₂ : Shape) (baseLr m : ℝ) :
    (mupAbsorbed [s₁, s₂]).lrPack baseLr m =
      PackState.cons (baseLr * m) (PackState.cons (baseLr * m⁻¹) PackState.nil) := by
  simp only [mupAbsorbed, byLayerRole, PackScalars.byLayerRole, PackScalars.byLayerRoleAux,
    lrPack, PackState.map, neg_neg, Real.rpow_one, Real.rpow_neg_one]

/-- For any two-layer architecture `[s₁, s₂]`, `ntk` assigns uniform learning rates
`(baseLr, baseLr)` and readout weight scale `m ^ (-(1/2))`. -/
theorem ntk_twoLayer_scales (s₁ s₂ : Shape) (baseLr m : ℝ) :
    (ntk [s₁, s₂]).lrPack baseLr m =
        PackState.cons baseLr (PackState.cons baseLr PackState.nil) ∧
      (ntk [s₁, s₂]).weightScalePack m =
        PackState.cons (1 : ℝ) (PackState.cons (m ^ (-(1 / 2 : ℝ))) PackState.nil) := by
  simp only [ntk, byLayerRole, PackScalars.byLayerRole, PackScalars.byLayerRoleAux,
    lrPack, weightScalePack, PackState.map, neg_zero, Real.rpow_zero, mul_one, and_self]

/-- For any two-layer architecture `[s₁, s₂]`, `meanField` assigns readout weight scale `m⁻¹` and
`O(m)` learning rates `(baseLr * m, baseLr * m)`. -/
theorem meanField_twoLayer_scales (s₁ s₂ : Shape) (baseLr m : ℝ) :
    (meanField [s₁, s₂]).lrPack baseLr m =
        PackState.cons (baseLr * m) (PackState.cons (baseLr * m) PackState.nil) ∧
      (meanField [s₁, s₂]).weightScalePack m =
        PackState.cons (1 : ℝ) (PackState.cons m⁻¹ PackState.nil) := by
  simp only [meanField, byLayerRole, PackScalars.byLayerRole, PackScalars.byLayerRoleAux,
    lrPack, weightScalePack, PackState.map, neg_zero, neg_neg, Real.rpow_zero, Real.rpow_one,
    Real.rpow_neg_one, and_self]

end ABCParam

/-! ## Exact Coordinatewise Sign Function (`UpdateAtom.signGD`) -/

/-- Exact coordinatewise sign function `sign(x) ∈ {-1, 0, 1}` for `UpdateAtom.signGD`. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

/-! ## Lifting TorchLean `Optim.TensorOptimizer ℝ` to `TensorPack ℝ ps` -/

/-- Combined optimizer state + parameter pack for an architecture with ABI `ps`. -/
abbrev PackStep (F : Shape → Type) (ps : List Shape) := PackState F ps × TensorPack ℝ ps

/-- Lift any TorchLean `Optim.TensorOptimizer ℝ` initializer to `TensorPack ℝ ps`. -/
def liftPackInit (opt : Optim.TensorOptimizer ℝ) :
    {ps : List Shape} → TensorPack ℝ ps → PackState opt.State ps
  | [], .nil => .nil
  | _ :: _, .cons p ps => .cons (opt.init p) (liftPackInit opt ps)

/-- Lift any TorchLean `Optim.TensorOptimizer ℝ` step to `TensorPack ℝ ps`. -/
def liftPackUpdate (opt : Optim.TensorOptimizer ℝ) :
    {ps : List Shape} → PackState opt.State ps → TensorPack ℝ ps → TensorPack ℝ ps →
      PackStep opt.State ps
  | [], .nil, .nil, .nil => (.nil, .nil)
  | _ :: _, .cons st sts, .cons p ps, .cons g gs =>
      let res := opt.update st p g
      let rest := liftPackUpdate opt sts ps gs
      (.cons res.optimizerState rest.1, .cons res.parameters rest.2)

/-- Package TorchLean's `Optim.GaLore` projected SGD as an `Optim.TensorOptimizer ℝ`
(full-shape projected state `GaLore.SGDState ℝ s s`). -/
def gaLoreTensorOptimizer (learningRate : ℝ)
    (projector : {s : Shape} → Optim.GaLore.Projector ℝ s s :=
      fun {s} => Optim.GaLore.identityProjector (α := ℝ) (s := s)) :
    Optim.TensorOptimizer ℝ where
  State s := Optim.GaLore.SGDState ℝ s s
  init {s} _ := { learningRate := learningRate, projector := projector (s := s) }
  update {_s} state parameters gradients := Optim.GaLore.update state parameters gradients

/-- Default per-tensor identity orthogonalizers for Muon. -/
def defaultOrthogonalizers : (ps : List Shape) → PackState (Optim.Muon.Orthogonalizer ℝ) ps
  | [] => .nil
  | s :: ss => .cons (Optim.Muon.identityOrthogonalizer (α := ℝ) (s := s))
      (defaultOrthogonalizers ss)

/-- Default per-tensor identity projectors for GaLore. -/
def defaultProjectors : (ps : List Shape) → PackState (fun s => Optim.GaLore.Projector ℝ s s) ps
  | [] => .nil
  | s :: ss => .cons (Optim.GaLore.identityProjector (α := ℝ) (s := s))
      (defaultProjectors ss)

/-! ## Closed 13-Atom Optimizer Grammar & Compositional `OptimizerSpec` -/

/-- Closed 13-atom optimizer grammar aligned 1-to-1 with TorchLean `Optim.*` plus `signGD`,
`diagPrecondGD` (`S2-GAP-2`), and continuous-time `gradientFlow`. -/
inductive UpdateAtom where
  | gd
  | sgd
  | momentumSgd
  | signGD
  | diagPrecondGD
  | adam
  | adamW
  | rmsProp
  | adaGrad
  | adadelta
  | muon
  | gaLore
  | gradientFlow
  deriving DecidableEq, Repr

/-- Exhaustive list of all 13 `UpdateAtom` constructors. -/
def allUpdateAtoms : List UpdateAtom :=
  [ .gd, .sgd, .momentumSgd, .signGD, .diagPrecondGD,
    .adam, .adamW, .rmsProp, .adaGrad, .adadelta, .muon, .gaLore, .gradientFlow ]

theorem allUpdateAtoms_length : allUpdateAtoms.length = 13 := rfl

theorem mem_allUpdateAtoms (a : UpdateAtom) : a ∈ allUpdateAtoms := by
  cases a <;> simp [allUpdateAtoms]

namespace UpdateAtom

/-- Time domain determined by `UpdateAtom`: `ℝ≥0` for `.gradientFlow`, `ℕ` for all 12 discrete atoms. -/
abbrev TimeDomain : UpdateAtom → Type
  | .gradientFlow => ℝ≥0
  | _ => ℕ

/-- Per-tensor auxiliary state type determined by `UpdateAtom` (exact TorchLean `Optim.*.State`). -/
abbrev TensorState : UpdateAtom → Shape → Type
  | .gd => Optim.SGD.State ℝ
  | .sgd => Optim.SGD.State ℝ
  | .momentumSgd => Optim.MomentumSGD.State ℝ
  | .signGD => fun _ => Unit
  | .diagPrecondGD => fun _ => Unit
  | .adam => Optim.Adam.State ℝ
  | .adamW => Optim.AdamW.State ℝ
  | .rmsProp => Optim.RMSProp.State ℝ
  | .adaGrad => Optim.AdaGrad.State ℝ
  | .adadelta => Optim.Adadelta.State ℝ
  | .muon => Optim.Muon.State ℝ
  | .gaLore => fun s => Optim.GaLore.SGDState ℝ s s
  | .gradientFlow => fun _ => Unit

/-- Whether `a` is a discrete-time update atom (`T = ℕ`). -/
def isDiscrete : UpdateAtom → Bool
  | .gradientFlow => false
  | _ => true

/-- Whether `a` maintains a first-order momentum buffer (`momentumBuffer` or `firstMoment`) in its
exact TorchLean state. -/
def usesMomentum : UpdateAtom → Bool
  | .momentumSgd => true
  | .adam => true
  | .adamW => true
  | .muon => true
  | _ => false

/-- Whether `a` applies gradient-adaptive or matrix/subspace preconditioning. -/
def usesAdaptivePrecond : UpdateAtom → Bool
  | .signGD => true
  | .adam => true
  | .adamW => true
  | .rmsProp => true
  | .adaGrad => true
  | .adadelta => true
  | .muon => true
  | .gaLore => true
  | _ => false

/-- Whether `a` maintains an explicit coordinatewise second-moment / squared-gradient accumulator
in TorchLean state. -/
def usesSecondMoment : UpdateAtom → Bool
  | .adam => true
  | .adamW => true
  | .rmsProp => true
  | .adaGrad => true
  | .adadelta => true
  | _ => false

/-- Update ONLY the `learningRate` field of a per-tensor optimizer state.
For `Adam.State` and `AdamW.State`, this leaves `beta1`, `beta2`, `stepCount`, and the dependent
`powers : AdamPowers beta1 beta2 stepCount` untouched. -/
def setTensorLr : (a : UpdateAtom) → {s : Shape} → ℝ → a.TensorState s → a.TensorState s
  | .gd, _, lr, st => { st with learningRate := lr }
  | .sgd, _, lr, st => { st with learningRate := lr }
  | .momentumSgd, _, lr, st => { st with learningRate := lr }
  | .signGD, _, _, st => st
  | .diagPrecondGD, _, _, st => st
  | .adam, _, lr, st => { st with learningRate := lr }
  | .adamW, _, lr, st => { st with learningRate := lr }
  | .rmsProp, _, lr, st => { st with learningRate := lr }
  | .adaGrad, _, lr, st => { st with learningRate := lr }
  | .adadelta, _, lr, st => { st with learningRate := lr }
  | .muon, _, lr, st => { st with learningRate := lr }
  | .gaLore, _, lr, st => { st with learningRate := lr }
  | .gradientFlow, _, _, st => st

/-- Lift `setTensorLr` across a full `PackState a.TensorState ps`. -/
def setPackLr (a : UpdateAtom) :
    {ps : List Shape} → PackScalars ps → PackState a.TensorState ps → PackState a.TensorState ps
  | [], .nil, .nil => .nil
  | _ :: _, .cons lr lrs, .cons st sts =>
      .cons (setTensorLr a lr st) (setPackLr a lrs sts)

/-- Override ONLY the `weightDecay` field of an `AdamW` pack state (leaving `powers` untouched). -/
def setAdamWPackWeightDecay (wd : ℝ) :
    {ps : List Shape} → PackState (Optim.AdamW.State ℝ) ps → PackState (Optim.AdamW.State ℝ) ps
  | [], .nil => .nil
  | _ :: _, .cons st sts => .cons { st with weightDecay := wd } (setAdamWPackWeightDecay wd sts)

/-- Extract the per-tensor momentum buffer (`momentumBuffer` / `firstMoment`) for any momentum
atom (`a.usesMomentum = true`). -/
def extractMomentumTensor :
    (a : UpdateAtom) → a.usesMomentum = true → {s : Shape} → a.TensorState s → Tensor ℝ s
  | .momentumSgd, _, _, st => st.momentumBuffer
  | .adam, _, _, st => st.firstMoment
  | .adamW, _, _, st => st.firstMoment
  | .muon, _, _, st => st.momentumBuffer
  | .gd, h, _, _ => nomatch h
  | .sgd, h, _, _ => nomatch h
  | .signGD, h, _, _ => nomatch h
  | .diagPrecondGD, h, _, _ => nomatch h
  | .rmsProp, h, _, _ => nomatch h
  | .adaGrad, h, _, _ => nomatch h
  | .adadelta, h, _, _ => nomatch h
  | .gaLore, h, _, _ => nomatch h
  | .gradientFlow, h, _, _ => nomatch h

/-- Extract the full momentum buffer `TensorPack ℝ ps` for any momentum atom. -/
def extractMomentumPack (a : UpdateAtom) (ha : a.usesMomentum = true) :
    {ps : List Shape} → PackState a.TensorState ps → TensorPack ℝ ps
  | [], .nil => .nil
  | _ :: _, .cons st sts =>
      .cons (extractMomentumTensor a ha st) (extractMomentumPack a ha sts)

/-- Extract the per-tensor second-moment / squared-gradient accumulator for any second-moment
adaptive atom (`a.usesSecondMoment = true`). -/
def extractSecondMomentTensor :
    (a : UpdateAtom) → a.usesSecondMoment = true → {s : Shape} → a.TensorState s → Tensor ℝ s
  | .adam, _, _, st => st.secondMoment
  | .adamW, _, _, st => st.secondMoment
  | .rmsProp, _, _, st => st.squaredGradientAverage
  | .adaGrad, _, _, st => st.squaredGradientSum
  | .adadelta, _, _, st => st.squaredGradientAverage
  | .gd, h, _, _ => nomatch h
  | .sgd, h, _, _ => nomatch h
  | .momentumSgd, h, _, _ => nomatch h
  | .signGD, h, _, _ => nomatch h
  | .diagPrecondGD, h, _, _ => nomatch h
  | .muon, h, _, _ => nomatch h
  | .gaLore, h, _, _ => nomatch h
  | .gradientFlow, h, _, _ => nomatch h

/-- Extract the full second-moment accumulator `TensorPack ℝ ps` for any second-moment atom. -/
def extractSecondMomentPack (a : UpdateAtom) (ha : a.usesSecondMoment = true) :
    {ps : List Shape} → PackState a.TensorState ps → TensorPack ℝ ps
  | [], .nil => .nil
  | _ :: _, .cons st sts =>
      .cons (extractSecondMomentTensor a ha st) (extractSecondMomentPack a ha sts)

end UpdateAtom

/-- Typed real hyperparameters for `UpdateAtom` on parameter ABI `ps`.
Supports scalar `lr`, optional per-tensor `lrPack` (for `ABCParam` / layerwise μP LRs), boolean
`trainableMask` (for frozen-layer training), and coordinatewise `diagPrecond` (`S2-GAP-2`). -/
structure UpdateConfig (a : UpdateAtom) (ps : List Shape) where
  lr : ℝ
  lrPack : Option (PackScalars ps) := none
  trainableMask : PackMask ps := PackMask.allTrue ps
  diagPrecond : PackCoord ps → ℝ := fun _ => 1
  momentum : ℝ := 0
  beta1 : ℝ := 0.9
  beta2 : ℝ := 0.999
  eps : ℝ := 1e-8
  weightDecay : ℝ := 0
  rho : ℝ := 0.9
  orthogonalizers : PackState (Optim.Muon.Orthogonalizer ℝ) ps := defaultOrthogonalizers ps
  projectors : PackState (fun s => Optim.GaLore.Projector ℝ s s) ps := defaultProjectors ps

namespace UpdateConfig

/-- Base per-tensor learning rate pack: `lrPack` if supplied, else constant `lr`. -/
def baseLrPack {a : UpdateAtom} {ps : List Shape} (cfg : UpdateConfig a ps) : PackScalars ps :=
  match cfg.lrPack with
  | some lrs => lrs
  | none => PackScalars.const ps cfg.lr

/-- Initialize per-tensor `PackState a.TensorState ps` from scalar hyperparameters and `p₀`. -/
def initPackStateAux (a : UpdateAtom) (momentum beta1 beta2 eps weightDecay rho : ℝ) :
    {ps : List Shape} →
    PackScalars ps →
    PackState (Optim.Muon.Orthogonalizer ℝ) ps →
    PackState (fun s => Optim.GaLore.Projector ℝ s s) ps →
    TensorPack ℝ ps →
    PackState a.TensorState ps
  | [], .nil, .nil, .nil, .nil => .nil
  | _ :: _, .cons lr lrs, .cons orth orths, .cons proj projs, .cons p ps =>
      let head : a.TensorState _ :=
        match a with
        | .gd => Optim.SGD.init lr p
        | .sgd => Optim.SGD.init lr p
        | .momentumSgd => Optim.MomentumSGD.init lr momentum p
        | .signGD => ()
        | .diagPrecondGD => ()
        | .adam => Optim.Adam.init lr beta1 beta2 eps p
        | .adamW => Optim.AdamW.init lr weightDecay beta1 beta2 eps p
        | .rmsProp => Optim.RMSProp.init lr rho eps p
        | .adaGrad => Optim.AdaGrad.init lr eps p
        | .adadelta => Optim.Adadelta.init lr rho eps p
        | .muon => Optim.Muon.init lr momentum orth p
        | .gaLore => { learningRate := lr, projector := proj }
        | .gradientFlow => ()
      .cons head (initPackStateAux a momentum beta1 beta2 eps weightDecay rho lrs orths projs ps)

/-- Initialize `PackState a.TensorState ps` using `cfg`. -/
def initPackState {a : UpdateAtom} {ps : List Shape} (cfg : UpdateConfig a ps)
    (p₀ : TensorPack ℝ ps) : PackState a.TensorState ps :=
  initPackStateAux a cfg.momentum cfg.beta1 cfg.beta2 cfg.eps cfg.weightDecay cfg.rho
    cfg.baseLrPack cfg.orthogonalizers cfg.projectors p₀

end UpdateConfig

/-- Learning-rate schedule with real semantic evaluation `ℕ → ℝ`. -/
inductive ScheduleSpec where
  | constant
  | cosine (lrMin : ℝ) (horizon : ℕ)
  | warmupDecay (warmupSteps : ℕ) (decay : ℕ → ℝ)
  | stepDecay (gamma : ℝ) (period : ℕ)
  | custom (factor : ℕ → ℝ)

namespace ScheduleSpec

/-- Exact real-valued scheduled learning rate at step `t : ℕ`. -/
def eval (sc : ScheduleSpec) (baseLr : ℝ) (t : ℕ) : ℝ :=
  match sc with
  | .constant => baseLr
  | .cosine lrMin T =>
      lrMin + (baseLr - lrMin) *
        (1 + Real.cos (Real.pi * ((min t T : ℕ) : ℝ) / ((max T 1 : ℕ) : ℝ))) / 2
  | .warmupDecay Tw decay =>
      if t < Tw then baseLr * (((t + 1 : ℕ) : ℝ) / ((max Tw 1 : ℕ) : ℝ))
      else baseLr * decay (t - Tw)
  | .stepDecay γ P => baseLr * γ ^ (t / max P 1)
  | .custom f => baseLr * f t

@[simp]
theorem eval_constant (baseLr : ℝ) (t : ℕ) :
    ScheduleSpec.constant.eval baseLr t = baseLr := rfl

theorem eval_cosine_zero (lrMin baseLr : ℝ) (T : ℕ) :
    (ScheduleSpec.cosine lrMin T).eval baseLr 0 = baseLr := by
  simp only [eval, Nat.zero_min, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
  ring

theorem eval_cosine_horizon (lrMin baseLr : ℝ) {T : ℕ} (hT : 0 < T) :
    (ScheduleSpec.cosine lrMin T).eval baseLr T = lrMin := by
  have hmax : max T 1 = T := max_eq_left hT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT)
  simp only [eval, min_self, hmax]
  rw [mul_div_cancel_right₀ Real.pi hTne, Real.cos_pi]
  ring

end ScheduleSpec

/-- Parameter / gradient modifiers with real semantic transforms. -/
inductive ParamModifier where
  | none
  | weightDecay (wd : ℝ)
  | gradClip (maxNorm : ℝ)
  | lora (rank : ℕ)
  | ema (decay : ℝ)
  | projection (ps : List Shape) (proj : TensorPack ℝ ps → TensorPack ℝ ps)

/-- Gradient-batching specification with real semantic gradient-estimation kernel. -/
inductive BatchSpec where
  | fullBatch
  | iidMiniBatch (batchSize : ℕ)
  | worEpoch (batchSize : ℕ)
  | stream
  | dpNoisy (batchSize : ℕ) (clipNorm noiseStd : ℝ)

/-- Initialization specification with real Borel probability-measure evaluation on `TensorPack ℝ ps`. -/
inductive InitSpec where
  | zero
  | deterministic
  | gaussian (variance : ℝ≥0)
  | fanScaled (scale : ℝ≥0)
  | xavier
  | orthogonal
  | mup (width : ℕ)
  | smallInit (scale : ℝ≥0)
  | pretrained

/-- Training horizon specification. -/
inductive HorizonSpec where
  | fixedSteps (steps : ℕ)
  | continuousTime
  | stoppingRule
  deriving DecidableEq, Repr

/-- Complete compositional deep-learning optimizer specification. -/
structure OptimizerSpec where
  init : InitSpec
  batch : BatchSpec
  update : UpdateAtom
  schedule : ScheduleSpec := .constant
  modifier : ParamModifier := .none
  horizon : HorizonSpec := .fixedSteps 1

namespace OptimizerSpec

/-- Structural predicate: deterministic transition kernel (full-batch gradient evaluation). -/
def isDeterministic (o : OptimizerSpec) : Bool :=
  match o.batch with
  | .fullBatch => true
  | _ => false

/-- Structural predicate: maintains first-order momentum buffer in TorchLean state. -/
def usesMomentum (o : OptimizerSpec) : Bool :=
  o.update.usesMomentum

/-- Structural predicate: uses gradient-adaptive or matrix/subspace preconditioning. -/
def usesAdaptivePrecond (o : OptimizerSpec) : Bool :=
  o.update.usesAdaptivePrecond

/-- Structural predicate: applies decoupled weight decay (via `.adamW` or `.weightDecay`). -/
def usesWeightDecay (o : OptimizerSpec) : Bool :=
  match o.modifier with
  | .weightDecay _ => true
  | _ => o.update == .adamW

/-- Structural predicate: applies Euclidean gradient norm clipping. -/
def usesGradClip (o : OptimizerSpec) : Bool :=
  match o.modifier with
  | .gradClip _ => true
  | _ => false

/-- Structural predicate: trains via a frozen-base LoRA adapter. -/
def usesLowRankAdapter (o : OptimizerSpec) : Bool :=
  match o.modifier with
  | .lora _ => true
  | _ => false

/-- Structural predicate: tracks an exponential moving average (EMA) parameter shadow. -/
def usesEMA (o : OptimizerSpec) : Bool :=
  match o.modifier with
  | .ema _ => true
  | _ => false

/-- Structural predicate: continuous-time ODE / gradient-flow idealization. -/
def isContinuousTime (o : OptimizerSpec) : Bool :=
  o.update == .gradientFlow || o.horizon == .continuousTime

/-- Structural predicate: uses maximal-update (`μP`) initialization scaling. -/
def usesMuPInit (o : OptimizerSpec) : Bool :=
  match o.init with
  | .mup _ => true
  | _ => false

/-- Canonical full-batch deterministic GD recipe. -/
def fullBatchGD (steps : ℕ) (init : InitSpec := .deterministic) : OptimizerSpec :=
  { init := init, batch := .fullBatch, update := .gd, horizon := .fixedSteps steps }

/-- Canonical mini-batch SGD recipe. -/
def miniBatchSGD (batchSize steps : ℕ) (init : InitSpec := .gaussian 1) : OptimizerSpec :=
  { init := init, batch := .iidMiniBatch batchSize, update := .sgd, horizon := .fixedSteps steps }

/-- Canonical SignGD recipe. -/
def signGD (batchSize steps : ℕ) (init : InitSpec := .gaussian 1) : OptimizerSpec :=
  { init := init, batch := .iidMiniBatch batchSize, update := .signGD, horizon := .fixedSteps steps }

/-- Canonical diagonal-preconditioned GD recipe. -/
def diagPrecondGD (steps : ℕ) (init : InitSpec := .deterministic) : OptimizerSpec :=
  { init := init, batch := .fullBatch, update := .diagPrecondGD, horizon := .fixedSteps steps }

/-- Canonical Adam recipe. -/
def adam (batchSize steps : ℕ) (init : InitSpec := .fanScaled 1) : OptimizerSpec :=
  { init := init, batch := .iidMiniBatch batchSize, update := .adam, horizon := .fixedSteps steps }

/-- Canonical AdamW recipe with decoupled weight decay. -/
def adamW (batchSize steps : ℕ) (wd : ℝ := 0.01) (init : InitSpec := .fanScaled 1) :
    OptimizerSpec :=
  { init := init, batch := .iidMiniBatch batchSize, update := .adamW,
    modifier := .weightDecay wd, horizon := .fixedSteps steps }

/-- Canonical Muon recipe for matrix-valued layers. -/
def muon (batchSize steps : ℕ) (init : InitSpec := .orthogonal) : OptimizerSpec :=
  { init := init, batch := .iidMiniBatch batchSize, update := .muon, horizon := .fixedSteps steps }

/-- Canonical continuous-time gradient-flow recipe. -/
def gradientFlow (init : InitSpec := .smallInit 1) : OptimizerSpec :=
  { init := init, batch := .fullBatch, update := .gradientFlow, horizon := .continuousTime }

/-- Attach decoupled weight decay to any `OptimizerSpec`. -/
def withWeightDecay (o : OptimizerSpec) (wd : ℝ) : OptimizerSpec :=
  { o with modifier := .weightDecay wd }

/-- Attach Euclidean gradient clipping to any `OptimizerSpec`. -/
def withGradClip (o : OptimizerSpec) (maxNorm : ℝ) : OptimizerSpec :=
  { o with modifier := .gradClip maxNorm }

/-- Attach a frozen-base LoRA adapter of rank `r` to any `OptimizerSpec`. -/
def withLoRA (o : OptimizerSpec) (r : ℕ) : OptimizerSpec :=
  { o with init := .pretrained, modifier := .lora r }

/-- Attach an EMA parameter shadow with decay `decay` to any `OptimizerSpec`. -/
def withEMA (o : OptimizerSpec) (decay : ℝ) : OptimizerSpec :=
  { o with modifier := .ema decay }

/-- Attach a data-dependent stopping rule to any `OptimizerSpec`. -/
def withStoppingRule (o : OptimizerSpec) : OptimizerSpec :=
  { o with horizon := .stoppingRule }

end OptimizerSpec

/-! ## Real Borel Probability-Measure Evaluation for `InitSpec` and `BatchSpec` -/

/-- `packOfCoord` is continuous (hence Borel measurable) on `(PackCoord ps → ℝ) → TensorPack ℝ ps`. -/
theorem continuous_packOfCoord (ps : List Shape) :
    Continuous (packOfCoord (ps := ps)) := by
  have hcont : Continuous (fun f : PackCoord ps → ℝ =>
      (packToEuclideanIsometry ps).symm (WithLp.toLp 2 f)) :=
    (packToEuclideanIsometry ps).symm.continuous.comp (PiLp.continuous_toLp 2 _)
  have heq : (fun f : PackCoord ps → ℝ =>
      (packToEuclideanIsometry ps).symm (WithLp.toLp 2 f)) = packOfCoord := by
    funext f
    rfl
  rwa [heq] at hcont

theorem measurable_packOfCoord (ps : List Shape) :
    Measurable (packOfCoord (ps := ps)) :=
  (continuous_packOfCoord ps).measurable

/-- Product centered Gaussian measure on `TensorPack ℝ ps` with per-coordinate variances `v`. -/
def packGaussianMeasure {ps : List Shape} (v : PackCoord ps → ℝ≥0) :
    Measure (TensorPack ℝ ps) :=
  (Measure.pi fun c : PackCoord ps => gaussianReal 0 (v c)).map packOfCoord

instance isProbabilityMeasure_packGaussianMeasure {ps : List Shape} (v : PackCoord ps → ℝ≥0) :
    IsProbabilityMeasure (packGaussianMeasure v) := by
  unfold packGaussianMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_packOfCoord ps).aemeasurable).mpr
    inferInstance

/-- Fan-in dimension extracted from a tensor shape (at least `1` so division is guarded). -/
def shapeFanIn : Shape → ℕ
  | [] => 1
  | [d] => max d 1
  | _ :: dIn :: _ => max dIn 1

/-- Fan-out dimension extracted from a tensor shape (at least `1`). -/
def shapeFanOut : Shape → ℕ
  | [] => 1
  | dOut :: _ => max dOut 1

/-- Per-tensor variance pack for `InitSpec.fanScaled` (`scale / fanIn`). -/
def fanScaledVarPack (scale : ℝ≥0) : (ps : List Shape) → PackState (fun _ => ℝ≥0) ps
  | [] => .nil
  | s :: ss => .cons (scale / (shapeFanIn s : ℝ≥0)) (fanScaledVarPack scale ss)

/-- Per-tensor variance pack for `InitSpec.xavier` (`2 / (fanIn + fanOut)`). -/
def xavierVarPack : (ps : List Shape) → PackState (fun _ => ℝ≥0) ps
  | [] => .nil
  | s :: ss => .cons ((2 : ℝ≥0) / ((shapeFanIn s + shapeFanOut s : ℕ) : ℝ≥0)) (xavierVarPack ss)

/-- Coordinatewise lookup on a `PackState (fun _ => ℝ≥0) ps`. -/
def nnrealPackGetCoord : {ps : List Shape} → PackState (fun _ => ℝ≥0) ps → PackCoord ps → ℝ≥0
  | [], .nil, i => Empty.elim i
  | _ :: _, .cons v _, .inl _ => v
  | _ :: _, .cons _ vs, .inr c => nnrealPackGetCoord vs c

/-- Real Borel probability-measure semantics of `InitSpec` on `TensorPack ℝ ps`.
`ref` provides the reference pack for `.deterministic`, `.orthogonal`, and `.pretrained`. -/
def InitSpec.evalMeasure (init : InitSpec) (ps : List Shape) (ref : TensorPack ℝ ps := 0) :
    Measure (TensorPack ℝ ps) :=
  match init with
  | .zero => Measure.dirac 0
  | .deterministic => Measure.dirac ref
  | .gaussian v => packGaussianMeasure (fun _ => v)
  | .fanScaled s => packGaussianMeasure (nnrealPackGetCoord (fanScaledVarPack s ps))
  | .xavier => packGaussianMeasure (nnrealPackGetCoord (xavierVarPack ps))
  | .orthogonal => Measure.dirac ref
  | .mup width =>
      packGaussianMeasure (fun c =>
        ⟨(((ABCParam.mupAbsorbed ps).initScalePack ((max width 1 : ℕ) : ℝ)).getCoord c) ^ 2,
          sq_nonneg _⟩)
  | .smallInit s => packGaussianMeasure (fun _ => s * s)
  | .pretrained => Measure.dirac ref

/-- Every `InitSpec` evaluates to a genuine Borel probability measure on `TensorPack ℝ ps`. -/
theorem InitSpec.isProbabilityMeasure_evalMeasure (init : InitSpec) (ps : List Shape)
    (ref : TensorPack ℝ ps := 0) :
    IsProbabilityMeasure (init.evalMeasure ps ref) := by
  cases init with
  | zero => simp only [InitSpec.evalMeasure]; infer_instance
  | deterministic => simp only [InitSpec.evalMeasure]; infer_instance
  | gaussian _ => exact isProbabilityMeasure_packGaussianMeasure _
  | fanScaled _ => exact isProbabilityMeasure_packGaussianMeasure _
  | xavier => exact isProbabilityMeasure_packGaussianMeasure _
  | orthogonal => simp only [InitSpec.evalMeasure]; infer_instance
  | mup _ => exact isProbabilityMeasure_packGaussianMeasure _
  | smallInit _ => exact isProbabilityMeasure_packGaussianMeasure _
  | pretrained => simp only [InitSpec.evalMeasure]; infer_instance

/-- Euclidean gradient norm clipping on `TensorPack ℝ ps`. -/
def clipGradPack {ps : List Shape} (maxNorm : ℝ) (g : TensorPack ℝ ps) : TensorPack ℝ ps :=
  if ‖g‖ ≤ maxNorm then g else (maxNorm / ‖g‖) • g

/-- Soundness of gradient clipping: for any `0 ≤ maxNorm`, `‖clipGradPack maxNorm g‖ ≤ maxNorm`. -/
theorem gradClip_norm_le {ps : List Shape} {maxNorm : ℝ} (hC : 0 ≤ maxNorm)
    (g : TensorPack ℝ ps) :
    ‖clipGradPack maxNorm g‖ ≤ maxNorm := by
  unfold clipGradPack
  split_ifs with h
  · exact h
  · have hlt : maxNorm < ‖g‖ := lt_of_not_ge h
    have hgpos : 0 < ‖g‖ := lt_of_le_of_lt hC hlt
    have hdiv_nonneg : 0 ≤ maxNorm / ‖g‖ := div_nonneg hC (le_of_lt hgpos)
    rw [norm_smul, Real.norm_of_nonneg hdiv_nonneg, div_mul_cancel₀ _ (ne_of_gt hgpos)]

theorem gradClip_eq_self_of_norm_le {ps : List Shape} {maxNorm : ℝ} {g : TensorPack ℝ ps}
    (h : ‖g‖ ≤ maxNorm) :
    clipGradPack maxNorm g = g := by
  simp [clipGradPack, h]

@[simp]
theorem gradClip_zero {ps : List Shape} {maxNorm : ℝ} (hC : 0 ≤ maxNorm) :
    clipGradPack maxNorm (0 : TensorPack ℝ ps) = 0 := by
  apply gradClip_eq_self_of_norm_le
  simpa using hC

/-- Semantic gradient-estimation kernel for `BatchSpec` on a dataset `d : Fin n → Z`.
* `.fullBatch`: `Measure.dirac (fullGrad d θ)` (deterministic);
* `.iidMiniBatch b`: uniform draw of `b` indices with replacement, averaged `perExGrad`
  (explicitly guarded at `n = 0 ∨ b = 0`);
* `.worEpoch b`: uniform injective draw of `b` indices without replacement, averaged `perExGrad`
  (explicitly guarded at `b = 0 ∨ n < b`);
* `.stream`: single-example deterministic stream evaluation at index `t % n` (guarded at `n = 0`);
* `.dpNoisy b C σ`: clipped per-example gradients averaged + isotropic Gaussian noise
  `N(0, σ² I)`. -/
def BatchSpec.gradMeasure {Z : Type*} {n : ℕ} {ps : List Shape}
    (bs : BatchSpec)
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
    (t : ℕ) (d : Fin n → Z) (θ : TensorPack ℝ ps) : Measure (TensorPack ℝ ps) :=
  match bs with
  | .fullBatch => Measure.dirac (fullGrad d θ)
  | .iidMiniBatch b =>
      if 0 < n ∧ 0 < b then
        (uniformOn (Set.univ : Set (Fin b → Fin n))).map
          (fun idx => (b : ℝ)⁻¹ • ∑ j : Fin b, perExGrad (d (idx j)) θ)
      else Measure.dirac 0
  | .worEpoch b =>
      if 0 < b ∧ b ≤ n then
        (uniformOn {idx : Fin b → Fin n | Function.Injective idx}).map
          (fun idx => (b : ℝ)⁻¹ • ∑ j : Fin b, perExGrad (d (idx j)) θ)
      else Measure.dirac 0
  | .stream =>
      if h : 0 < n then
        Measure.dirac (perExGrad (d ⟨t % n, Nat.mod_lt t h⟩) θ)
      else Measure.dirac 0
  | .dpNoisy b clipNorm noiseStd =>
      let noiseLaw : Measure (TensorPack ℝ ps) :=
        packGaussianMeasure (fun _ => ⟨noiseStd ^ 2, sq_nonneg noiseStd⟩)
      if 0 < n ∧ 0 < b then
        (uniformOn (Set.univ : Set (Fin b → Fin n))).bind fun idx =>
          noiseLaw.map fun ξ =>
            ((b : ℝ)⁻¹ • ∑ j : Fin b, clipGradPack clipNorm (perExGrad (d (idx j)) θ)) + ξ
      else noiseLaw

/-- Every branch of `BatchSpec.gradMeasure` produces a genuine probability measure (zero empty-set
`uniformOn ∅ = 0` junk). -/
theorem BatchSpec.isProbabilityMeasure_gradMeasure {Z : Type*} {n : ℕ} {ps : List Shape}
    (bs : BatchSpec)
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
    (t : ℕ) (d : Fin n → Z) (θ : TensorPack ℝ ps) :
    IsProbabilityMeasure (bs.gradMeasure fullGrad perExGrad t d θ) := by
  cases bs with
  | fullBatch =>
    simp only [BatchSpec.gradMeasure]
    infer_instance
  | iidMiniBatch b =>
    simp only [BatchSpec.gradMeasure]
    split_ifs with h
    · have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
      have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin b → Fin n))) :=
        isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable _).aemeasurable).mpr inferInstance
    · infer_instance
  | worEpoch b =>
    simp only [BatchSpec.gradMeasure]
    split_ifs with h
    · have hne : ({idx : Fin b → Fin n | Function.Injective idx}).Nonempty :=
        ⟨Fin.castLE h.2, Fin.castLE_injective h.2⟩
      have : IsProbabilityMeasure
          (uniformOn {idx : Fin b → Fin n | Function.Injective idx}) :=
        isProbabilityMeasure_uniformOn (Set.toFinite _) hne
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable _).aemeasurable).mpr inferInstance
    · infer_instance
  | stream =>
    simp only [BatchSpec.gradMeasure]
    split_ifs <;> infer_instance
  | dpNoisy b clipNorm noiseStd =>
    simp only [BatchSpec.gradMeasure]
    split_ifs with h
    · have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
      have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin b → Fin n))) :=
        isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
      have hnoise : IsProbabilityMeasure
          (packGaussianMeasure (ps := ps) (fun _ => ⟨noiseStd ^ 2, sq_nonneg noiseStd⟩)) :=
        isProbabilityMeasure_packGaussianMeasure _
      refine ⟨?_⟩
      have hmeas : Measurable (fun idx : Fin b → Fin n =>
          (packGaussianMeasure (ps := ps) (fun _ => ⟨noiseStd ^ 2, sq_nonneg noiseStd⟩)).map
            (fun ξ => ((b : ℝ)⁻¹ • ∑ j : Fin b,
              clipGradPack clipNorm (perExGrad (d (idx j)) θ)) + ξ)) :=
        measurable_of_countable _
      rw [Measure.bind_apply MeasurableSet.univ hmeas.aemeasurable]
      have hprob : ∀ idx : Fin b → Fin n,
          ((packGaussianMeasure (ps := ps) (fun _ => ⟨noiseStd ^ 2, sq_nonneg noiseStd⟩)).map
            (fun ξ => ((b : ℝ)⁻¹ • ∑ j : Fin b,
              clipGradPack clipNorm (perExGrad (d (idx j)) θ)) + ξ)) Set.univ = 1 := by
        intro idx
        have hadd : Measurable (fun ξ : TensorPack ℝ ps =>
            ((b : ℝ)⁻¹ • ∑ j : Fin b,
              clipGradPack clipNorm (perExGrad (d (idx j)) θ)) + ξ) :=
          measurable_const_add _
        exact ((Measure.isProbabilityMeasure_map_iff hadd.aemeasurable).mpr hnoise).measure_univ
      simp_rw [hprob]
      rw [lintegral_const, one_mul, measure_univ]
    · exact isProbabilityMeasure_packGaussianMeasure _

/-! ## Semantic Single-Step Execution (`applyOneStep`) and `evalDiscrete` / `evalContinuous` -/

/-- Decoupled parameter weight decay across a `TensorPack ℝ ps` matching TorchLean's `AdamW`
decoupled step `p ← p - (lr * wd) * p`. -/
def applyDecoupledWeightDecay :
    {ps : List Shape} → PackScalars ps → ℝ → TensorPack ℝ ps → TensorPack ℝ ps
  | [], .nil, _, .nil => .nil
  | _ :: _, .cons lr lrs, wd, .cons t ts =>
      .cons (Tensor.subSpec t (Tensor.scaleSpec t (lr * wd)))
            (applyDecoupledWeightDecay lrs wd ts)

theorem packCoordGet_applyDecoupledWeightDecay {ps : List Shape} (lrs : PackScalars ps)
    (wd : ℝ) (p : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (applyDecoupledWeightDecay lrs wd p) c =
      (1 - lrs.getCoord c * wd) * packCoordGet p c := by
  induction ps with
  | nil => exact Empty.elim c
  | cons s _ ih =>
    cases lrs with
    | cons lr ls =>
      cases p with
      | cons t ts =>
        cases c with
        | inl c =>
          simp only [applyDecoupledWeightDecay, packCoordGet, PackScalars.getCoord,
            Tensor.subSpec, Tensor.scaleSpec, Tensor.map,
            TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply]
          ring
        | inr c => exact ih ls ts c

/-- Scheduled per-tensor learning-rate pack at step `t : ℕ`. -/
def effectiveLrPack {ps : List Shape} (spec : OptimizerSpec)
    (cfg : UpdateConfig spec.update ps) (t : ℕ) : PackScalars ps :=
  cfg.baseLrPack.map (fun base => spec.schedule.eval base t)

theorem effectiveLrPack_constant_none {ps : List Shape} (spec : OptimizerSpec)
    (hsched : spec.schedule = .constant) (cfg : UpdateConfig spec.update ps)
    (hlr : cfg.lrPack = none) (t : ℕ) :
    effectiveLrPack spec cfg t = PackScalars.const ps cfg.lr := by
  unfold effectiveLrPack UpdateConfig.baseLrPack
  rw [hlr, hsched]
  simp only [ScheduleSpec.eval_constant]
  exact PackState.map_id (PackScalars.const ps cfg.lr)

/-- Effective decoupled weight-decay coefficient used by `(spec, cfg)`. -/
def OptimizerSpec.effectiveWeightDecay {ps : List Shape} (spec : OptimizerSpec)
    (cfg : UpdateConfig spec.update ps) : ℝ :=
  match spec.modifier with
  | .weightDecay wd => wd
  | _ => if spec.update = .adamW then cfg.weightDecay else 0

/-- Pure per-atom one-step update on `PackStep a.TensorState ps` at scheduled learning rates `lrs`.
Uses TorchLean `liftPackUpdate` for all TorchLean-backed atoms (updating ONLY `learningRate` so
dependent `AdamPowers` caches stay valid), and exact coordinatewise formulas for `signGD` and
`diagPrecondGD`. -/
def stepAtomPack :
    {ps : List Shape} → (a : UpdateAtom) → UpdateConfig a ps → PackScalars ps →
    PackState a.TensorState ps → TensorPack ℝ ps → TensorPack ℝ ps →
    PackStep a.TensorState ps
  | _, .gd, _, lrs, st, p, g =>
      liftPackUpdate (Optim.TensorOptimizer.sgd 0) (UpdateAtom.setPackLr .gd lrs st) p g
  | _, .sgd, _, lrs, st, p, g =>
      liftPackUpdate (Optim.TensorOptimizer.sgd 0) (UpdateAtom.setPackLr .sgd lrs st) p g
  | _, .momentumSgd, _, lrs, st, p, g =>
      liftPackUpdate (Optim.TensorOptimizer.momentumSGD 0 0)
        (UpdateAtom.setPackLr .momentumSgd lrs st) p g
  | _, .signGD, _, lrs, st, p, g =>
      (st, packOfCoord fun c =>
        packCoordGet p c - lrs.getCoord c * realSign (packCoordGet g c))
  | _, .diagPrecondGD, cfg, lrs, st, p, g =>
      (st, packOfCoord fun c =>
        packCoordGet p c - lrs.getCoord c * cfg.diagPrecond c * packCoordGet g c)
  | _, .adam, _, lrs, st, p, g =>
      liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
        (UpdateAtom.setPackLr .adam lrs st) p g
  | _, .adamW, _, lrs, st, p, g =>
      liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
        (UpdateAtom.setPackLr .adamW lrs st) p g
  | _, .rmsProp, _, lrs, st, p, g =>
      liftPackUpdate (Optim.TensorOptimizer.rmsprop 0 0 0)
        (UpdateAtom.setPackLr .rmsProp lrs st) p g
  | _, .adaGrad, _, lrs, st, p, g =>
      liftPackUpdate (Optim.TensorOptimizer.adagrad 0 0)
        (UpdateAtom.setPackLr .adaGrad lrs st) p g
  | _, .adadelta, _, lrs, st, p, g =>
      liftPackUpdate (Optim.TensorOptimizer.adadelta 0 0 0)
        (UpdateAtom.setPackLr .adadelta lrs st) p g
  | _, .muon, _, lrs, st, p, g =>
      liftPackUpdate (Optim.TensorOptimizer.muon 0 0)
        (UpdateAtom.setPackLr .muon lrs st) p g
  | _, .gaLore, _, lrs, st, p, g =>
      liftPackUpdate (gaLoreTensorOptimizer 0)
        (UpdateAtom.setPackLr .gaLore lrs st) p g
  | _, .gradientFlow, _, _, st, p, _ => (st, p)

/-- Semantic state space determined by `(spec.update, spec.modifier)` on ABI `ps`.
* `.ema _`: pairs active `PackStep` with EMA shadow `TensorPack ℝ ps`;
* `.lora _`: pairs trainable adapter `PackStep` with frozen base parameters `TensorPack ℝ ps`;
* all others: `PackStep spec.update.TensorState ps`. -/
abbrev OptimizerSpec.StateType (spec : OptimizerSpec) (ps : List Shape) : Type :=
  match spec.modifier with
  | .ema _ => PackStep spec.update.TensorState ps × TensorPack ℝ ps
  | .lora _ => PackStep spec.update.TensorState ps × TensorPack ℝ ps
  | _ => PackStep spec.update.TensorState ps

/-- Extract the underlying `PackStep` (optimizer auxiliary state + active trainable pack) from
`spec.StateType ps`. -/
def OptimizerSpec.activeStep {ps : List Shape} (spec : OptimizerSpec) :
    spec.StateType ps → PackStep spec.update.TensorState ps :=
  match h : spec.modifier with
  | .ema _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps × TensorPack ℝ ps).1
  | .lora _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps × TensorPack ℝ ps).1
  | .none => fun u => cast (by simp [OptimizerSpec.StateType, h]) u
  | .weightDecay _ => fun u => cast (by simp [OptimizerSpec.StateType, h]) u
  | .gradClip _ => fun u => cast (by simp [OptimizerSpec.StateType, h]) u
  | .projection _ _ => fun u => cast (by simp [OptimizerSpec.StateType, h]) u

/-- Extract the effective model parameters returned by `DiscreteAlgorithm.params`.
For `.ema`, returns the EMA shadow parameters; for `.lora`, returns `frozenBase + adapter`;
otherwise returns the active parameter pack. -/
def OptimizerSpec.extractParams {ps : List Shape} (spec : OptimizerSpec) :
    spec.StateType ps → TensorPack ℝ ps :=
  match h : spec.modifier with
  | .ema _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps × TensorPack ℝ ps).2
  | .lora _ => fun u =>
      let pair : PackStep spec.update.TensorState ps × TensorPack ℝ ps :=
        cast (by simp [OptimizerSpec.StateType, h]) u
      pair.2 + pair.1.2
  | .none => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps).2
  | .weightDecay _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps).2
  | .gradClip _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps).2
  | .projection _ _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps).2

/-- Point at which gradients are evaluated during a training step.
For `.ema`, gradients are evaluated at the active (non-EMA) weights; for `.lora`, at
`frozenBase + adapter`; otherwise at the active parameter pack. -/
def OptimizerSpec.gradEvalPoint {ps : List Shape} (spec : OptimizerSpec) :
    spec.StateType ps → TensorPack ℝ ps :=
  match h : spec.modifier with
  | .ema _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps × TensorPack ℝ ps).1.2
  | .lora _ => fun u =>
      let pair : PackStep spec.update.TensorState ps × TensorPack ℝ ps :=
        cast (by simp [OptimizerSpec.StateType, h]) u
      pair.2 + pair.1.2
  | .none => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps).2
  | .weightDecay _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps).2
  | .gradClip _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps).2
  | .projection _ _ => fun u => (cast (by simp [OptimizerSpec.StateType, h]) u :
      PackStep spec.update.TensorState ps).2

/-- Initialize `spec.StateType ps` from an initial parameter pack `p₀`.
For `.lora`, stores `p₀` as the frozen base and initializes the trainable adapter at `0`;
for `.ema`, initializes both active weights and EMA shadow at `p₀`. -/
def OptimizerSpec.initState {ps : List Shape} (spec : OptimizerSpec)
    (cfg : UpdateConfig spec.update ps) (p₀ : TensorPack ℝ ps) : spec.StateType ps :=
  match h : spec.modifier with
  | .ema _ =>
      cast (by simp [OptimizerSpec.StateType, h]) ((cfg.initPackState p₀, p₀), p₀)
  | .lora _ =>
      cast (by simp [OptimizerSpec.StateType, h]) ((cfg.initPackState 0, (0 : TensorPack ℝ ps)), p₀)
  | .none =>
      cast (by simp [OptimizerSpec.StateType, h]) (cfg.initPackState p₀, p₀)
  | .weightDecay _ =>
      cast (by simp [OptimizerSpec.StateType, h]) (cfg.initPackState p₀, p₀)
  | .gradClip _ =>
      cast (by simp [OptimizerSpec.StateType, h]) (cfg.initPackState p₀, p₀)
  | .projection _ _ =>
      cast (by simp [OptimizerSpec.StateType, h]) (cfg.initPackState p₀, p₀)

/-- Extract the momentum buffer `TensorPack ℝ ps` from any `spec.StateType ps` when
`spec.usesMomentum = true`. -/
def OptimizerSpec.extractMomentum {ps : List Shape} (spec : OptimizerSpec)
    (hm : spec.usesMomentum = true) (u : spec.StateType ps) : TensorPack ℝ ps :=
  UpdateAtom.extractMomentumPack spec.update hm (spec.activeStep u).1

/-- Extract the second-moment accumulator `TensorPack ℝ ps` from `spec.StateType ps` when
`spec.update.usesSecondMoment = true`. -/
def OptimizerSpec.extractSecondMoment {ps : List Shape} (spec : OptimizerSpec)
    (hv : spec.update.usesSecondMoment = true) (u : spec.StateType ps) : TensorPack ℝ ps :=
  UpdateAtom.extractSecondMomentPack spec.update hv (spec.activeStep u).1

/-- Run one masked base-atom update on `(st, p)` with gradient `g`, enforcing `cfg.trainableMask`
on both gradient masking and frozen-tensor weight preservation. -/
def applyMaskedAtomStep {ps : List Shape} (a : UpdateAtom) (cfg : UpdateConfig a ps)
    (lrs : PackScalars ps) (u : PackStep a.TensorState ps) (g : TensorPack ℝ ps) :
    PackStep a.TensorState ps :=
  let gMasked := applyPackMask cfg.trainableMask g
  let res := stepAtomPack a cfg lrs u.1 u.2 gMasked
  (res.1, blendByPackMask cfg.trainableMask res.2 u.2)

/-- Run one decoupled weight-decay step for atom `a`:
for `.adamW`, overrides `weightDecay := wd` inside `AdamW.State` (avoiding double-decay while
preserving `AdamPowers`); for all other atoms, applies `applyDecoupledWeightDecay` to trainable
tensors prior to `applyMaskedAtomStep`. -/
def applyWeightDecayAtomStep {ps : List Shape} :
    (a : UpdateAtom) → UpdateConfig a ps → PackScalars ps → ℝ →
    PackStep a.TensorState ps → TensorPack ℝ ps → PackStep a.TensorState ps
  | .adamW, cfg, lrs, wd, cur, g =>
      applyMaskedAtomStep .adamW cfg lrs (UpdateAtom.setAdamWPackWeightDecay wd cur.1, cur.2) g
  | a, cfg, lrs, wd, cur, g =>
      let decayed := blendByPackMask cfg.trainableMask
        (applyDecoupledWeightDecay lrs wd cur.2) cur.2
      applyMaskedAtomStep a cfg lrs (cur.1, decayed) g

/-- Apply one complete optimizer step including:
* scheduled per-tensor learning rates (`effectiveLrPack`),
* `ParamModifier.gradClip` pre-gradient norm clipping,
* `ParamModifier.weightDecay` decoupled parameter decay (without double-decaying `.adamW`),
* `cfg.trainableMask` gradient masking and frozen-tensor preservation,
* `ParamModifier.projection`, `ParamModifier.ema`, and `ParamModifier.lora` frozen-base
  preservation. -/
def applyOneStep {ps : List Shape} (spec : OptimizerSpec)
    (cfg : UpdateConfig spec.update ps) (t : ℕ)
    (u : spec.StateType ps) (g : TensorPack ℝ ps) : spec.StateType ps :=
  let lrs := effectiveLrPack spec cfg t
  match h : spec.modifier with
  | .none =>
      let cur : PackStep spec.update.TensorState ps := cast (by simp [OptimizerSpec.StateType, h]) u
      cast (by simp [OptimizerSpec.StateType, h]) (applyMaskedAtomStep spec.update cfg lrs cur g)
  | .weightDecay wd =>
      let cur : PackStep spec.update.TensorState ps := cast (by simp [OptimizerSpec.StateType, h]) u
      cast (by simp [OptimizerSpec.StateType, h])
        (applyWeightDecayAtomStep spec.update cfg lrs wd cur g)
  | .gradClip maxNorm =>
      let cur : PackStep spec.update.TensorState ps := cast (by simp [OptimizerSpec.StateType, h]) u
      let gClip := clipGradPack maxNorm g
      cast (by simp [OptimizerSpec.StateType, h])
        (applyMaskedAtomStep spec.update cfg lrs cur gClip)
  | .lora _ =>
      let pair : PackStep spec.update.TensorState ps × TensorPack ℝ ps :=
        cast (by simp [OptimizerSpec.StateType, h]) u
      let nextAdapter := applyMaskedAtomStep spec.update cfg lrs pair.1 g
      cast (by simp [OptimizerSpec.StateType, h]) (nextAdapter, pair.2)
  | .ema decay =>
      let pair : PackStep spec.update.TensorState ps × TensorPack ℝ ps :=
        cast (by simp [OptimizerSpec.StateType, h]) u
      let nextActive := applyMaskedAtomStep spec.update cfg lrs pair.1 g
      let nextShadow := decay • pair.2 + (1 - decay) • nextActive.2
      cast (by simp [OptimizerSpec.StateType, h]) (nextActive, nextShadow)
  | .projection ps' proj =>
      let cur : PackStep spec.update.TensorState ps := cast (by simp [OptimizerSpec.StateType, h]) u
      let next := applyMaskedAtomStep spec.update cfg lrs cur g
      let projected :=
        if hps : ps' = ps then
          TensorPack.cast hps (proj (TensorPack.cast hps.symm next.2))
        else next.2
      cast (by simp [OptimizerSpec.StateType, h]) (next.1, projected)

/-- **Real Semantic Evaluation (Discrete `T = ℕ`)**:
Produces a genuine `DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)`
(embedding into `Algorithm ℕ ...`) whose step transitions bind `spec.batch.gradMeasure` into
`Measure.dirac (applyOneStep spec cfg t u g)`. -/
def OptimizerSpec.evalDiscrete {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (_hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps)
    (initParamLaw : Measure (TensorPack ℝ ps))
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
    [MeasurableSpace (spec.StateType ps)] :
    DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps) where
  init := initParamLaw.map (spec.initState cfg)
  step := fun t d u =>
    (spec.batch.gradMeasure fullGrad perExGrad t d (spec.gradEvalPoint u)).bind
      (fun g => Measure.dirac (applyOneStep spec cfg t u g))
  params := spec.extractParams

/-- **Real Semantic Evaluation (Continuous `T = ℝ≥0`)**:
Given a continuous gradient-flow (or Clarke differential-inclusion) solution map `traj` satisfying
`traj d 0 p = p`, produces a genuine `FlowAlgorithm D (TensorPack ℝ ps) (TensorPack ℝ ps)`
(embedding into `Algorithm ℝ≥0 ...`). -/
def OptimizerSpec.evalContinuous {D : Type*} {ps : List Shape}
    (spec : OptimizerSpec) (_hcont : spec.update = .gradientFlow)
    (initParamLaw : Measure (TensorPack ℝ ps))
    (traj : D → ℝ≥0 → TensorPack ℝ ps → TensorPack ℝ ps)
    (htraj0 : ∀ d p, traj d 0 p = p) :
    FlowAlgorithm D (TensorPack ℝ ps) (TensorPack ℝ ps) where
  init := initParamLaw
  traj := traj
  traj_zero := htraj0
  params := id

/-! ## Mandatory Kernel-Proved Semantic Soundness Theorems -/

/-- Auxiliary Dirac bind lemma requiring only `[MeasurableSingletonClass α]` (automatic on Borel
`TensorPack ℝ ps`), with ZERO measurability requirement on `f : α → Measure β`. -/
theorem dirac_bind_any {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (a : α) (f : α → Measure β) :
    (Measure.dirac a).bind f = f a := by
  have h_ae : f =ᵐ[Measure.dirac a] fun _ => f a := by
    change ∀ᵐ x ∂(Measure.dirac a), f x = f a
    rw [MeasureTheory.ae_iff, Measure.dirac_apply a]
    exact Set.indicator_of_notMem (by simp) _
  have hmeas : AEMeasurable f (Measure.dirac a) :=
    ⟨fun _ => f a, measurable_const, h_ae⟩
  ext s hs
  rw [Measure.bind_apply hs hmeas]
  have h_ae_s : (fun x => f x s) =ᵐ[Measure.dirac a] fun _ => f a s :=
    h_ae.mono fun x hx => congrArg (fun μ : Measure β => μ s) hx
  rw [lintegral_congr_ae h_ae_s, lintegral_const, Measure.dirac_apply_of_mem (Set.mem_univ a),
    mul_one]

/-- Auxiliary Dirac pushforward lemma requiring only `[MeasurableSingletonClass α]` (automatic on
Borel `TensorPack ℝ ps`), with ZERO measurability requirement on `f : α → β`. -/
theorem map_dirac_any {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (a : α) (f : α → β) :
    (Measure.dirac a).map f = Measure.dirac (f a) := by
  have h_ae : f =ᵐ[Measure.dirac a] fun _ => f a := by
    change ∀ᵐ x ∂(Measure.dirac a), f x = f a
    rw [MeasureTheory.ae_iff, Measure.dirac_apply a]
    exact Set.indicator_of_notMem (by simp) _
  rw [Measure.map_congr h_ae, Measure.map_const, Measure.dirac_apply_of_mem (Set.mem_univ a),
    one_smul]

/-! ### 1. Determinism Soundness (`isDeterministic`) -/

/-- **Theorem 1 (Determinism soundness)**: Whenever `spec.isDeterministic = true`, `evalDiscrete`
has exact Dirac transitions applying `applyOneStep` to `fullGrad`. -/
theorem evalDiscrete_deterministic_of_isDeterministic {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (hdet : spec.isDeterministic = true)
    (cfg : UpdateConfig spec.update ps)
    (initParamLaw : Measure (TensorPack ℝ ps))
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
    [MeasurableSpace (spec.StateType ps)]
    (t : ℕ) (d : Fin n → Z) (u : spec.StateType ps) :
    (spec.evalDiscrete hdisc cfg initParamLaw fullGrad perExGrad).step t d u =
      Measure.dirac (applyOneStep spec cfg t u (fullGrad d (spec.gradEvalPoint u))) := by
  have hbatch : spec.batch = .fullBatch := by
    unfold OptimizerSpec.isDeterministic at hdet
    cases hb : spec.batch with
    | fullBatch => rfl
    | iidMiniBatch _ => simp [hb] at hdet
    | worEpoch _ => simp [hb] at hdet
    | stream => simp [hb] at hdet
    | dpNoisy _ _ _ => simp [hb] at hdet
  simp only [OptimizerSpec.evalDiscrete, hbatch, BatchSpec.gradMeasure]
  exact dirac_bind_any _ _

/-- Determinism trajectory corollary: from a Dirac parameter initialization `Measure.dirac p₀`,
every iterate `t` of a deterministic `evalDiscrete` algorithm has exact Dirac `stateLaw` tracking
`DiscreteAlgorithm.detIterate`. -/
theorem evalDiscrete_stateLaw_eq_dirac_of_isDeterministic {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (hdet : spec.isDeterministic = true)
    (cfg : UpdateConfig spec.update ps) (p₀ : TensorPack ℝ ps)
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
    [MeasurableSpace (spec.StateType ps)]
    (d : Fin n → Z)
    (hmeas : ∀ t, Measurable
      ((spec.evalDiscrete hdisc cfg (Measure.dirac p₀) fullGrad perExGrad).step t d))
    (t : ℕ) :
    (spec.evalDiscrete hdisc cfg (Measure.dirac p₀) fullGrad perExGrad).stateLaw d t =
      Measure.dirac (DiscreteAlgorithm.detIterate
        (fun k d' u => applyOneStep spec cfg k u (fullGrad d' (spec.gradEvalPoint u)))
        d (spec.initState cfg p₀) t) := by
  apply DiscreteAlgorithm.stateLaw_eq_dirac_of_deterministic
  · exact map_dirac_any p₀ (spec.initState cfg)
  · intro k u
    exact evalDiscrete_deterministic_of_isDeterministic spec hdisc hdet cfg (Measure.dirac p₀)
      fullGrad perExGrad k d u
  · exact hmeas

/-! ### 2. Momentum Soundness (`usesMomentum`) -/

private theorem liftPackUpdate_momentumSGD_buffers {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.MomentumSGD.State ℝ) ps)
    (p g : TensorPack ℝ ps) (i : Fin ps.length) :
    ((liftPackUpdate (Optim.TensorOptimizer.momentumSGD 0 0)
      (UpdateAtom.setPackLr .momentumSgd lrs sts) p g).1.get i).momentumBuffer =
    Optim.updateMomentumBuffer (sts.get i).momentumBuffer (sts.get i).momentum
      (tensorPackGet g i) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact ih _ _ _ _ k

private theorem liftPackUpdate_muon_buffers {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.Muon.State ℝ) ps)
    (p g : TensorPack ℝ ps) (i : Fin ps.length) :
    ((liftPackUpdate (Optim.TensorOptimizer.muon 0 0)
      (UpdateAtom.setPackLr .muon lrs sts) p g).1.get i).momentumBuffer =
    Optim.updateMomentumBuffer (sts.get i).momentumBuffer (sts.get i).momentum
      (tensorPackGet g i) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact ih _ _ _ _ k

private theorem liftPackUpdate_adam_firstMoment_stepCount {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.Adam.State ℝ) ps)
    (p g : TensorPack ℝ ps) (i : Fin ps.length) :
    ((liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
      (UpdateAtom.setPackLr .adam lrs sts) p g).1.get i).firstMoment =
      Tensor.addSpec (Tensor.scaleSpec (sts.get i).firstMoment (sts.get i).beta1)
        (Tensor.scaleSpec (tensorPackGet g i) (1 - (sts.get i).beta1)) ∧
    ((liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
      (UpdateAtom.setPackLr .adam lrs sts) p g).1.get i).stepCount =
      (sts.get i).stepCount + 1 := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    cases i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ k => exact ih _ _ _ _ k

private theorem liftPackUpdate_adamW_firstMoment_stepCount {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.AdamW.State ℝ) ps)
    (p g : TensorPack ℝ ps) (i : Fin ps.length) :
    ((liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
      (UpdateAtom.setPackLr .adamW lrs sts) p g).1.get i).firstMoment =
      Tensor.addSpec (Tensor.scaleSpec (sts.get i).firstMoment (sts.get i).beta1)
        (Tensor.scaleSpec (tensorPackGet g i) (1 - (sts.get i).beta1)) ∧
    ((liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
      (UpdateAtom.setPackLr .adamW lrs sts) p g).1.get i).stepCount =
      (sts.get i).stepCount + 1 := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    cases i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ k => exact ih _ _ _ _ k

private theorem tensorPackGet_extractMomentumPack {ps : List Shape}
    (a : UpdateAtom) (ha : a.usesMomentum = true)
    (sts : PackState a.TensorState ps) (i : Fin ps.length) :
    tensorPackGet (UpdateAtom.extractMomentumPack a ha sts) i =
      UpdateAtom.extractMomentumTensor a ha (sts.get i) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases sts
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact ih _ k

/-- **Theorem 2a (MomentumSGD momentum recurrence)**: Every tensor's momentum buffer obeys
TorchLean's exact recurrence `b' = b * μ + g_masked`. -/
theorem evalDiscrete_momentum_recurrence_momentumSgd {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .momentumSgd ps) (t : ℕ)
    (u : PackStep (Optim.MomentumSGD.State ℝ) ps) (g : TensorPack ℝ ps) (i : Fin ps.length) :
    tensorPackGet
      (OptimizerSpec.extractMomentum
        { init := init, batch := batch, update := .momentumSgd,
          schedule := schedule, modifier := .none, horizon := horizon }
        rfl
        (applyOneStep
          { init := init, batch := batch, update := .momentumSgd,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfg t u g)) i =
      Optim.updateMomentumBuffer (u.1.get i).momentumBuffer (u.1.get i).momentum
        (tensorPackGet (applyPackMask cfg.trainableMask g) i) := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .momentumSgd,
      schedule := schedule, modifier := .none, horizon := horizon }
  have hget := tensorPackGet_extractMomentumPack .momentumSgd rfl
    (spec.activeStep (applyOneStep spec cfg t u g)).1 i
  simpa [spec, OptimizerSpec.extractMomentum, OptimizerSpec.activeStep, applyOneStep,
    applyMaskedAtomStep, stepAtomPack, UpdateAtom.extractMomentumTensor] using
    hget.trans (liftPackUpdate_momentumSGD_buffers (effectiveLrPack spec cfg t) u.1 u.2
      (applyPackMask cfg.trainableMask g) i)

/-- **Theorem 2b (Adam momentum & step-count recurrence)**: Every tensor's first moment obeys
TorchLean's exact EMA `m' = β₁ m + (1 - β₁) g_masked` and increments `stepCount` by `1` while
preserving `AdamPowers` across arbitrary LR schedules. -/
theorem evalDiscrete_momentum_recurrence_adam {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .adam ps) (t : ℕ)
    (u : PackStep (Optim.Adam.State ℝ) ps) (g : TensorPack ℝ ps) (i : Fin ps.length) :
    tensorPackGet
      (OptimizerSpec.extractMomentum
        { init := init, batch := batch, update := .adam,
          schedule := schedule, modifier := .none, horizon := horizon }
        rfl
        (applyOneStep
          { init := init, batch := batch, update := .adam,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfg t u g)) i =
      Tensor.addSpec (Tensor.scaleSpec (u.1.get i).firstMoment (u.1.get i).beta1)
        (Tensor.scaleSpec (tensorPackGet (applyPackMask cfg.trainableMask g) i)
          (1 - (u.1.get i).beta1)) ∧
    ((applyOneStep
        { init := init, batch := batch, update := .adam,
          schedule := schedule, modifier := .none, horizon := horizon }
        cfg t u g).1.get i).stepCount = (u.1.get i).stepCount + 1 := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .adam,
      schedule := schedule, modifier := .none, horizon := horizon }
  have hpair := liftPackUpdate_adam_firstMoment_stepCount (effectiveLrPack spec cfg t) u.1 u.2
    (applyPackMask cfg.trainableMask g) i
  refine ⟨?_, hpair.2⟩
  have hget := tensorPackGet_extractMomentumPack .adam rfl
    (spec.activeStep (applyOneStep spec cfg t u g)).1 i
  simpa [spec, OptimizerSpec.extractMomentum, OptimizerSpec.activeStep, applyOneStep,
    applyMaskedAtomStep, stepAtomPack, UpdateAtom.extractMomentumTensor] using
    hget.trans hpair.1

/-- **Theorem 2c (AdamW momentum & step-count recurrence)**: Same exact EMA and step counter
recurrence for `.adamW`. -/
theorem evalDiscrete_momentum_recurrence_adamW {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .adamW ps) (t : ℕ)
    (u : PackStep (Optim.AdamW.State ℝ) ps) (g : TensorPack ℝ ps) (i : Fin ps.length) :
    tensorPackGet
      (OptimizerSpec.extractMomentum
        { init := init, batch := batch, update := .adamW,
          schedule := schedule, modifier := .none, horizon := horizon }
        rfl
        (applyOneStep
          { init := init, batch := batch, update := .adamW,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfg t u g)) i =
      Tensor.addSpec (Tensor.scaleSpec (u.1.get i).firstMoment (u.1.get i).beta1)
        (Tensor.scaleSpec (tensorPackGet (applyPackMask cfg.trainableMask g) i)
          (1 - (u.1.get i).beta1)) ∧
    ((applyOneStep
        { init := init, batch := batch, update := .adamW,
          schedule := schedule, modifier := .none, horizon := horizon }
        cfg t u g).1.get i).stepCount = (u.1.get i).stepCount + 1 := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .adamW,
      schedule := schedule, modifier := .none, horizon := horizon }
  have hpair := liftPackUpdate_adamW_firstMoment_stepCount (effectiveLrPack spec cfg t) u.1 u.2
    (applyPackMask cfg.trainableMask g) i
  refine ⟨?_, hpair.2⟩
  have hget := tensorPackGet_extractMomentumPack .adamW rfl
    (spec.activeStep (applyOneStep spec cfg t u g)).1 i
  simpa [spec, OptimizerSpec.extractMomentum, OptimizerSpec.activeStep, applyOneStep,
    applyMaskedAtomStep, stepAtomPack, UpdateAtom.extractMomentumTensor] using
    hget.trans hpair.1

/-- **Theorem 2d (Muon momentum recurrence)**: Every tensor's momentum buffer obeys TorchLean's
exact recurrence `b' = b * μ + g_masked`. -/
theorem evalDiscrete_momentum_recurrence_muon {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .muon ps) (t : ℕ)
    (u : PackStep (Optim.Muon.State ℝ) ps) (g : TensorPack ℝ ps) (i : Fin ps.length) :
    tensorPackGet
      (OptimizerSpec.extractMomentum
        { init := init, batch := batch, update := .muon,
          schedule := schedule, modifier := .none, horizon := horizon }
        rfl
        (applyOneStep
          { init := init, batch := batch, update := .muon,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfg t u g)) i =
      Optim.updateMomentumBuffer (u.1.get i).momentumBuffer (u.1.get i).momentum
        (tensorPackGet (applyPackMask cfg.trainableMask g) i) := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .muon,
      schedule := schedule, modifier := .none, horizon := horizon }
  have hget := tensorPackGet_extractMomentumPack .muon rfl
    (spec.activeStep (applyOneStep spec cfg t u g)).1 i
  simpa [spec, OptimizerSpec.extractMomentum, OptimizerSpec.activeStep, applyOneStep,
    applyMaskedAtomStep, stepAtomPack, UpdateAtom.extractMomentumTensor] using
    hget.trans (liftPackUpdate_muon_buffers (effectiveLrPack spec cfg t) u.1 u.2
      (applyPackMask cfg.trainableMask g) i)

/-! ### 3. Adaptive Preconditioning Soundness (`usesAdaptivePrecond`) -/

private theorem liftPackUpdate_adagrad_accum {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.AdaGrad.State ℝ) ps)
    (p g : TensorPack ℝ ps) (i : Fin ps.length) :
    ((liftPackUpdate (Optim.TensorOptimizer.adagrad 0 0)
      (UpdateAtom.setPackLr .adaGrad lrs sts) p g).1.get i).squaredGradientSum =
    Tensor.addSpec (sts.get i).squaredGradientSum (Tensor.squareSpec (tensorPackGet g i)) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact ih _ _ _ _ k

private theorem liftPackUpdate_rmsprop_accum {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.RMSProp.State ℝ) ps)
    (p g : TensorPack ℝ ps) (i : Fin ps.length) :
    ((liftPackUpdate (Optim.TensorOptimizer.rmsprop 0 0 0)
      (UpdateAtom.setPackLr .rmsProp lrs sts) p g).1.get i).squaredGradientAverage =
    Tensor.addSpec (Tensor.scaleSpec (sts.get i).squaredGradientAverage (sts.get i).decay)
      (Tensor.scaleSpec (Tensor.squareSpec (tensorPackGet g i)) (1 - (sts.get i).decay)) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact ih _ _ _ _ k

private theorem liftPackUpdate_adam_secondMoment {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.Adam.State ℝ) ps)
    (p g : TensorPack ℝ ps) (i : Fin ps.length) :
    ((liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
      (UpdateAtom.setPackLr .adam lrs sts) p g).1.get i).secondMoment =
    Tensor.addSpec (Tensor.scaleSpec (sts.get i).secondMoment (sts.get i).beta2)
      (Tensor.scaleSpec (Tensor.squareSpec (tensorPackGet g i)) (1 - (sts.get i).beta2)) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact ih _ _ _ _ k

private theorem tensorPackGet_extractSecondMomentPack {ps : List Shape}
    (a : UpdateAtom) (ha : a.usesSecondMoment = true)
    (sts : PackState a.TensorState ps) (i : Fin ps.length) :
    tensorPackGet (UpdateAtom.extractSecondMomentPack a ha sts) i =
      UpdateAtom.extractSecondMomentTensor a ha (sts.get i) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases sts
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact ih _ k

/-- Second-moment adaptive preconditioning soundness for AdaGrad: `G' = G + g²`. -/
theorem evalDiscrete_adaptive_adagrad_accum {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .adaGrad ps) (t : ℕ)
    (u : PackStep (Optim.AdaGrad.State ℝ) ps) (g : TensorPack ℝ ps) (i : Fin ps.length) :
    tensorPackGet
      (OptimizerSpec.extractSecondMoment
        { init := init, batch := batch, update := .adaGrad,
          schedule := schedule, modifier := .none, horizon := horizon }
        rfl
        (applyOneStep
          { init := init, batch := batch, update := .adaGrad,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfg t u g)) i =
      Tensor.addSpec (u.1.get i).squaredGradientSum
        (Tensor.squareSpec (tensorPackGet (applyPackMask cfg.trainableMask g) i)) := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .adaGrad,
      schedule := schedule, modifier := .none, horizon := horizon }
  have hget := tensorPackGet_extractSecondMomentPack .adaGrad rfl
    (spec.activeStep (applyOneStep spec cfg t u g)).1 i
  simpa [spec, OptimizerSpec.extractSecondMoment, OptimizerSpec.activeStep, applyOneStep,
    applyMaskedAtomStep, stepAtomPack, UpdateAtom.extractSecondMomentTensor] using
    hget.trans (liftPackUpdate_adagrad_accum (effectiveLrPack spec cfg t) u.1 u.2
      (applyPackMask cfg.trainableMask g) i)

/-- Second-moment adaptive preconditioning soundness for RMSProp: `v' = ρ v + (1 - ρ) g²`. -/
theorem evalDiscrete_adaptive_rmsprop_accum {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .rmsProp ps) (t : ℕ)
    (u : PackStep (Optim.RMSProp.State ℝ) ps) (g : TensorPack ℝ ps) (i : Fin ps.length) :
    tensorPackGet
      (OptimizerSpec.extractSecondMoment
        { init := init, batch := batch, update := .rmsProp,
          schedule := schedule, modifier := .none, horizon := horizon }
        rfl
        (applyOneStep
          { init := init, batch := batch, update := .rmsProp,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfg t u g)) i =
      Tensor.addSpec (Tensor.scaleSpec (u.1.get i).squaredGradientAverage (u.1.get i).decay)
        (Tensor.scaleSpec (Tensor.squareSpec (tensorPackGet (applyPackMask cfg.trainableMask g) i))
          (1 - (u.1.get i).decay)) := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .rmsProp,
      schedule := schedule, modifier := .none, horizon := horizon }
  have hget := tensorPackGet_extractSecondMomentPack .rmsProp rfl
    (spec.activeStep (applyOneStep spec cfg t u g)).1 i
  simpa [spec, OptimizerSpec.extractSecondMoment, OptimizerSpec.activeStep, applyOneStep,
    applyMaskedAtomStep, stepAtomPack, UpdateAtom.extractSecondMomentTensor] using
    hget.trans (liftPackUpdate_rmsprop_accum (effectiveLrPack spec cfg t) u.1 u.2
      (applyPackMask cfg.trainableMask g) i)

/-- Second-moment adaptive preconditioning soundness for Adam: `v' = β₂ v + (1 - β₂) g²`. -/
theorem evalDiscrete_adaptive_adam_secondMoment {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .adam ps) (t : ℕ)
    (u : PackStep (Optim.Adam.State ℝ) ps) (g : TensorPack ℝ ps) (i : Fin ps.length) :
    tensorPackGet
      (OptimizerSpec.extractSecondMoment
        { init := init, batch := batch, update := .adam,
          schedule := schedule, modifier := .none, horizon := horizon }
        rfl
        (applyOneStep
          { init := init, batch := batch, update := .adam,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfg t u g)) i =
      Tensor.addSpec (Tensor.scaleSpec (u.1.get i).secondMoment (u.1.get i).beta2)
        (Tensor.scaleSpec (Tensor.squareSpec (tensorPackGet (applyPackMask cfg.trainableMask g) i))
          (1 - (u.1.get i).beta2)) := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .adam,
      schedule := schedule, modifier := .none, horizon := horizon }
  have hget := tensorPackGet_extractSecondMomentPack .adam rfl
    (spec.activeStep (applyOneStep spec cfg t u g)).1 i
  simpa [spec, OptimizerSpec.extractSecondMoment, OptimizerSpec.activeStep, applyOneStep,
    applyMaskedAtomStep, stepAtomPack, UpdateAtom.extractSecondMomentTensor] using
    hget.trans (liftPackUpdate_adam_secondMoment (effectiveLrPack spec cfg t) u.1 u.2
      (applyPackMask cfg.trainableMask g) i)

/-- Adaptive scale-invariance of `.signGD`: scaling the gradient by any `r > 0` leaves the updated
parameter pack completely unchanged. -/
theorem evalDiscrete_signGD_scale_invariant {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .signGD ps) (t : ℕ)
    (u : PackStep (fun _ => Unit) ps) (g : TensorPack ℝ ps) {r : ℝ} (hr : 0 < r) :
    (applyOneStep
      { init := init, batch := batch, update := .signGD,
        schedule := schedule, modifier := .none, horizon := horizon }
      cfg t u (r • g)).2 =
    (applyOneStep
      { init := init, batch := batch, update := .signGD,
        schedule := schedule, modifier := .none, horizon := horizon }
      cfg t u g).2 := by
  apply pack_ext
  intro c
  simp only [applyOneStep, applyMaskedAtomStep, stepAtomPack, cast_eq,
    packCoordGet_blendByPackMask, packCoordGet_packOfCoord, packCoordGet_applyPackMask,
    packCoordGet_smul]
  split_ifs with hm
  · have hsign : realSign (r * packCoordGet g c) = realSign (packCoordGet g c) := by
      unfold realSign
      by_cases hx : 0 < packCoordGet g c
      · have hrx : 0 < r * packCoordGet g c := mul_pos hr hx
        simp [hx, hrx]
      · by_cases hxn : packCoordGet g c < 0
        · have hrxn : r * packCoordGet g c < 0 := mul_neg_of_pos_of_neg hr hxn
          have hnot : ¬ (0 < r * packCoordGet g c) := not_lt.mpr (le_of_lt hrxn)
          simp [hx, hxn, hnot, hrxn]
        · have hx0 : packCoordGet g c = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hxn)
          simp [hx0]
    rw [hsign]
  · rfl

/-- Coordinatewise `ℓ_∞` step-size bound of `.signGD`: every parameter coordinate moves by at most
the magnitude of its scheduled learning rate `|(effectiveLrPack ...).getCoord c|`. -/
theorem evalDiscrete_signGD_coord_step_bound {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .signGD ps) (t : ℕ)
    (u : PackStep (fun _ => Unit) ps) (g : TensorPack ℝ ps) (c : PackCoord ps) :
    |packCoordGet
        (applyOneStep
          { init := init, batch := batch, update := .signGD,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfg t u g).2 c -
      packCoordGet u.2 c| ≤
      |(effectiveLrPack
        { init := init, batch := batch, update := .signGD,
          schedule := schedule, modifier := .none, horizon := horizon } cfg t).getCoord c| := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .signGD,
      schedule := schedule, modifier := .none, horizon := horizon }
  simp only [applyOneStep, applyMaskedAtomStep, stepAtomPack, cast_eq,
    packCoordGet_blendByPackMask, packCoordGet_packOfCoord]
  split_ifs with hm
  · rw [sub_sub_cancel_left, abs_neg, abs_mul]
    have hs : |realSign (packCoordGet (applyPackMask cfg.trainableMask g) c)| ≤ 1 := by
      unfold realSign
      split_ifs <;> norm_num
    calc
      |(effectiveLrPack spec cfg t).getCoord c| *
          |realSign (packCoordGet (applyPackMask cfg.trainableMask g) c)| ≤
          |(effectiveLrPack spec cfg t).getCoord c| * 1 :=
        mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = |(effectiveLrPack spec cfg t).getCoord c| := mul_one _
  · simp [abs_nonneg]

/-- Muon reduces to MomentumSGD when every tensor's orthogonalizer is the identity
(reusing TorchLean's `Optim.Muon.update_params_eq_momentumSGD_of_apply_eq`). -/
theorem stepAtomPack_muon_identity_eq_momentumSgd {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.Muon.State ℝ) ps)
    (p g : TensorPack ℝ ps)
    (horth : ∀ i : Fin ps.length, (sts.get i).orthogonalizer = Optim.Muon.identityOrthogonalizer) :
    (liftPackUpdate (Optim.TensorOptimizer.muon 0 0)
      (UpdateAtom.setPackLr .muon lrs sts) p g).2 =
    (liftPackUpdate (Optim.TensorOptimizer.momentumSGD 0 0)
      (UpdateAtom.setPackLr .momentumSgd lrs
        (sts.map fun s =>
          { learningRate := s.learningRate
            momentum := s.momentum
            momentumBuffer := s.momentumBuffer })) p g).2 := by
  induction ps with
  | nil =>
    cases lrs; cases sts; cases p; cases g
    rfl
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    rename_i lr ls st ss x xs y ys
    have h0 : st.orthogonalizer = Optim.Muon.identityOrthogonalizer := horth ⟨0, Nat.zero_lt_succ _⟩
    have htail : ∀ i : Fin _, (ss.get i).orthogonalizer = Optim.Muon.identityOrthogonalizer :=
      fun i => horth i.succ
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, PackState.map, liftPackUpdate,
      Optim.TensorOptimizer.muon, Optim.TensorOptimizer.momentumSGD]
    exact congrArg₂ TensorPack.cons
      (Optim.Muon.update_params_eq_momentumSGD_of_apply_eq
        { st with learningRate := lr } x y (by simp [h0, Optim.Muon.identityOrthogonalizer]))
      (ih ls ss xs ys htail)

/-- GaLore reduces to GD/SGD when every tensor's projector is the identity. -/
theorem stepAtomPack_gaLore_identity_eq_gd {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (fun s => Optim.GaLore.SGDState ℝ s s) ps)
    (p g : TensorPack ℝ ps)
    (hproj : ∀ i : Fin ps.length, (sts.get i).projector = Optim.GaLore.identityProjector) :
    (liftPackUpdate (gaLoreTensorOptimizer 0)
      (UpdateAtom.setPackLr .gaLore lrs sts) p g).2 =
    (liftPackUpdate (Optim.TensorOptimizer.sgd 0)
      (UpdateAtom.setPackLr .gd lrs
        (sts.map fun s => { learningRate := s.learningRate })) p g).2 := by
  induction ps with
  | nil =>
    cases lrs; cases sts; cases p; cases g
    rfl
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    rename_i lr ls st ss x xs y ys
    have h0 : st.projector = Optim.GaLore.identityProjector := hproj ⟨0, Nat.zero_lt_succ _⟩
    have htail : ∀ i : Fin _, (ss.get i).projector = Optim.GaLore.identityProjector :=
      fun i => hproj i.succ
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, PackState.map, liftPackUpdate,
      gaLoreTensorOptimizer, Optim.TensorOptimizer.sgd, Optim.GaLore.update, Optim.SGD.update]
    exact congrArg₂ TensorPack.cons
      (by simp [h0, Optim.GaLore.identityProjector])
      (ih ls ss xs ys htail)

/-! ### 4. Decoupled Weight-Decay Soundness (`usesWeightDecay`) -/

/-- Auxiliary zero-gradient invariance predicate on an optimizer pack state (requiring zero
momentum buffers for momentum atoms, zero-preserving orthogonalizer for Muon, and zero-preserving
projector for GaLore). -/
def PackState.ZeroGradFixed :
    (a : UpdateAtom) → {ps : List Shape} → PackState a.TensorState ps → Prop
  | .gd, _, _ => True
  | .sgd, _, _ => True
  | .momentumSgd, _, sts => ∀ i : Fin _, (sts.get i).momentumBuffer = 0
  | .signGD, _, _ => True
  | .diagPrecondGD, _, _ => True
  | .adam, _, sts => ∀ i : Fin _, (sts.get i).firstMoment = 0
  | .adamW, _, sts => ∀ i : Fin _, (sts.get i).firstMoment = 0
  | .rmsProp, _, _ => True
  | .adaGrad, _, _ => True
  | .adadelta, _, _ => True
  | .muon, _, sts =>
      ∀ i : Fin _, (sts.get i).momentumBuffer = 0 ∧ (sts.get i).orthogonalizer.apply 0 = 0
  | .gaLore, _, sts =>
      ∀ i : Fin _, (sts.get i).projector.lift ((sts.get i).projector.project 0) = 0
  | .gradientFlow, _, _ => True

private theorem adam_update_zero_grad_params {s : Shape} (st : Optim.Adam.State ℝ s)
    (p : Tensor ℝ s) (hm : st.firstMoment = 0) :
    (Optim.Adam.update st p (0 : Tensor ℝ s)).parameters = p := by
  apply TorchLean.Tensor.Internal.Rep.ext
  intro c
  have hm0 : st.firstMoment c = 0 := by
    rw [hm]
    exact tensor_zero_get c
  have hg0 : (0 : Tensor ℝ s) c = 0 := tensor_zero_get c
  simp only [Optim.Adam.update, Tensor.subSpec, Tensor.mulSpec, Tensor.addSpec, Tensor.scaleSpec,
    Tensor.map, TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply,
    hm0, hg0, zero_mul, add_zero, mul_zero, sub_zero]

private theorem adamW_update_zero_grad_params {s : Shape} (st : Optim.AdamW.State ℝ s)
    (p : Tensor ℝ s) (hm : st.firstMoment = 0) :
    (Optim.AdamW.update st p (0 : Tensor ℝ s)).parameters =
      Tensor.subSpec p (Tensor.scaleSpec p (st.learningRate * st.weightDecay)) := by
  unfold Optim.AdamW.update
  exact adam_update_zero_grad_params
    { learningRate := st.learningRate
      beta1 := st.beta1
      beta2 := st.beta2
      epsilon := st.epsilon
      firstMoment := st.firstMoment
      secondMoment := st.secondMoment
      stepCount := st.stepCount
      powers := st.powers }
    (Tensor.subSpec p (Tensor.scaleSpec p (st.learningRate * st.weightDecay))) hm

private theorem liftPackUpdate_sgd_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (st : PackState (Optim.SGD.State ℝ) ps) (p : TensorPack ℝ ps) :
    (liftPackUpdate (Optim.TensorOptimizer.sgd 0)
      (UpdateAtom.setPackLr .gd lrs st) p 0).2 = p := by
  induction ps with
  | nil => cases lrs; cases st; cases p; rfl
  | cons s _ ih =>
    cases lrs; cases st; cases p
    rename_i lr ls s0 ss0 t ts
    change (liftPackUpdate (Optim.TensorOptimizer.sgd 0)
      (UpdateAtom.setPackLr .gd (PackState.cons lr ls) (PackState.cons s0 ss0))
      (TensorPack.cons t ts) (TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ _))).2 =
      TensorPack.cons t ts
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      Optim.TensorOptimizer.sgd, Optim.SGD.update]
    refine congrArg₂ TensorPack.cons ?_ (ih ls ss0 ts)
    apply TorchLean.Tensor.Internal.Rep.ext
    intro c
    simp only [Tensor.subSpec, Tensor.scaleSpec, Tensor.map,
      TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply,
      tensor_zero_get c, zero_mul, sub_zero]

private theorem liftPackUpdate_momentumSgd_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (st : PackState (Optim.MomentumSGD.State ℝ) ps) (p : TensorPack ℝ ps)
    (hz : ∀ i : Fin ps.length, (st.get i).momentumBuffer = 0) :
    (liftPackUpdate (Optim.TensorOptimizer.momentumSGD 0 0)
      (UpdateAtom.setPackLr .momentumSgd lrs st) p 0).2 = p := by
  induction ps with
  | nil => cases lrs; cases st; cases p; rfl
  | cons s _ ih =>
    cases lrs; cases st; cases p
    rename_i lr ls s0 ss0 t ts
    have hm0 : s0.momentumBuffer = 0 := hz ⟨0, Nat.zero_lt_succ _⟩
    change (liftPackUpdate (Optim.TensorOptimizer.momentumSGD 0 0)
      (UpdateAtom.setPackLr .momentumSgd (PackState.cons lr ls) (PackState.cons s0 ss0))
      (TensorPack.cons t ts) (TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ _))).2 =
      TensorPack.cons t ts
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      Optim.TensorOptimizer.momentumSGD, Optim.MomentumSGD.update, Optim.updateMomentumBuffer]
    refine congrArg₂ TensorPack.cons ?_ (ih ls ss0 ts (fun i => hz i.succ))
    apply TorchLean.Tensor.Internal.Rep.ext
    intro c
    simp only [hm0, Tensor.subSpec, Tensor.addSpec, Tensor.scaleSpec, Tensor.map,
      TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply,
      tensor_zero_get c, zero_mul, add_zero, sub_zero]

private theorem liftPackUpdate_adam_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (st : PackState (Optim.Adam.State ℝ) ps) (p : TensorPack ℝ ps)
    (hz : ∀ i : Fin ps.length, (st.get i).firstMoment = 0) :
    (liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
      (UpdateAtom.setPackLr .adam lrs st) p 0).2 = p := by
  induction ps with
  | nil => cases lrs; cases st; cases p; rfl
  | cons s _ ih =>
    cases lrs; cases st; cases p
    rename_i lr ls s0 ss0 t ts
    have hm0 : s0.firstMoment = 0 := hz ⟨0, Nat.zero_lt_succ _⟩
    change (liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
      (UpdateAtom.setPackLr .adam (PackState.cons lr ls) (PackState.cons s0 ss0))
      (TensorPack.cons t ts) (TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ _))).2 =
      TensorPack.cons t ts
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      Optim.TensorOptimizer.adam]
    exact congrArg₂ TensorPack.cons
      (adam_update_zero_grad_params { s0 with learningRate := lr } t hm0)
      (ih ls ss0 ts (fun i => hz i.succ))

private theorem liftPackUpdate_rmsProp_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (st : PackState (Optim.RMSProp.State ℝ) ps) (p : TensorPack ℝ ps) :
    (liftPackUpdate (Optim.TensorOptimizer.rmsprop 0 0 0)
      (UpdateAtom.setPackLr .rmsProp lrs st) p 0).2 = p := by
  induction ps with
  | nil => cases lrs; cases st; cases p; rfl
  | cons s _ ih =>
    cases lrs; cases st; cases p
    rename_i lr ls s0 ss0 t ts
    change (liftPackUpdate (Optim.TensorOptimizer.rmsprop 0 0 0)
      (UpdateAtom.setPackLr .rmsProp (PackState.cons lr ls) (PackState.cons s0 ss0))
      (TensorPack.cons t ts) (TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ _))).2 =
      TensorPack.cons t ts
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      Optim.TensorOptimizer.rmsprop, Optim.RMSProp.update]
    refine congrArg₂ TensorPack.cons ?_ (ih ls ss0 ts)
    apply TorchLean.Tensor.Internal.Rep.ext
    intro c
    simp only [Tensor.subSpec, Tensor.mulSpec, TorchLean.Tensor.map2Spec_apply,
      tensor_zero_get c, mul_zero, sub_zero]

private theorem liftPackUpdate_adaGrad_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (st : PackState (Optim.AdaGrad.State ℝ) ps) (p : TensorPack ℝ ps) :
    (liftPackUpdate (Optim.TensorOptimizer.adagrad 0 0)
      (UpdateAtom.setPackLr .adaGrad lrs st) p 0).2 = p := by
  induction ps with
  | nil => cases lrs; cases st; cases p; rfl
  | cons s _ ih =>
    cases lrs; cases st; cases p
    rename_i lr ls s0 ss0 t ts
    change (liftPackUpdate (Optim.TensorOptimizer.adagrad 0 0)
      (UpdateAtom.setPackLr .adaGrad (PackState.cons lr ls) (PackState.cons s0 ss0))
      (TensorPack.cons t ts) (TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ _))).2 =
      TensorPack.cons t ts
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      Optim.TensorOptimizer.adagrad, Optim.AdaGrad.update]
    refine congrArg₂ TensorPack.cons ?_ (ih ls ss0 ts)
    apply TorchLean.Tensor.Internal.Rep.ext
    intro c
    simp only [Tensor.subSpec, Tensor.mulSpec, TorchLean.Tensor.map2Spec_apply,
      tensor_zero_get c, mul_zero, sub_zero]

private theorem liftPackUpdate_adadelta_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (st : PackState (Optim.Adadelta.State ℝ) ps) (p : TensorPack ℝ ps) :
    (liftPackUpdate (Optim.TensorOptimizer.adadelta 0 0 0)
      (UpdateAtom.setPackLr .adadelta lrs st) p 0).2 = p := by
  induction ps with
  | nil => cases lrs; cases st; cases p; rfl
  | cons s _ ih =>
    cases lrs; cases st; cases p
    rename_i lr ls s0 ss0 t ts
    change (liftPackUpdate (Optim.TensorOptimizer.adadelta 0 0 0)
      (UpdateAtom.setPackLr .adadelta (PackState.cons lr ls) (PackState.cons s0 ss0))
      (TensorPack.cons t ts) (TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ _))).2 =
      TensorPack.cons t ts
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      Optim.TensorOptimizer.adadelta, Optim.Adadelta.update]
    refine congrArg₂ TensorPack.cons ?_ (ih ls ss0 ts)
    apply TorchLean.Tensor.Internal.Rep.ext
    intro c
    simp only [Tensor.subSpec, Tensor.scaleSpec, Tensor.mulSpec, Tensor.map,
      TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply,
      tensor_zero_get c, mul_zero, zero_mul, sub_zero]

private theorem liftPackUpdate_muon_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (st : PackState (Optim.Muon.State ℝ) ps) (p : TensorPack ℝ ps)
    (hz : ∀ i : Fin ps.length,
      (st.get i).momentumBuffer = 0 ∧ (st.get i).orthogonalizer.apply 0 = 0) :
    (liftPackUpdate (Optim.TensorOptimizer.muon 0 0)
      (UpdateAtom.setPackLr .muon lrs st) p 0).2 = p := by
  induction ps with
  | nil => cases lrs; cases st; cases p; rfl
  | cons s _ ih =>
    cases lrs; cases st; cases p
    rename_i lr ls s0 ss0 t ts
    have h0pair : s0.momentumBuffer = 0 ∧ s0.orthogonalizer.apply 0 = 0 :=
      hz ⟨0, Nat.zero_lt_succ _⟩
    have hbuf0 : Optim.updateMomentumBuffer s0.momentumBuffer s0.momentum (0 : Tensor ℝ s) = 0 := by
      apply TorchLean.Tensor.Internal.Rep.ext
      intro c
      simp only [Optim.updateMomentumBuffer, h0pair.1, Tensor.addSpec, Tensor.scaleSpec,
        Tensor.map, TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply,
        tensor_zero_get c, zero_mul, add_zero]
    change (liftPackUpdate (Optim.TensorOptimizer.muon 0 0)
      (UpdateAtom.setPackLr .muon (PackState.cons lr ls) (PackState.cons s0 ss0))
      (TensorPack.cons t ts) (TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ _))).2 =
      TensorPack.cons t ts
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      Optim.TensorOptimizer.muon, Optim.Muon.update]
    refine congrArg₂ TensorPack.cons ?_ (ih ls ss0 ts (fun i => hz i.succ))
    apply TorchLean.Tensor.Internal.Rep.ext
    intro c
    rw [hbuf0, h0pair.2]
    simp only [Tensor.subSpec, Tensor.scaleSpec, Tensor.map,
      TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply,
      tensor_zero_get c, zero_mul, sub_zero]

private theorem liftPackUpdate_gaLore_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (st : PackState (fun s => Optim.GaLore.SGDState ℝ s s) ps)
    (p : TensorPack ℝ ps)
    (hz : ∀ i : Fin ps.length,
      (st.get i).projector.lift ((st.get i).projector.project 0) = 0) :
    (liftPackUpdate (gaLoreTensorOptimizer 0)
      (UpdateAtom.setPackLr .gaLore lrs st) p 0).2 = p := by
  induction ps with
  | nil => cases lrs; cases st; cases p; rfl
  | cons s _ ih =>
    cases lrs; cases st; cases p
    rename_i lr ls s0 ss0 t ts
    have hp0 : s0.projector.lift (s0.projector.project (0 : Tensor ℝ s)) = 0 :=
      hz ⟨0, Nat.zero_lt_succ _⟩
    change (liftPackUpdate (gaLoreTensorOptimizer 0)
      (UpdateAtom.setPackLr .gaLore (PackState.cons lr ls) (PackState.cons s0 ss0))
      (TensorPack.cons t ts) (TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ _))).2 =
      TensorPack.cons t ts
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      gaLoreTensorOptimizer, Optim.GaLore.update]
    refine congrArg₂ TensorPack.cons ?_ (ih ls ss0 ts (fun i => hz i.succ))
    apply TorchLean.Tensor.Internal.Rep.ext
    intro c
    rw [hp0]
    simp only [Tensor.subSpec, Tensor.scaleSpec, Tensor.map,
      TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply,
      tensor_zero_get c, zero_mul, sub_zero]

private theorem setPackLr_sgd_eq_gd {ps : List Shape} (lrs : PackScalars ps)
    (st : PackState (Optim.SGD.State ℝ) ps) :
    UpdateAtom.setPackLr .sgd lrs st = UpdateAtom.setPackLr .gd lrs st := by
  induction ps with
  | nil => cases lrs; cases st; rfl
  | cons _ _ ih =>
    cases lrs; cases st
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, ih]

private theorem stepAtomPack_zero_grad_nonAdamW {ps : List Shape} (a : UpdateAtom)
    (ha : a ≠ .adamW) (cfg : UpdateConfig a ps) (lrs : PackScalars ps)
    (st : PackState a.TensorState ps) (p : TensorPack ℝ ps)
    (hz : PackState.ZeroGradFixed a st) :
    (stepAtomPack a cfg lrs st p 0).2 = p := by
  cases a with
  | adamW => exact absurd rfl ha
  | gradientFlow => rfl
  | signGD =>
    apply pack_ext
    intro c
    simp [stepAtomPack]
  | diagPrecondGD =>
    apply pack_ext
    intro c
    simp [stepAtomPack]
  | gd => exact liftPackUpdate_sgd_zero_grad lrs st p
  | sgd =>
    dsimp only [stepAtomPack]
    rw [setPackLr_sgd_eq_gd]
    exact liftPackUpdate_sgd_zero_grad lrs st p
  | momentumSgd => exact liftPackUpdate_momentumSgd_zero_grad lrs st p hz
  | adam => exact liftPackUpdate_adam_zero_grad lrs st p hz
  | rmsProp => exact liftPackUpdate_rmsProp_zero_grad lrs st p
  | adaGrad => exact liftPackUpdate_adaGrad_zero_grad lrs st p
  | adadelta => exact liftPackUpdate_adadelta_zero_grad lrs st p
  | muon => exact liftPackUpdate_muon_zero_grad lrs st p hz
  | gaLore => exact liftPackUpdate_gaLore_zero_grad lrs st p hz

private theorem stepAtomPack_adamW_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (wd : ℝ)
    (sts : PackState (Optim.AdamW.State ℝ) ps) (p : TensorPack ℝ ps)
    (hwd : ∀ i : Fin ps.length, (sts.get i).weightDecay = wd)
    (hm : ∀ i : Fin ps.length, (sts.get i).firstMoment = 0) :
    (liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
      (UpdateAtom.setPackLr .adamW lrs sts) p 0).2 =
      applyDecoupledWeightDecay lrs wd p := by
  induction ps with
  | nil => cases lrs; cases sts; cases p; rfl
  | cons s _ ih =>
    cases lrs; cases sts; cases p
    rename_i lr ls st ss t ts
    have hwd0 : st.weightDecay = wd := hwd ⟨0, Nat.zero_lt_succ _⟩
    have hm0 : st.firstMoment = 0 := hm ⟨0, Nat.zero_lt_succ _⟩
    change (liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
      (UpdateAtom.setPackLr .adamW (PackState.cons lr ls) (PackState.cons st ss))
      (TensorPack.cons t ts) (TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ _))).2 =
      applyDecoupledWeightDecay (PackState.cons lr ls) wd (TensorPack.cons t ts)
    simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      Optim.TensorOptimizer.adamw, applyDecoupledWeightDecay]
    exact congrArg₂ TensorPack.cons
      (by simpa [hwd0] using adamW_update_zero_grad_params { st with learningRate := lr } t hm0)
      (ih ls ss ts (fun i => hwd i.succ) (fun i => hm i.succ))

private theorem setAdamWPackWeightDecay_get {ps : List Shape} (wd : ℝ)
    (sts : PackState (Optim.AdamW.State ℝ) ps) (i : Fin ps.length) :
    ((UpdateAtom.setAdamWPackWeightDecay wd sts).get i).weightDecay = wd ∧
    ((UpdateAtom.setAdamWPackWeightDecay wd sts).get i).firstMoment = (sts.get i).firstMoment := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases sts
    cases i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ k => exact ih _ k

/-- **Theorem 3 (Weight-decay soundness)**: Whenever `spec.usesWeightDecay = true` (either via
`spec.modifier = .weightDecay wd` or via `spec.update = .adamW` with `spec.modifier = .none`),
at zero gradient `g = 0` and zero momentum/firstMoment buffer (with all tensors trainable), one
step scales every parameter coordinate `c` by `(1 - η_t(c) * wd)`. -/
theorem evalDiscrete_zero_grad_shrink_of_usesWeightDecay {ps : List Shape}
    (spec : OptimizerSpec)
    (hwd_use : spec.usesWeightDecay = true)
    (cfg : UpdateConfig spec.update ps)
    (hmask : cfg.trainableMask = PackMask.allTrue ps)
    (t : ℕ) (u : spec.StateType ps)
    (hz : PackState.ZeroGradFixed spec.update (spec.activeStep u).1)
    (hadamw_wd : ∀ h : spec.update = .adamW, spec.modifier = .none →
      ∀ i : Fin ps.length,
        ((cast (by simp [h, UpdateAtom.TensorState]) (spec.activeStep u).1 :
          PackState (Optim.AdamW.State ℝ) ps).get i).weightDecay = cfg.weightDecay)
    (hmod : spec.modifier = .none ∨ ∃ wd, spec.modifier = .weightDecay wd)
    (c : PackCoord ps) :
    packCoordGet (spec.extractParams (applyOneStep spec cfg t u 0)) c =
      (1 - (effectiveLrPack spec cfg t).getCoord c * spec.effectiveWeightDecay cfg) *
        packCoordGet (spec.extractParams u) c := by
  rcases hmod with hnone | ⟨wd, hwd⟩
  · have hu : spec.update = .adamW := by
      unfold OptimizerSpec.usesWeightDecay at hwd_use
      rw [hnone] at hwd_use
      exact beq_iff_eq.mp hwd_use
    cases spec with
    | mk init batch upd sched mod hor =>
      dsimp only at hu hnone
      subst hu
      subst hnone
      have hwd' : ∀ i : Fin ps.length, (u.1.get i).weightDecay = cfg.weightDecay := by
        simpa [OptimizerSpec.activeStep] using hadamw_wd rfl rfl
      have hres := stepAtomPack_adamW_zero_grad
        (effectiveLrPack (OptimizerSpec.mk init batch .adamW sched .none hor) cfg t)
        cfg.weightDecay u.1 u.2 hwd' hz
      simp only [OptimizerSpec.extractParams, OptimizerSpec.effectiveWeightDecay, ↓reduceIte,
        applyOneStep, applyMaskedAtomStep, cast_eq, hmask, applyPackMask_zero,
        blendByPackMask_allTrue, stepAtomPack]
      change packCoordGet
        (liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
          (UpdateAtom.setPackLr .adamW
            (effectiveLrPack (OptimizerSpec.mk init batch .adamW sched .none hor) cfg t) u.1)
          u.2 0).2 c = _
      rw [hres, packCoordGet_applyDecoupledWeightDecay]
  · cases spec with
    | mk init batch upd sched mod hor =>
      dsimp only at hwd
      subst hwd
      by_cases hu : upd = .adamW
      · subst hu
        have hz' : ∀ i : Fin ps.length, (u.1.get i).firstMoment = 0 := by
          simpa [OptimizerSpec.activeStep, PackState.ZeroGradFixed] using hz
        have hres := stepAtomPack_adamW_zero_grad
          (effectiveLrPack (OptimizerSpec.mk init batch .adamW sched (.weightDecay wd) hor) cfg t)
          wd (UpdateAtom.setAdamWPackWeightDecay wd u.1) u.2
          (fun i => (setAdamWPackWeightDecay_get wd u.1 i).1)
          (fun i => by rw [(setAdamWPackWeightDecay_get wd u.1 i).2]; exact hz' i)
        simp only [OptimizerSpec.extractParams, OptimizerSpec.effectiveWeightDecay,
          applyOneStep, applyWeightDecayAtomStep, applyMaskedAtomStep, cast_eq, hmask,
          applyPackMask_zero, blendByPackMask_allTrue, stepAtomPack]
        change packCoordGet
          (liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
            (UpdateAtom.setPackLr .adamW
              (effectiveLrPack (OptimizerSpec.mk init batch .adamW sched (.weightDecay wd) hor) cfg t)
              (UpdateAtom.setAdamWPackWeightDecay wd u.1))
            u.2 0).2 c = _
        rw [hres, packCoordGet_applyDecoupledWeightDecay]
      · have hstep := stepAtomPack_zero_grad_nonAdamW upd hu cfg
          (effectiveLrPack (OptimizerSpec.mk init batch upd sched (.weightDecay wd) hor) cfg t) u.1
          (applyDecoupledWeightDecay
            (effectiveLrPack (OptimizerSpec.mk init batch upd sched (.weightDecay wd) hor) cfg t)
            wd u.2) hz
        have hwd_step :
            (applyWeightDecayAtomStep upd cfg
              (effectiveLrPack (OptimizerSpec.mk init batch upd sched (.weightDecay wd) hor) cfg t)
              wd u 0).2 =
            applyDecoupledWeightDecay
              (effectiveLrPack (OptimizerSpec.mk init batch upd sched (.weightDecay wd) hor) cfg t)
              wd u.2 := by
          cases upd with
          | adamW => exact absurd rfl hu
          | gd | sgd | momentumSgd | signGD | diagPrecondGD | adam
          | rmsProp | adaGrad | adadelta | muon | gaLore | gradientFlow =>
            simp only [applyWeightDecayAtomStep, applyMaskedAtomStep, hmask,
              applyPackMask_zero, blendByPackMask_allTrue]
            exact hstep
        simp only [OptimizerSpec.extractParams, OptimizerSpec.effectiveWeightDecay,
          applyOneStep, cast_eq]
        rw [hwd_step, packCoordGet_applyDecoupledWeightDecay]

/-! ### 5. AdamW Zero Weight-Decay Reduction (`AdamW(wd = 0) = Adam`) -/

/-- Drop the `weightDecay` field of an `AdamW.State` pack to obtain the corresponding `Adam.State`
pack, preserving `learningRate`, `beta1`, `beta2`, `epsilon`, moments, `stepCount`, and `powers`. -/
def adamWToAdamPack :
    {ps : List Shape} → PackState (Optim.AdamW.State ℝ) ps → PackState (Optim.Adam.State ℝ) ps
  | [], .nil => .nil
  | _ :: _, .cons st sts =>
      .cons
        { learningRate := st.learningRate
          beta1 := st.beta1
          beta2 := st.beta2
          epsilon := st.epsilon
          firstMoment := st.firstMoment
          secondMoment := st.secondMoment
          stepCount := st.stepCount
          powers := st.powers }
        (adamWToAdamPack sts)

private theorem adamPowers_eq {beta1 beta2 : ℝ} {k : ℕ}
    (p₁ p₂ : Optim.AdamPowers beta1 beta2 k) : p₁ = p₂ := by
  cases p₁ with
  | mk f1 s1 hf1 hs1 =>
    cases p₂ with
    | mk f2 s2 hf2 hs2 =>
      subst hf1; subst hs1; subst hf2; subst hs2; rfl

private theorem adamW_update_zero_wd_eq_adam_step {s : Shape} (st : Optim.AdamW.State ℝ s)
    (p g : Tensor ℝ s) (hwd : st.weightDecay = 0) :
    (Optim.AdamW.update st p g).parameters =
      (Optim.Adam.update
        { learningRate := st.learningRate
          beta1 := st.beta1
          beta2 := st.beta2
          epsilon := st.epsilon
          firstMoment := st.firstMoment
          secondMoment := st.secondMoment
          stepCount := st.stepCount
          powers := st.powers } p g).parameters ∧
    (Optim.AdamW.update st p g).optimizerState.weightDecay = 0 ∧
    ({ learningRate := (Optim.AdamW.update st p g).optimizerState.learningRate
       beta1 := (Optim.AdamW.update st p g).optimizerState.beta1
       beta2 := (Optim.AdamW.update st p g).optimizerState.beta2
       epsilon := (Optim.AdamW.update st p g).optimizerState.epsilon
       firstMoment := (Optim.AdamW.update st p g).optimizerState.firstMoment
       secondMoment := (Optim.AdamW.update st p g).optimizerState.secondMoment
       stepCount := (Optim.AdamW.update st p g).optimizerState.stepCount
       powers := (Optim.AdamW.update st p g).optimizerState.powers } : Optim.Adam.State ℝ s) =
      (Optim.Adam.update
        { learningRate := st.learningRate
          beta1 := st.beta1
          beta2 := st.beta2
          epsilon := st.epsilon
          firstMoment := st.firstMoment
          secondMoment := st.secondMoment
          stepCount := st.stepCount
          powers := st.powers } p g).optimizerState := by
  refine ⟨?_, hwd, ?_⟩
  · have hpow : st.powers = Optim.AdamPowers.compute st.beta1 st.beta2 st.stepCount :=
      adamPowers_eq _ _
    rw [hpow]
    exact Optim.AdamW.update_weight_decay_zero_parameters_eq_adam_real st p g hwd
  · unfold Optim.AdamW.update
    rfl

private theorem liftPackUpdate_adamW_zero_wd_eq_adam {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.AdamW.State ℝ) ps)
    (p g : TensorPack ℝ ps)
    (hwd : ∀ i : Fin ps.length, (sts.get i).weightDecay = 0) :
    (liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
      (UpdateAtom.setPackLr .adamW lrs sts) p g).2 =
    (liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
      (UpdateAtom.setPackLr .adam lrs (adamWToAdamPack sts)) p g).2 ∧
    adamWToAdamPack (liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
      (UpdateAtom.setPackLr .adamW lrs sts) p g).1 =
    (liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
      (UpdateAtom.setPackLr .adam lrs (adamWToAdamPack sts)) p g).1 ∧
    ∀ i : Fin ps.length,
      ((liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
        (UpdateAtom.setPackLr .adamW lrs sts) p g).1.get i).weightDecay = 0 := by
  induction ps with
  | nil =>
    cases lrs; cases sts; cases p; cases g
    exact ⟨rfl, rfl, fun i => Fin.elim0 i⟩
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    rename_i lr ls st ss t ts x xs
    have hwd0 : st.weightDecay = 0 := hwd ⟨0, Nat.zero_lt_succ _⟩
    have htail := ih ls ss ts xs (fun i => hwd i.succ)
    have h0 := adamW_update_zero_wd_eq_adam_step { st with learningRate := lr } t x hwd0
    refine ⟨?_, ?_, ?_⟩
    · simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, adamWToAdamPack, liftPackUpdate,
        Optim.TensorOptimizer.adamw, Optim.TensorOptimizer.adam]
      exact congrArg₂ TensorPack.cons h0.1 htail.1
    · simp only [UpdateAtom.setPackLr, UpdateAtom.setTensorLr, adamWToAdamPack, liftPackUpdate,
        Optim.TensorOptimizer.adamw, Optim.TensorOptimizer.adam]
      exact congrArg₂ PackState.cons h0.2.2 htail.2.1
    · intro i
      cases i using Fin.cases with
      | zero => exact h0.2.1
      | succ k => exact htail.2.2 k

/-- **Theorem 4 (AdamW zero-wd reduction)**: One step of `.adamW` at `weightDecay = 0` agrees
parameter-for-parameter AND moment-for-moment with `.adam` across arbitrary LR schedules,
per-tensor `lrPack`, and `trainableMask` (reusing TorchLean's
`Optim.AdamW.update_weight_decay_zero_parameters_eq_adam_real`). -/
theorem evalDiscrete_adamW_zero_wd_eq_adam {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfgW : UpdateConfig .adamW ps) (cfgA : UpdateConfig .adam ps)
    (hlr : cfgW.baseLrPack = cfgA.baseLrPack)
    (hmask : cfgW.trainableMask = cfgA.trainableMask)
    (t : ℕ) (u : PackStep (Optim.AdamW.State ℝ) ps) (g : TensorPack ℝ ps)
    (hwd : ∀ i : Fin ps.length, (u.1.get i).weightDecay = 0) :
    (applyOneStep
        { init := init, batch := batch, update := .adamW,
          schedule := schedule, modifier := .none, horizon := horizon }
        cfgW t u g).2 =
      (applyOneStep
        { init := init, batch := batch, update := .adam,
          schedule := schedule, modifier := .none, horizon := horizon }
        cfgA t (adamWToAdamPack u.1, u.2) g).2 ∧
    adamWToAdamPack
      (applyOneStep
        { init := init, batch := batch, update := .adamW,
          schedule := schedule, modifier := .none, horizon := horizon }
        cfgW t u g).1 =
      (applyOneStep
        { init := init, batch := batch, update := .adam,
          schedule := schedule, modifier := .none, horizon := horizon }
        cfgA t (adamWToAdamPack u.1, u.2) g).1 ∧
    ∀ i : Fin ps.length,
      ((applyOneStep
          { init := init, batch := batch, update := .adamW,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfgW t u g).1.get i).weightDecay = 0 := by
  set specW : OptimizerSpec :=
    { init := init, batch := batch, update := .adamW,
      schedule := schedule, modifier := .none, horizon := horizon }
  set specA : OptimizerSpec :=
    { init := init, batch := batch, update := .adam,
      schedule := schedule, modifier := .none, horizon := horizon }
  have hlrs : effectiveLrPack specW cfgW t = effectiveLrPack specA cfgA t := by
    simp only [specW, specA, effectiveLrPack, hlr]
  have hcore := liftPackUpdate_adamW_zero_wd_eq_adam
    (effectiveLrPack specA cfgA t) u.1 u.2 (applyPackMask cfgA.trainableMask g) hwd
  refine ⟨?_, ?_, ?_⟩
  · simp only [specW, specA, applyOneStep, applyMaskedAtomStep, stepAtomPack,
      cast_eq, hlrs, hmask]
    rw [hcore.1]
  · simp only [specW, specA, applyOneStep, applyMaskedAtomStep, stepAtomPack,
      cast_eq, hlrs, hmask]
    exact hcore.2.1
  · simp only [specW, applyOneStep, applyMaskedAtomStep, stepAtomPack, cast_eq, hlrs, hmask]
    exact hcore.2.2

/-- Multi-step AdamW(wd = 0) = Adam reduction: over any horizon `k : ℕ`, deterministic `.adamW`
initialized with `cfgW.weightDecay = 0` produces identical parameters and translated optimizer
state as `.adam`. -/
theorem evalDiscrete_adamW_zero_wd_iter_eq_adam {D : Type*} {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfgW : UpdateConfig .adamW ps) (cfgA : UpdateConfig .adam ps)
    (hlr : cfgW.baseLrPack = cfgA.baseLrPack)
    (hmask : cfgW.trainableMask = cfgA.trainableMask)
    (hb1 : cfgW.beta1 = cfgA.beta1) (hb2 : cfgW.beta2 = cfgA.beta2)
    (heps : cfgW.eps = cfgA.eps) (hwd0 : cfgW.weightDecay = 0)
    (grad : D → TensorPack ℝ ps → TensorPack ℝ ps) (d : D) (p₀ : TensorPack ℝ ps) (k : ℕ) :
    (DiscreteAlgorithm.detIterate
        (fun t d' u => applyOneStep
          { init := init, batch := batch, update := .adamW,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfgW t u (grad d' u.2))
        d
        (OptimizerSpec.initState
          { init := init, batch := batch, update := .adamW,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfgW p₀) k).2 =
      (DiscreteAlgorithm.detIterate
        (fun t d' u => applyOneStep
          { init := init, batch := batch, update := .adam,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfgA t u (grad d' u.2))
        d
        (OptimizerSpec.initState
          { init := init, batch := batch, update := .adam,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfgA p₀) k).2 ∧
    adamWToAdamPack
      (DiscreteAlgorithm.detIterate
        (fun t d' u => applyOneStep
          { init := init, batch := batch, update := .adamW,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfgW t u (grad d' u.2))
        d
        (OptimizerSpec.initState
          { init := init, batch := batch, update := .adamW,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfgW p₀) k).1 =
      (DiscreteAlgorithm.detIterate
        (fun t d' u => applyOneStep
          { init := init, batch := batch, update := .adam,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfgA t u (grad d' u.2))
        d
        (OptimizerSpec.initState
          { init := init, batch := batch, update := .adam,
            schedule := schedule, modifier := .none, horizon := horizon }
          cfgA p₀) k).1 := by
  set specW : OptimizerSpec :=
    { init := init, batch := batch, update := .adamW,
      schedule := schedule, modifier := .none, horizon := horizon }
  set specA : OptimizerSpec :=
    { init := init, batch := batch, update := .adam,
      schedule := schedule, modifier := .none, horizon := horizon }
  set fW := fun (t : ℕ) (d' : D) (u : PackStep (Optim.AdamW.State ℝ) ps) =>
    applyOneStep specW cfgW t u (grad d' u.2)
  set fA := fun (t : ℕ) (d' : D) (u : PackStep (Optim.Adam.State ℝ) ps) =>
    applyOneStep specA cfgA t u (grad d' u.2)
  have hmain : ∀ m : ℕ,
      (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).2 =
        (DiscreteAlgorithm.detIterate fA d (specA.initState cfgA p₀) m).2 ∧
      adamWToAdamPack (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).1 =
        (DiscreteAlgorithm.detIterate fA d (specA.initState cfgA p₀) m).1 ∧
      ∀ i : Fin ps.length,
        ((DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).1.get i).weightDecay = 0 := by
    intro m
    induction m with
    | zero =>
      have hinit_aux : ∀ {qs : List Shape} (b1 b2 eps m1 m2 r1 r2 wd1 wd2 : ℝ)
          (lrs : PackScalars qs)
          (orth1 orth2 : PackState (Optim.Muon.Orthogonalizer ℝ) qs)
          (proj1 proj2 : PackState (fun s => Optim.GaLore.Projector ℝ s s) qs)
          (q : TensorPack ℝ qs),
          adamWToAdamPack (UpdateConfig.initPackStateAux .adamW m1 b1 b2 eps wd1 r1 lrs orth1 proj1 q) =
          UpdateConfig.initPackStateAux .adam m2 b1 b2 eps wd2 r2 lrs orth2 proj2 q ∧
          ∀ i : Fin qs.length,
            ((UpdateConfig.initPackStateAux .adamW m1 b1 b2 eps wd1 r1 lrs orth1 proj1 q).get i).weightDecay =
              wd1 := by
        intro qs b1 b2 eps m1 m2 r1 r2 wd1 wd2 lrs orth1 orth2 proj1 proj2 q
        induction qs with
        | nil =>
          cases lrs; cases orth1; cases orth2; cases proj1; cases proj2; cases q
          exact ⟨rfl, fun i => Fin.elim0 i⟩
        | cons _ _ ihq =>
          cases lrs; cases orth1; cases orth2; cases proj1; cases proj2; cases q
          rename_i lr ls _ os1 _ os2 _ pr1 _ pr2 x xs
          have hsub := ihq ls os1 os2 pr1 pr2 xs
          refine ⟨?_, ?_⟩
          · simp only [UpdateConfig.initPackStateAux, adamWToAdamPack, Optim.AdamW.init,
              Optim.Adam.init, hsub.1]
          · intro i
            cases i using Fin.cases with
            | zero => rfl
            | succ j => exact hsub.2 j
      have hi := hinit_aux cfgA.beta1 cfgA.beta2 cfgA.eps cfgW.momentum cfgA.momentum cfgW.rho
        cfgA.rho cfgW.weightDecay cfgA.weightDecay cfgA.baseLrPack cfgW.orthogonalizers
        cfgA.orthogonalizers cfgW.projectors cfgA.projectors p₀
      refine ⟨rfl, ?_, ?_⟩
      · simpa [specW, specA, DiscreteAlgorithm.detIterate, OptimizerSpec.initState,
          UpdateConfig.initPackState, hlr, hb1, hb2, heps] using hi.1
      · simpa [specW, DiscreteAlgorithm.detIterate, OptimizerSpec.initState,
          UpdateConfig.initPackState, hlr, hb1, hb2, heps, hwd0] using hi.2
    | succ m ih =>
      rcases ih with ⟨hp, hst, hwdm⟩
      simp only [DiscreteAlgorithm.detIterate, fW, fA]
      have hstep := evalDiscrete_adamW_zero_wd_eq_adam init batch schedule horizon
        cfgW cfgA hlr hmask m
        (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m)
        (grad d (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).2)
        hwdm
      have hrew : (adamWToAdamPack (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).1,
          (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).2) =
          DiscreteAlgorithm.detIterate fA d (specA.initState cfgA p₀) m := by
        ext <;> [exact hst; exact hp]
      have hgrad : grad d (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).2 =
          grad d (DiscreteAlgorithm.detIterate fA d (specA.initState cfgA p₀) m).2 :=
        congrArg (grad d) hp
      refine ⟨?_, ?_, ?_⟩
      · calc
          (applyOneStep specW cfgW m _ _).2 =
              (applyOneStep specA cfgA m
                (adamWToAdamPack (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).1,
                  (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).2)
                (grad d (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).2)).2 :=
            hstep.1
          _ = (applyOneStep specA cfgA m
                (DiscreteAlgorithm.detIterate fA d (specA.initState cfgA p₀) m)
                (grad d (DiscreteAlgorithm.detIterate fA d (specA.initState cfgA p₀) m).2)).2 := by
            rw [hrew, hgrad]
      · calc
          adamWToAdamPack (applyOneStep specW cfgW m _ _).1 =
              (applyOneStep specA cfgA m
                (adamWToAdamPack (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).1,
                  (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).2)
                (grad d (DiscreteAlgorithm.detIterate fW d (specW.initState cfgW p₀) m).2)).1 :=
            hstep.2.1
          _ = (applyOneStep specA cfgA m
                (DiscreteAlgorithm.detIterate fA d (specA.initState cfgA p₀) m)
                (grad d (DiscreteAlgorithm.detIterate fA d (specA.initState cfgA p₀) m).2)).1 := by
            rw [hrew, hgrad]
      · exact hstep.2.2
  exact ⟨(hmain k).1, (hmain k).2.1⟩

/-! ### 6. GD ↔ Hilbert-Space Step (`Optim.GD.step`) -/

private theorem liftPackUpdate_sgd_eq_hilbert_step {ps : List Shape}
    (lr : ℝ) (sts : PackState (Optim.SGD.State ℝ) ps)
    (p g : TensorPack ℝ ps) :
    (liftPackUpdate (Optim.TensorOptimizer.sgd 0)
      (UpdateAtom.setPackLr .gd (PackScalars.const ps lr) sts) p g).2 =
      Optim.GD.step lr (fun _ => g) p := by
  induction ps with
  | nil =>
    cases sts; cases p; cases g
    rfl
  | cons s ss ih =>
    cases sts; cases p; cases g
    rename_i st sts' t ts x xs
    simp only [PackScalars.const, UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
      Optim.TensorOptimizer.sgd]
    have htail := ih sts' ts xs
    apply pack_ext
    intro c
    rw [Optim.GD.step, packCoordGet_sub, packCoordGet_smul]
    cases c with
    | inl c =>
      change (Optim.SGD.update { st with learningRate := lr } t x).parameters c = t c - lr * x c
      simp only [Optim.SGD.update, Tensor.subSpec, Tensor.scaleSpec, Tensor.map,
        TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply]
      ring
    | inr c =>
      change packCoordGet
          (liftPackUpdate (Optim.TensorOptimizer.sgd 0)
            (UpdateAtom.setPackLr .gd (PackScalars.const ss lr) sts') ts xs).2 c =
        packCoordGet ts c - lr * packCoordGet xs c
      rw [htail, Optim.GD.step, packCoordGet_sub, packCoordGet_smul]

private theorem liftPackUpdate_sgd_get_eq_hilbert_step {ps : List Shape}
    (lrs : PackScalars ps) (sts : PackState (Optim.SGD.State ℝ) ps)
    (p g : TensorPack ℝ ps) (i : Fin ps.length) :
    tensorPackGet
      (liftPackUpdate (Optim.TensorOptimizer.sgd 0)
        (UpdateAtom.setPackLr .gd lrs sts) p g).2 i =
      Optim.GD.step (lrs.get i) (fun _ => tensorPackGet g i) (tensorPackGet p i) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    rename_i lr ls st ss t ts x xs
    cases i using Fin.cases with
    | zero =>
      exact OpenTheory.Optimizer.sgd_eq_step { st with learningRate := lr } t x
    | succ k =>
      exact ih ls ss ts xs k

/-- Per-tensor GD ↔ Hilbert-space step for arbitrary `ScheduleSpec` and layerwise `lrPack`
(directly reusing `OpenTheory.Optimizer.sgd_eq_step`). -/
theorem evalDiscrete_gd_tensor_eq_hilbert_step {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .gd ps) (hmask : cfg.trainableMask = PackMask.allTrue ps)
    (t : ℕ) (u : PackStep (Optim.SGD.State ℝ) ps) (g : TensorPack ℝ ps) (i : Fin ps.length) :
    tensorPackGet
      (applyOneStep
        { init := init, batch := batch, update := .gd,
          schedule := schedule, modifier := .none, horizon := horizon }
        cfg t u g).2 i =
      Optim.GD.step
        ((effectiveLrPack
          { init := init, batch := batch, update := .gd,
            schedule := schedule, modifier := .none, horizon := horizon } cfg t).get i)
        (fun _ => tensorPackGet g i) (tensorPackGet u.2 i) := by
  simp only [applyOneStep, applyMaskedAtomStep, stepAtomPack, cast_eq, hmask,
    applyPackMask_allTrue, blendByPackMask_allTrue]
  exact liftPackUpdate_sgd_get_eq_hilbert_step _ u.1 u.2 g i

/-- **Theorem 5 (GD ↔ Hilbert-space step)**: One step of `.gd` with `.constant` schedule, scalar
`lr`, and all-trainable mask coincides identically on `TensorPack ℝ ps` with Hilbert-space
`Optim.GD.step cfg.lr (fun _ => g) u.2` (reusing `OpenTheory.Optimizer.sgd_eq_step`). -/
theorem evalDiscrete_gd_eq_hilbert_step {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (horizon : HorizonSpec)
    (cfg : UpdateConfig .gd ps) (hlr : cfg.lrPack = none)
    (hmask : cfg.trainableMask = PackMask.allTrue ps)
    (t : ℕ) (u : PackStep (Optim.SGD.State ℝ) ps) (g : TensorPack ℝ ps) :
    (applyOneStep
      { init := init, batch := batch, update := .gd,
        schedule := .constant, modifier := .none, horizon := horizon }
      cfg t u g).2 = Optim.GD.step cfg.lr (fun _ => g) u.2 := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .gd,
      schedule := .constant, modifier := .none, horizon := horizon }
  have hlrs : effectiveLrPack spec cfg t = PackScalars.const ps cfg.lr :=
    effectiveLrPack_constant_none spec rfl cfg hlr t
  simp only [applyOneStep, applyMaskedAtomStep, stepAtomPack, cast_eq, hmask,
    applyPackMask_allTrue, blendByPackMask_allTrue]
  rw [hlrs]
  exact liftPackUpdate_sgd_eq_hilbert_step cfg.lr u.1 u.2 g

/-! ### 7. Gradient Clipping Step-Size Soundness (`gradClip`) -/

/-- **Theorem 6 (Gradient clipping step bound)**: For `.gd` with `.gradClip maxNorm`
(`0 ≤ maxNorm`, `0 ≤ cfg.lr`), every step moves the parameter pack by at most `cfg.lr * maxNorm`
in Euclidean norm. -/
theorem evalDiscrete_gradClip_gd_displacement_le {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (horizon : HorizonSpec)
    (maxNorm : ℝ) (hC : 0 ≤ maxNorm)
    (cfg : UpdateConfig .gd ps) (hlr : cfg.lrPack = none) (hη : 0 ≤ cfg.lr)
    (hmask : cfg.trainableMask = PackMask.allTrue ps)
    (t : ℕ) (u : PackStep (Optim.SGD.State ℝ) ps) (g : TensorPack ℝ ps) :
    ‖(applyOneStep
      { init := init, batch := batch, update := .gd,
        schedule := .constant, modifier := .gradClip maxNorm, horizon := horizon }
      cfg t u g).2 - u.2‖ ≤ cfg.lr * maxNorm := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := .gd,
      schedule := .constant, modifier := .gradClip maxNorm, horizon := horizon }
  have hlrs : effectiveLrPack spec cfg t = PackScalars.const ps cfg.lr :=
    effectiveLrPack_constant_none spec rfl cfg hlr t
  have hstep : (applyOneStep spec cfg t u g).2 =
      Optim.GD.step cfg.lr (fun _ => clipGradPack maxNorm g) u.2 := by
    simp only [spec, applyOneStep, applyMaskedAtomStep, stepAtomPack, cast_eq, hmask,
      applyPackMask_allTrue, blendByPackMask_allTrue]
    rw [hlrs]
    exact liftPackUpdate_sgd_eq_hilbert_step cfg.lr u.1 u.2 (clipGradPack maxNorm g)
  rw [hstep]
  simp only [Optim.GD.step, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left (gradClip_norm_le hC g) hη

/-! ### 8. LoRA Frozen-Base Invariance (`lora`) -/

/-- **Theorem 7a (LoRA single-step frozen-base invariance)**: Every step of a `.lora r` optimizer
preserves the frozen base weight pack identically. -/
theorem evalDiscrete_lora_preserves_base {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (upd : UpdateAtom)
    (schedule : ScheduleSpec) (horizon : HorizonSpec) (r : ℕ)
    (cfg : UpdateConfig upd ps) (t : ℕ)
    (u : PackStep upd.TensorState ps × TensorPack ℝ ps) (g : TensorPack ℝ ps) :
    (applyOneStep
      { init := init, batch := batch, update := upd,
        schedule := schedule, modifier := .lora r, horizon := horizon }
      cfg t u g).2 = u.2 := rfl

/-- **Theorem 7b (LoRA multi-step distributional frozen-base invariance)**: Along ANY stochastic
`evalDiscrete` run (including mini-batch SGD and DP-noisy gradients) started from frozen base
`θ_base`, the `frozenBase` component stays almost surely equal to `θ_base` at every step `t : ℕ`. -/
theorem evalDiscrete_lora_stateLaw_preserves_base {Z : Type*} {n : ℕ} {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (upd : UpdateAtom)
    (hdisc : upd ≠ .gradientFlow) (schedule : ScheduleSpec) (horizon : HorizonSpec) (r : ℕ)
    (cfg : UpdateConfig upd ps) (θ_base : TensorPack ℝ ps)
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
    [MeasurableSpace (PackStep upd.TensorState ps × TensorPack ℝ ps)]
    (d : Fin n → Z)
    (hmeas : ∀ k, Measurable
      (((OptimizerSpec.mk init batch upd schedule (.lora r) horizon).evalDiscrete
        hdisc cfg (Measure.dirac θ_base) fullGrad perExGrad).step k d))
    (hstep_meas : ∀ k u, Measurable
      (fun g : TensorPack ℝ ps =>
        applyOneStep (OptimizerSpec.mk init batch upd schedule (.lora r) horizon) cfg k u g))
    (hmeas_base : MeasurableSet
      {u : PackStep upd.TensorState ps × TensorPack ℝ ps | u.2 ≠ θ_base})
    (t : ℕ) :
    ∀ᵐ u ∂(((OptimizerSpec.mk init batch upd schedule (.lora r) horizon).evalDiscrete
        hdisc cfg (Measure.dirac θ_base) fullGrad perExGrad).stateLaw d t),
      u.2 = θ_base := by
  set spec : OptimizerSpec :=
    { init := init, batch := batch, update := upd,
      schedule := schedule, modifier := .lora r, horizon := horizon }
  set A := spec.evalDiscrete hdisc cfg (Measure.dirac θ_base) fullGrad perExGrad
  induction t with
  | zero =>
    rw [DiscreteAlgorithm.stateLaw_zero]
    change ∀ᵐ u ∂((Measure.dirac θ_base).map (spec.initState cfg)), u.2 = θ_base
    rw [map_dirac_any, MeasureTheory.ae_iff, Measure.dirac_apply' _ hmeas_base]
    exact Set.indicator_of_notMem (by simp [spec, OptimizerSpec.initState]) _
  | succ t ih =>
    rw [DiscreteAlgorithm.stateLaw_succ, MeasureTheory.ae_iff]
    rw [Measure.bind_apply hmeas_base (hmeas t).aemeasurable]
    have hzero : (fun u => A.step t d u {v | v.2 ≠ θ_base}) =ᵐ[A.stateLaw d t] fun _ => 0 := by
      filter_upwards [ih] with u hu
      change ((spec.batch.gradMeasure fullGrad perExGrad t d (spec.gradEvalPoint u)).bind
        (fun g => Measure.dirac (applyOneStep spec cfg t u g))) {v | v.2 ≠ θ_base} = 0
      have hgm : AEMeasurable
          (fun g : TensorPack ℝ ps => Measure.dirac (applyOneStep spec cfg t u g))
          (spec.batch.gradMeasure fullGrad perExGrad t d (spec.gradEvalPoint u)) :=
        (Measure.measurable_dirac.comp (hstep_meas t u)).aemeasurable
      rw [Measure.bind_apply hmeas_base hgm]
      have hsub : ∀ g : TensorPack ℝ ps,
          (Measure.dirac (applyOneStep spec cfg t u g)) {v | v.2 ≠ θ_base} = 0 := by
        intro g
        rw [Measure.dirac_apply' _ hmeas_base]
        exact Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq, not_not]
          exact hu) _
      calc
        ∫⁻ g, (Measure.dirac (applyOneStep spec cfg t u g)) {v | v.2 ≠ θ_base}
            ∂(spec.batch.gradMeasure fullGrad perExGrad t d (spec.gradEvalPoint u)) =
            ∫⁻ _ : TensorPack ℝ ps, (0 : ℝ≥0∞)
              ∂(spec.batch.gradMeasure fullGrad perExGrad t d (spec.gradEvalPoint u)) :=
          lintegral_congr hsub
        _ = 0 := lintegral_zero
    rw [lintegral_congr_ae hzero, lintegral_zero]

/-! ### 9. Continuous-Time Gradient-Flow Energy Dissipation (`isContinuousTime`) -/

/-- **Theorem 8 (Continuous-time energy dissipation)**: Along any `evalContinuous` trajectory
solving gradient flow `γ'(t) = -η(t) • ∇L(γ(t))` with `η(t) ≥ 0` on a differentiable loss
`L : TensorPack ℝ ps → ℝ`, the instantaneous energy dissipation rate equals
`deriv (L ∘ γ) t = -η(t) * ‖gradient L (γ t)‖² ≤ 0`. -/
theorem evalContinuous_gradientFlow_dissipates {D : Type*} {ps : List Shape}
    (spec : OptimizerSpec) (hcont : spec.update = .gradientFlow)
    (initParamLaw : Measure (TensorPack ℝ ps))
    (traj : D → ℝ≥0 → TensorPack ℝ ps → TensorPack ℝ ps)
    (htraj0 : ∀ d p, traj d 0 p = p)
    (L : TensorPack ℝ ps → ℝ) (η : ℝ → ℝ) (d : D) (p₀ : TensorPack ℝ ps) (t : ℝ)
    (hη : 0 ≤ η t)
    (hL : DifferentiableAt ℝ L
      ((spec.evalContinuous hcont initParamLaw traj htraj0).traj d t.toNNReal p₀))
    (hflow : HasDerivAt
      (fun s : ℝ => (spec.evalContinuous hcont initParamLaw traj htraj0).traj d s.toNNReal p₀)
      (-(η t) • gradient L
        ((spec.evalContinuous hcont initParamLaw traj htraj0).traj d t.toNNReal p₀)) t) :
    deriv (fun s : ℝ => L ((spec.evalContinuous hcont initParamLaw traj htraj0).traj
        d s.toNNReal p₀)) t =
      -(η t) * ‖gradient L
        ((spec.evalContinuous hcont initParamLaw traj htraj0).traj d t.toNNReal p₀)‖ ^ 2 ∧
    deriv (fun s : ℝ => L ((spec.evalContinuous hcont initParamLaw traj htraj0).traj
        d s.toNNReal p₀)) t ≤ 0 := by
  set F := spec.evalContinuous hcont initParamLaw traj htraj0
  set x := F.traj d t.toNNReal p₀
  have hgrad : HasGradientAt L (gradient L x) x := hL.hasGradientAt
  have hfderiv : HasFDerivAt L (InnerProductSpace.toDual ℝ (TensorPack ℝ ps) (gradient L x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hcomp : HasDerivAt (fun s : ℝ => L (F.traj d s.toNNReal p₀))
      (InnerProductSpace.toDual ℝ (TensorPack ℝ ps) (gradient L x)
        (-(η t) • gradient L x)) t :=
    hfderiv.comp_hasDerivAt t hflow
  have hval : InnerProductSpace.toDual ℝ (TensorPack ℝ ps) (gradient L x)
      (-(η t) • gradient L x) = -(η t) * ‖gradient L x‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  have hderiv : deriv (fun s : ℝ => L (F.traj d s.toNNReal p₀)) t =
      -(η t) * ‖gradient L x‖ ^ 2 := by
    rw [hcomp.deriv, hval]
  refine ⟨hderiv, ?_⟩
  rw [hderiv]
  nlinarith [sq_nonneg ‖gradient L x‖]

/-- Every `.gradientFlow` spec has `isContinuousTime = true`. -/
theorem isContinuousTime_of_gradientFlow (spec : OptimizerSpec)
    (hcont : spec.update = .gradientFlow) :
    spec.isContinuousTime = true := by
  simp [OptimizerSpec.isContinuousTime, hcont]

/-! ### 10. Frozen-Layer Mask Invariance (`trainableMask`, `S2-GAP-2`) -/

private theorem packCoordGet_applyWeightDecayAtomStep_frozen {ps : List Shape}
    (a : UpdateAtom) (cfg : UpdateConfig a ps) (lrs : PackScalars ps) (wd : ℝ)
    (cur : PackStep a.TensorState ps) (g : TensorPack ℝ ps)
    (c : PackCoord ps) (hfrozen : cfg.trainableMask.getCoord c = false) :
    packCoordGet (applyWeightDecayAtomStep a cfg lrs wd cur g).2 c = packCoordGet cur.2 c := by
  cases a with
  | adamW =>
    simp only [applyWeightDecayAtomStep, applyMaskedAtomStep, packCoordGet_blendByPackMask,
      hfrozen, Bool.false_eq_true, ↓reduceIte]
  | gd | sgd | momentumSgd | signGD | diagPrecondGD | adam
  | rmsProp | adaGrad | adadelta | muon | gaLore | gradientFlow =>
    simp only [applyWeightDecayAtomStep, applyMaskedAtomStep, packCoordGet_blendByPackMask,
      hfrozen, Bool.false_eq_true, ↓reduceIte]

/-- **Theorem 9a (Frozen-layer single-step invariance)**: For any non-projection modifier and any
coordinate `c : PackCoord ps` with `cfg.trainableMask.getCoord c = false`, one optimizer step
preserves the active parameter coordinate `c` identically (even under momentum, AdamW, or
decoupled weight decay). -/
theorem evalDiscrete_frozen_mask_invariant {ps : List Shape}
    (spec : OptimizerSpec)
    (hnonproj : ∀ ps' proj, spec.modifier ≠ .projection ps' proj)
    (cfg : UpdateConfig spec.update ps) (t : ℕ)
    (u : spec.StateType ps) (g : TensorPack ℝ ps)
    (c : PackCoord ps) (hfrozen : cfg.trainableMask.getCoord c = false) :
    packCoordGet (spec.activeStep (applyOneStep spec cfg t u g)).2 c =
      packCoordGet (spec.activeStep u).2 c := by
  cases spec with
  | mk init batch upd sched mod hor =>
    cases mod with
    | none =>
      simp only [OptimizerSpec.activeStep, applyOneStep, applyMaskedAtomStep, cast_eq,
        packCoordGet_blendByPackMask, hfrozen, Bool.false_eq_true, ↓reduceIte]
    | weightDecay wd =>
      simp only [OptimizerSpec.activeStep, applyOneStep, cast_eq]
      exact packCoordGet_applyWeightDecayAtomStep_frozen upd cfg _ wd u g c hfrozen
    | gradClip maxNorm =>
      simp only [OptimizerSpec.activeStep, applyOneStep, applyMaskedAtomStep, cast_eq,
        packCoordGet_blendByPackMask, hfrozen, Bool.false_eq_true, ↓reduceIte]
    | lora r =>
      simp only [OptimizerSpec.activeStep, applyOneStep, applyMaskedAtomStep, cast_eq,
        packCoordGet_blendByPackMask, hfrozen, Bool.false_eq_true, ↓reduceIte]
    | ema decay =>
      simp only [OptimizerSpec.activeStep, applyOneStep, applyMaskedAtomStep, cast_eq,
        packCoordGet_blendByPackMask, hfrozen, Bool.false_eq_true, ↓reduceIte]
    | projection ps' proj =>
      exact absurd rfl (hnonproj ps' proj)

/-- **Theorem 9b (Frozen-layer multi-step invariance)**: Across any number of deterministic steps
`k : ℕ`, every frozen coordinate `c` remains equal to its initial value. -/
theorem evalDiscrete_frozen_mask_iter_invariant {D : Type*} {ps : List Shape}
    (spec : OptimizerSpec)
    (hnonproj : ∀ ps' proj, spec.modifier ≠ .projection ps' proj)
    (cfg : UpdateConfig spec.update ps)
    (grad : D → TensorPack ℝ ps → TensorPack ℝ ps) (d : D) (u₀ : spec.StateType ps)
    (c : PackCoord ps) (hfrozen : cfg.trainableMask.getCoord c = false) (k : ℕ) :
    packCoordGet (spec.activeStep (DiscreteAlgorithm.detIterate
      (fun t d' u => applyOneStep spec cfg t u (grad d' (spec.gradEvalPoint u))) d u₀ k)).2 c =
      packCoordGet (spec.activeStep u₀).2 c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [DiscreteAlgorithm.detIterate]
    rw [evalDiscrete_frozen_mask_invariant spec hnonproj cfg k _ _ c hfrozen, ih]

/-! ### 11. SignGD ↔ DiagPrecondGD Equivalence (`S2-GAP-2`) -/

/-- **Theorem 10 (SignGD ↔ DiagPrecondGD equivalence)**: One `.signGD` step on gradient `g` equals
one `.diagPrecondGD` step with coordinatewise preconditioner `diagPrecond c = 1 / |g_masked(c)|`
(and `0` at `g_masked(c) = 0`), for arbitrary learning-rate schedule, per-tensor `lrPack`, and
`trainableMask`. -/
theorem evalDiscrete_signGD_eq_diagPrecondGD {ps : List Shape}
    (init : InitSpec) (batch : BatchSpec) (schedule : ScheduleSpec) (horizon : HorizonSpec)
    (cfgSign : UpdateConfig .signGD ps)
    (t : ℕ) (u : PackStep (fun _ => Unit) ps) (g : TensorPack ℝ ps) :
    applyOneStep
      { init := init, batch := batch, update := .signGD,
        schedule := schedule, modifier := .none, horizon := horizon }
      cfgSign t u g =
    applyOneStep
      { init := init, batch := batch, update := .diagPrecondGD,
        schedule := schedule, modifier := .none, horizon := horizon }
      { lr := cfgSign.lr
        lrPack := cfgSign.lrPack
        trainableMask := cfgSign.trainableMask
        diagPrecond := fun c =>
          if packCoordGet (applyPackMask cfgSign.trainableMask g) c = 0 then 0
          else (|packCoordGet (applyPackMask cfgSign.trainableMask g) c|)⁻¹ }
      t u g := by
  set specSign : OptimizerSpec :=
    { init := init, batch := batch, update := .signGD,
      schedule := schedule, modifier := .none, horizon := horizon }
  set specDiag : OptimizerSpec :=
    { init := init, batch := batch, update := .diagPrecondGD,
      schedule := schedule, modifier := .none, horizon := horizon }
  set gMasked := applyPackMask cfgSign.trainableMask g
  set cfgDiag : UpdateConfig .diagPrecondGD ps :=
    { lr := cfgSign.lr
      lrPack := cfgSign.lrPack
      trainableMask := cfgSign.trainableMask
      diagPrecond := fun c =>
        if packCoordGet gMasked c = 0 then 0 else (|packCoordGet gMasked c|)⁻¹ }
  have hlrs : effectiveLrPack specSign cfgSign t = effectiveLrPack specDiag cfgDiag t := rfl
  simp only [specSign, specDiag, applyOneStep, applyMaskedAtomStep, stepAtomPack, cast_eq, hlrs]
  congr 1
  apply pack_ext
  intro c
  simp only [packCoordGet_blendByPackMask, packCoordGet_packOfCoord]
  split_ifs with hm
  · have hsign : realSign (packCoordGet gMasked c) =
        (if packCoordGet gMasked c = 0 then 0 else (|packCoordGet gMasked c|)⁻¹) *
          packCoordGet gMasked c := by
      by_cases hx0 : packCoordGet gMasked c = 0
      · simp [hx0]
      · simp only [hx0, ↓reduceIte]
        unfold realSign
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · have hnot : ¬ (0 < packCoordGet gMasked c) := not_lt.mpr (le_of_lt hneg)
          simp only [hnot, ↓reduceIte, hneg]
          rw [abs_of_neg hneg]
          have hne : -(packCoordGet gMasked c) ≠ 0 := neg_ne_zero.mpr hx0
          field_simp [hne]
        · simp only [hpos, ↓reduceIte]
          rw [abs_of_pos hpos]
          field_simp [hx0]
    change packCoordGet u.2 c -
        (effectiveLrPack specDiag cfgDiag t).getCoord c * realSign (packCoordGet gMasked c) =
      packCoordGet u.2 c -
        (effectiveLrPack specDiag cfgDiag t).getCoord c *
          (if packCoordGet gMasked c = 0 then 0 else (|packCoordGet gMasked c|)⁻¹) *
          packCoordGet gMasked c
    rw [hsign, mul_assoc]
  · rfl

end OpenTheory.Objects.Optimizer
