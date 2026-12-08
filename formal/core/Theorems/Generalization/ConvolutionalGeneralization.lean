import Theorems.Generalization.TrajectoryGeneralization
import Objects.Architecture.Atom
import Objects.Architecture.Syntax
import Objects.Setup
import Objects.Derived
import Assumptions.World.Sampling
import Assumptions.World.Task
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Foundations.Geometry.BallCover
import Theorems.Generalization.Covering
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Convolutional Neural Network Generalization, Translation Equivariance, and `PairedSetup` Separation

Layer 5 (`Theorems.Generalization.ConvolutionalGeneralization`) grounds cyclic convolutional
generalization and architectural separation vs. dense two-layer MLPs directly onto the Stage 2/3
spine:
1. **`Objects.Architecture.Atom.circularConv1d` Semantic Bridge**
   (`circularConv1d_eval_eq_convPreactivation`): exact equality between TorchLean/grammar
   `Atom.circularConv1d 1 c d k` (zero bias) and `convPreactivation` for canonical contiguous
   cyclic offsets;
2. **`Assumptions.Learner.Architecture.EquivariantModel` Grounding**
   (`convFeatureMap_equivariantModel`, `convForward_equivariantModel`, `convForward_task_invariant`):
   exact cyclic translation equivariance of convolutional feature maps and translation invariance of
   global average pooling;
3. **Receptive-Field Locality & `Objects.BatchSetup` Covering Generalization**
   (`patchEnergy_le_inputEnergy`, `conv_param_diff_le`, `convBall_loss_cover`,
   `conv_uniform_deviation_tail`, `conv_approx_erm_excess_risk_tail`) reusing
   `Foundations.Geometry.BallCover` and `Theorems.Generalization.Covering`;
4. **`Objects.PairedSetup` Architectural Separation (CNN vs. Dense MLP)**
   (`cnn_vs_mlp_pairedSetup_separation`): compares a `c`-channel `ConvNet k c` setup (`left`)
   against a `c`-unit dense `SmoothTwoLayerMLP d c` setup (`right`) on the SAME `World`, certifying
   both generalization tails together with strictly smaller parameter Lipschitz constant, strictly
   smaller covering cardinality, and exact `k / d < 1` log-covering complexity ratio;
5. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates`**.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Spec TorchLean StatLean.StatisticalLearning
open OpenTheory.Foundations.Geometry
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Derived
open OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Landscape.MLPBatchBounds
open OpenTheory.Theorems.Optimization.MLPBatchTrajectory
open OpenTheory.Theorems.Generalization.Covering
open OpenTheory.Theorems.Generalization.TrajectoryGeneralization
open scoped BigOperators ENNReal RealInnerProductSpace

namespace OpenTheory.Theorems.Generalization.ConvolutionalGeneralization

variable {d k c : ℕ}

/-! ## 1. Cyclic Patch Extraction, `ConvNet`, `Atom.circularConv1d` Bridge & `EquivariantModel` -/

/-- Cyclic spatial shift of a 1D spatial signal `x : Fin d → ℝ` by offset `s : Fin d`. -/
def spatialShift [NeZero d] (s : Fin d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x (i + s)

@[simp]
theorem spatialShift_apply [NeZero d] (s : Fin d) (x : Fin d → ℝ) (i : Fin d) :
    spatialShift s x i = x (i + s) := rfl

@[simp]
theorem spatialShift_zero [NeZero d] (x : Fin d → ℝ) :
    spatialShift 0 x = x := by
  ext i
  simp [spatialShift]

theorem spatialShift_add [NeZero d] (s₁ s₂ : Fin d) (x : Fin d → ℝ) :
    spatialShift s₁ (spatialShift s₂ x) = spatialShift (s₁ + s₂) x := by
  ext i
  simp [spatialShift, add_assoc]

/-- General receptive-field patch extractor indexed by `offset : Fin d → Fin k → Fin d`. -/
def extractPatch (offset : Fin d → Fin k → Fin d) (x : Fin d → ℝ)
    (p : Fin d) (j : Fin k) : ℝ :=
  x (offset p j)

/-- Canonical translation-equivariant cyclic patch extractor with offsets `embed : Fin k → Fin d`. -/
def cyclicPatch [NeZero d] (embed : Fin k → Fin d) (x : Fin d → ℝ)
    (p : Fin d) (j : Fin k) : ℝ :=
  extractPatch (fun q r => q + embed r) x p j

@[simp]
theorem cyclicPatch_apply [NeZero d] (embed : Fin k → Fin d) (x : Fin d → ℝ)
    (p : Fin d) (j : Fin k) :
    cyclicPatch embed x p j = x (p + embed j) := rfl

/-- Canonical contiguous cyclic offset map `j ↦ j mod d` matching `Atom.circularConv1d`. -/
def canonCyclicOffset [NeZero d] (j : Fin k) : Fin d :=
  ⟨j.val % d, Nat.mod_lt _ (NeZero.pos d)⟩

theorem cyclicPatch_shift [NeZero d] (embed : Fin k → Fin d) (s : Fin d)
    (x : Fin d → ℝ) (p : Fin d) (j : Fin k) :
    cyclicPatch embed (spatialShift s x) p j = cyclicPatch embed x (p + s) j := by
  simp only [cyclicPatch_apply, spatialShift_apply]
  congr 1
  exact add_right_comm p (embed j) s

/-- Smooth multi-channel 1D convolutional neural network (`ConvNet k c`) with kernel size `k`,
channel count `c`, shared spatial filters `W : Matrix (Fin c) (Fin k) ℝ`, differentiable
activation `σ : ℝ → ℝ`, and channel readout weights `α : Fin c → ℝ`. -/
structure ConvNet (k c : ℕ) where
  W : Matrix (Fin c) (Fin k) ℝ
  σ : ℝ → ℝ
  differentiable : Differentiable ℝ σ
  α : Fin c → ℝ

/-- Convolutional preactivation at channel `ch : Fin c` and spatial location `p : Fin d`. -/
def convPreactivation [NeZero d] (net : ConvNet k c) (embed : Fin k → Fin d)
    (x : Fin d → ℝ) (ch : Fin c) (p : Fin d) : ℝ :=
  ∑ j : Fin k, net.W ch j * cyclicPatch embed x p j

/-- Convolutional feature map at channel `ch : Fin c` and spatial location `p : Fin d`. -/
def convFeatureMap [NeZero d] (net : ConvNet k c) (embed : Fin k → Fin d)
    (x : Fin d → ℝ) (ch : Fin c) (p : Fin d) : ℝ :=
  net.σ (convPreactivation net embed x ch p)

/-- Global average pooled forward output of a multi-channel CNN over spatial positions `Fin d`. -/
def convForward [NeZero d] (net : ConvNet k c) (embed : Fin k → Fin d)
    (x : Fin d → ℝ) : ℝ :=
  (1 / (d : ℝ)) * ∑ p : Fin d, ∑ ch : Fin c, net.α ch * convFeatureMap net embed x ch p

/-- Pack `ConvNet.W : Matrix (Fin c) (Fin k) ℝ` into the parameter tensor `[c, 1, k]` of
`Objects.Architecture.Atom.circularConv1d 1 c d k`. -/
def convWeightTensor (W : Matrix (Fin c) (Fin k) ℝ) : Tensor ℝ [c, 1, k] :=
  TorchLean.Tensor.Internal.Rep.ofFn fun idx => W idx.1 idx.2.2.1

/-- Pack a 1-channel 1D spatial signal `x : Fin d → ℝ` into `Tensor ℝ [1, d]`. -/
def signalTensor (x : Fin d → ℝ) : Tensor ℝ [1, d] :=
  TorchLean.Tensor.Internal.Rep.ofFn fun idx => x idx.2.1

private theorem foldl_add_list {α : Type*} (l : List α) (g : α → ℝ) (init : ℝ) :
    l.foldl (fun acc a => acc + g a) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private theorem sum_map_finRange (n : ℕ) (g : Fin n → ℝ) :
    ((List.finRange n).map g).sum = ∑ j : Fin n, g j := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hto : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext j
    simp
  rw [← hto, List.sum_toFinset g hnodup]

/-- **Exact grounding onto `Objects.Architecture.Atom.circularConv1d`**:
evaluating `(Atom.circularConv1d 1 c d k (NeZero.pos d)).eval` with filter tensor
`convWeightTensor net.W`, zero bias, and input `signalTensor x` agrees identically with
`convPreactivation net canonCyclicOffset x` at every channel `ch` and position `p`. -/
theorem circularConv1d_eval_eq_convPreactivation [NeZero d] (net : ConvNet k c)
    (x : Fin d → ℝ) (ch : Fin c) (p : Fin d) :
    get2
      (((Atom.circularConv1d 1 c d k (NeZero.pos d)).eval
        (.cons (convWeightTensor net.W) (.cons (0 : Tensor ℝ [c]) .nil))
        (.cons (signalTensor x) .nil)).head) ch p =
      convPreactivation net canonCyclicOffset x ch p := by
  change get2
    (circularConv1dTensor (NeZero.pos d) (convWeightTensor net.W) (0 : Tensor ℝ [c])
      (signalTensor x)) ch p = convPreactivation net canonCyclicOffset x ch p
  unfold circularConv1dTensor
  rw [get2_eq_getScalar_get, get_dim]
  have hget : Tensor.getScalar
      (Tensor.dim fun i : Fin d =>
        Tensor.scalar
          ((List.finRange 1).foldl
            (fun acc c_1 =>
              (List.finRange k).foldl
                (fun acc' k_1 =>
                  let idx : Fin d := ⟨(i.val + k_1.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩
                  let wVal : ℝ := Tensor.getScalar (Spec.get (Spec.get (convWeightTensor net.W) ch) c_1) k_1
                  acc' + wVal * get2 (signalTensor x) c_1 idx)
                acc)
            (Tensor.getScalar (0 : Tensor ℝ [c]) ch))) p =
      (List.finRange 1).foldl
        (fun acc c_1 =>
          (List.finRange k).foldl
            (fun acc' k_1 =>
              let idx : Fin d := ⟨(p.val + k_1.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩
              let wVal : ℝ := Tensor.getScalar (Spec.get (Spec.get (convWeightTensor net.W) ch) c_1) k_1
              acc' + wVal * get2 (signalTensor x) c_1 idx)
            acc)
        (Tensor.getScalar (0 : Tensor ℝ [c]) ch) := by
    change (Spec.get (Tensor.dim fun i : Fin d => Tensor.scalar _) p).item = _
    rw [get_dim]
    rfl
  rw [hget]
  have hfin1 : List.finRange 1 = [0] := rfl
  rw [hfin1, List.foldl_cons, List.foldl_nil]
  have hbias0 : Tensor.getScalar (0 : Tensor ℝ [c]) ch = 0 := by
    simp [Tensor.getScalar_eq_apply]
  rw [hbias0]
  rw [foldl_add_list, zero_add, sum_map_finRange]
  unfold convPreactivation cyclicPatch extractPatch canonCyclicOffset
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : Tensor.getScalar (Spec.get (Spec.get (convWeightTensor net.W) ch) 0) j =
      net.W ch j := by
    simp [convWeightTensor, Tensor.getScalar_eq_apply, Spec.get,
      TorchLean.Tensor.Internal.Rep.get_ofFn]
  have hx : get2 (signalTensor x) 0 ⟨(p.val + j.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩ =
      x (p + ⟨j.val % d, Nat.mod_lt _ (NeZero.pos d)⟩) := by
    simp only [signalTensor, get2_eq_apply, TorchLean.Tensor.Internal.Rep.get_ofFn]
    congr 1
    apply Fin.ext
    change (p.val + j.val) % d = (p.val + j.val % d) % d
    rw [Nat.add_mod_mod]
  rw [hw, hx]

/-- Exact translation equivariance of convolutional preactivations. -/
theorem convPreactivation_shift_equivariant [NeZero d] (net : ConvNet k c)
    (embed : Fin k → Fin d) (s : Fin d) (x : Fin d → ℝ) (ch : Fin c) (p : Fin d) :
    convPreactivation net embed (spatialShift s x) ch p =
      spatialShift s (convPreactivation net embed x ch) p := by
  rw [spatialShift_apply]
  unfold convPreactivation
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cyclicPatch_shift]

/-- **Exact Translation Equivariance (`convFeatureMap_shift_equivariant`)**. -/
theorem convFeatureMap_shift_equivariant [NeZero d] (net : ConvNet k c)
    (embed : Fin k → Fin d) (s : Fin d) (x : Fin d → ℝ) (ch : Fin c) (p : Fin d) :
    convFeatureMap net embed (spatialShift s x) ch p =
      spatialShift s (convFeatureMap net embed x ch) p := by
  simp only [convFeatureMap, spatialShift_apply, convPreactivation_shift_equivariant]

/-- **Canonical Layer 3 Grounding (`convFeatureMap_equivariantModel`)**:
the multi-channel convolutional feature-map family satisfies
`Assumptions.Learner.Architecture.EquivariantModel` under the cyclic shift group `Fin d`. -/
theorem convFeatureMap_equivariantModel [NeZero d] (embed : Fin k → Fin d) :
    Architecture.EquivariantModel (G := Fin d)
      (fun s x => spatialShift s x)
      (fun s h ch => spatialShift s (h ch))
      (fun (net : ConvNet k c) x ch => convFeatureMap net embed x ch) := by
  intro net s x
  funext ch p
  exact convFeatureMap_shift_equivariant net embed s x ch p

/-- **Exact Translation Invariance of Global Average Pooling (`convForward_shift_invariant`)**. -/
theorem convForward_shift_invariant [NeZero d] (net : ConvNet k c)
    (embed : Fin k → Fin d) (s : Fin d) (x : Fin d → ℝ) :
    convForward net embed (spatialShift s x) = convForward net embed x := by
  unfold convForward
  congr 1
  have hshift : ∀ p : Fin d,
      (∑ ch : Fin c, net.α ch * convFeatureMap net embed (spatialShift s x) ch p) =
        ∑ ch : Fin c, net.α ch * convFeatureMap net embed x ch (p + s) := by
    intro p
    refine Finset.sum_congr rfl fun ch _ => ?_
    rw [convFeatureMap_shift_equivariant, spatialShift_apply]
  simp_rw [hshift]
  exact Equiv.sum_comp (Equiv.addRight s)
    (fun q => ∑ ch : Fin c, net.α ch * convFeatureMap net embed x ch q)

/-- **Canonical Layer 3 Grounding (`convForward_equivariantModel_invariant`)**:
the global-average-pooled CNN family satisfies `EquivariantModel` with trivial output action (i.e.,
exact `Task.Invariant` under cyclic shifts `spatialShift`). -/
theorem convForward_equivariantModel_invariant [NeZero d] (embed : Fin k → Fin d) :
    Architecture.EquivariantModel (G := Fin d)
      (fun s x => spatialShift s x)
      (fun _ y => y)
      (fun (net : ConvNet k c) x => convForward net embed x) ∧
    (∀ net : ConvNet k c, Task.Invariant (G := Fin d) spatialShift (convForward net embed)) := by
  refine ⟨fun net s x => convForward_shift_invariant net embed s x,
    fun net s x => convForward_shift_invariant net embed s x⟩

/-! ## 2. Receptive-Field Locality & Parameter Perturbation Lipschitz Bound -/

/-- Local receptive-field patch energy at spatial position `p : Fin d`. -/
def patchEnergy [NeZero d] (embed : Fin k → Fin d) (x : Fin d → ℝ) (p : Fin d) : ℝ :=
  ∑ j : Fin k, (cyclicPatch embed x p j) ^ 2

theorem patchEnergy_eq_inputEnergy_patch [NeZero d] (embed : Fin k → Fin d)
    (x : Fin d → ℝ) (p : Fin d) :
    patchEnergy embed x p = inputEnergy (cyclicPatch embed x p) := rfl

theorem patchEnergy_nonneg [NeZero d] (embed : Fin k → Fin d)
    (x : Fin d → ℝ) (p : Fin d) :
    0 ≤ patchEnergy embed x p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Local Patch Energy vs. Global Input Energy (`patchEnergy_le_inputEnergy`)**:
whenever `embed : Fin k → Fin d` is injective, local patch energy is bounded by global energy. -/
theorem patchEnergy_le_inputEnergy [NeZero d] (embed : Fin k → Fin d)
    (hembed : Function.Injective embed) (x : Fin d → ℝ) (p : Fin d) :
    patchEnergy embed x p ≤ inputEnergy x := by
  unfold patchEnergy inputEnergy cyclicPatch extractPatch
  let embP : Fin k ↪ Fin d :=
    ⟨fun j => p + embed j, fun j₁ j₂ h => hembed (add_left_cancel h)⟩
  have hmap : (∑ j : Fin k, x (p + embed j) ^ 2) =
      ∑ i ∈ (Finset.univ : Finset (Fin k)).map embP, x i ^ 2 := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (x i)

/-- Flatten a convolutional filter matrix `U : Matrix (Fin c) (Fin k) ℝ` into `Parameters (c * k)`. -/
def flattenConv (U : Matrix (Fin c) (Fin k) ℝ) : Parameters (c * k) := flatten U

/-- Unflatten `u : Parameters (c * k)` into a convolutional filter matrix. -/
def unflattenConv (u : Parameters (c * k)) : Matrix (Fin c) (Fin k) ℝ := unflatten u

@[simp]
theorem unflattenConv_flattenConv (U : Matrix (Fin c) (Fin k) ℝ) :
    unflattenConv (flattenConv U) = U := unflatten_flatten U

@[simp]
theorem flattenConv_unflattenConv (u : Parameters (c * k)) :
    flattenConv (unflattenConv u) = u := flatten_unflatten u

theorem unflattenConv_sub (u v : Parameters (c * k)) :
    unflattenConv (u - v) = unflattenConv u - unflattenConv v := unflatten_sub u v

/-- Displacing the shared convolutional filter weights `net.W` by `U`. -/
def convAtDisplacement (net : ConvNet k c) (U : Matrix (Fin c) (Fin k) ℝ) : ConvNet k c :=
  { net with W := net.W + U }

@[simp]
theorem convAtDisplacement_zero (net : ConvNet k c) :
    convAtDisplacement net 0 = net := by
  cases net
  simp [convAtDisplacement]

theorem convAtDisplacement_add (net : ConvNet k c) (U V : Matrix (Fin c) (Fin k) ℝ) :
    convAtDisplacement (convAtDisplacement net V) U = convAtDisplacement net (V + U) := by
  cases net
  simp [convAtDisplacement, add_assoc]

theorem convAtDisplacement_sub_cancel (net : ConvNet k c) (U V : Matrix (Fin c) (Fin k) ℝ) :
    convAtDisplacement (convAtDisplacement net V) (U - V) = convAtDisplacement net U := by
  rw [convAtDisplacement_add, add_sub_cancel]

/-- Convolutional filter preactivation shift at channel `ch` and position `p`. -/
def convPreShift [NeZero d] (U : Matrix (Fin c) (Fin k) ℝ) (embed : Fin k → Fin d)
    (x : Fin d → ℝ) (ch : Fin c) (p : Fin d) : ℝ :=
  preShift U (cyclicPatch embed x p) ch

theorem convPreactivation_displacement [NeZero d] (net : ConvNet k c)
    (U : Matrix (Fin c) (Fin k) ℝ) (embed : Fin k → Fin d)
    (x : Fin d → ℝ) (ch : Fin c) (p : Fin d) :
    convPreactivation (convAtDisplacement net U) embed x ch p =
      convPreactivation net embed x ch p + convPreShift U embed x ch p := by
  simp [convPreactivation, convAtDisplacement, convPreShift, preShift,
    add_mul, Finset.sum_add_distrib]

theorem convPreShift_unflattenConv_le_norm [NeZero d] (u : Parameters (c * k))
    (embed : Fin k → Fin d) (x : Fin d → ℝ) (ch : Fin c) (p : Fin d) :
    |convPreShift (unflattenConv u) embed x ch p| ≤
      ‖u‖ * Real.sqrt (patchEnergy embed x p) := by
  unfold convPreShift unflattenConv
  rw [patchEnergy_eq_inputEnergy_patch]
  exact preShift_unflatten_le_norm u (cyclicPatch embed x p) ch

/-- Single-position convolutional readout perturbation bound at spatial location `p`. -/
theorem convPosition_change_le [NeZero d] (net : ConvNet k c) (embed : Fin k → Fin d)
    (x : Fin d → ℝ) (U : Matrix (Fin c) (Fin k) ℝ) (p : Fin d)
    {A L D : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hα : ∀ ch, |net.α ch| ≤ A) (hσ : ∀ s, |deriv net.σ s| ≤ L)
    (hD : ∀ ch, |convPreShift U embed x ch p| ≤ D) :
    |(∑ ch : Fin c, net.α ch * convFeatureMap (convAtDisplacement net U) embed x ch p) -
      (∑ ch : Fin c, net.α ch * convFeatureMap net embed x ch p)| ≤
      c * A * L * D := by
  have hact (a b : ℝ) : |net.σ a - net.σ b| ≤ L * |a - b| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun u (_ : u ∈ Set.univ) => net.differentiable u)
        (fun u _ => show ‖deriv net.σ u‖ ≤ L from hσ u)
        (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ b) (Set.mem_univ a)
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin c, A * (L * D) := by
      apply Finset.sum_le_sum
      intro ch _
      rw [← mul_sub, abs_mul]
      apply mul_le_mul (hα ch) _ (abs_nonneg _) hA
      unfold convFeatureMap
      apply (hact _ _).trans
      rw [convPreactivation_displacement, add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (hD ch) hL
    _ = _ := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- **Receptive-Field Locality & Parameter Perturbation Lipschitz Bound (`conv_param_diff_le`)**:
global average pooling cancels the `d` spatial positions so the Lipschitz constant depends only
on local patch energy `E_patch` and is independent of the ambient dimension `d`. -/
theorem conv_param_diff_le [NeZero d] (net : ConvNet k c) (embed : Fin k → Fin d)
    (x : Fin d → ℝ) (u v : Parameters (c * k)) {A L E_patch : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hα : ∀ ch, |net.α ch| ≤ A) (hσ : ∀ s, |deriv net.σ s| ≤ L)
    (hpatch : ∀ p : Fin d, patchEnergy embed x p ≤ E_patch) :
    |convForward (convAtDisplacement net (unflattenConv u)) embed x -
      convForward (convAtDisplacement net (unflattenConv v)) embed x| ≤
      c * A * L * Real.sqrt E_patch * ‖u - v‖ := by
  have hd_pos : 0 < d := NeZero.pos d
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_real
  have h1 : convAtDisplacement net (unflattenConv u) =
      convAtDisplacement (convAtDisplacement net (unflattenConv v)) (unflattenConv (u - v)) := by
    rw [unflattenConv_sub, convAtDisplacement_sub_cancel]
  rw [h1]
  unfold convForward
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (one_div_nonneg.mpr hd_real.le)]
  let D : ℝ := ‖u - v‖ * Real.sqrt E_patch
  have hpos_bound : ∀ p : Fin d,
      |(∑ ch : Fin c, (convAtDisplacement net (unflattenConv v)).α ch *
          convFeatureMap
            (convAtDisplacement (convAtDisplacement net (unflattenConv v))
              (unflattenConv (u - v))) embed x ch p) -
        (∑ ch : Fin c, (convAtDisplacement net (unflattenConv v)).α ch *
          convFeatureMap (convAtDisplacement net (unflattenConv v)) embed x ch p)| ≤
        c * A * L * D := by
    intro p
    apply convPosition_change_le (convAtDisplacement net (unflattenConv v)) embed x
      (unflattenConv (u - v)) p hA hL hα hσ
    intro ch
    exact (convPreShift_unflattenConv_le_norm (u - v) embed x ch p).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hpatch p)) (norm_nonneg (u - v)))
  have hsum : |∑ p : Fin d,
      ((∑ ch : Fin c, (convAtDisplacement net (unflattenConv v)).α ch *
          convFeatureMap
            (convAtDisplacement (convAtDisplacement net (unflattenConv v))
              (unflattenConv (u - v))) embed x ch p) -
        (∑ ch : Fin c, (convAtDisplacement net (unflattenConv v)).α ch *
          convFeatureMap (convAtDisplacement net (unflattenConv v)) embed x ch p))| ≤
      (d : ℝ) * (c * A * L * D) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin d, (c * A * L * D) := Finset.sum_le_sum fun p _ => hpos_bound p
      _ = (d : ℝ) * (c * A * L * D) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    1 / (d : ℝ) * |∑ p : Fin d, _|
      ≤ 1 / (d : ℝ) * ((d : ℝ) * (c * A * L * D)) :=
        mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hd_real.le)
    _ = c * A * L * Real.sqrt E_patch * ‖u - v‖ := by
        dsimp [D]
        field_simp [hd_ne]

/-! ## 3. High-Probability Out-of-Sample Generalization Bounds for CNNs on `Objects.BatchSetup` -/

/-- Parameter-indexed CNN observation loss on `z : X × Y`. -/
def convParamLoss [NeZero d] {X Y : Type*} (net : ConvNet k c) (embed : Fin k → Fin d)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (u : Parameters (c * k)) (z : X × Y) : ℝ :=
  ℓ (convForward (convAtDisplacement net (unflattenConv u)) embed (xOf z.1)) (yOf z.2)

/-- Parameter-to-loss Lipschitz constant `L_ℓ * (c * A * L * √E_patch)` for a `c`-channel CNN. -/
def convLossLipConst (c : ℕ) (L_ℓ A L E_patch : ℝ) : ℝ :=
  L_ℓ * (c * A * L * Real.sqrt E_patch)

/-- Log-covering complexity proxy `p * log C_axis` for parameter dimension `p`. -/
def archComplexity (p : ℕ) (C_axis : ℝ) : ℝ :=
  (p : ℝ) * Real.log C_axis

/-- **CNN Parameter-to-Loss Lipschitz Bound (`convParamLoss_lipschitz`)**. -/
theorem convParamLoss_lipschitz [NeZero d] {X Y : Type*} (net : ConvNet k c)
    (embed : Fin k → Fin d) (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {L_ℓ A L E_patch : ℝ} (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hℓ : ∀ p₁ p₂ y, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * |p₁ - p₂|)
    (hα : ∀ ch, |net.α ch| ≤ A) (hσ : ∀ s, |deriv net.σ s| ≤ L)
    (hpatch : ∀ x p, patchEnergy embed (xOf x) p ≤ E_patch)
    (u v : Parameters (c * k)) (z : X × Y) :
    |convParamLoss net embed xOf yOf ℓ u z - convParamLoss net embed xOf yOf ℓ v z| ≤
      convLossLipConst c L_ℓ A L E_patch * ‖u - v‖ := by
  unfold convParamLoss convLossLipConst
  calc
    |ℓ (convForward (convAtDisplacement net (unflattenConv u)) embed (xOf z.1)) (yOf z.2) -
        ℓ (convForward (convAtDisplacement net (unflattenConv v)) embed (xOf z.1)) (yOf z.2)|
      ≤ L_ℓ * |convForward (convAtDisplacement net (unflattenConv u)) embed (xOf z.1) -
          convForward (convAtDisplacement net (unflattenConv v)) embed (xOf z.1)| := hℓ _ _ _
    _ ≤ L_ℓ * (c * A * L * Real.sqrt E_patch * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left
          (conv_param_diff_le net embed (xOf z.1) u v hA hL hα hσ (hpatch z.1)) hLℓ
    _ = L_ℓ * (c * A * L * Real.sqrt E_patch) * ‖u - v‖ := by ring

/-- **Explicit Finite Loss Cover for the CNN Parameter Ball (`convBall_loss_cover`)**. -/
theorem convBall_loss_cover [NeZero d] {X Y : Type*} (net : ConvNet k c)
    (embed : Fin k → Fin d) (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {L_ℓ A L E_patch rad δ : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hrad : 0 ≤ rad) (hδ : 0 < δ)
    (hℓ : ∀ p₁ p₂ y, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * |p₁ - p₂|)
    (hα : ∀ ch, |net.α ch| ≤ A) (hσ : ∀ s, |deriv net.σ s| ≤ L)
    (hpatch : ∀ x p, patchEnergy embed (xOf x) p ≤ E_patch) :
    ∃ models : Finset (Parameters (c * k)),
      (∀ g ∈ models, g ∈ trajectoryBall (c * k) rad) ∧
      models.card ≤ ballCoverCard rad δ (c * k) ∧
      ∀ u ∈ trajectoryBall (c * k) rad, ∃ g ∈ models, ∀ z,
        |convParamLoss net embed xOf yOf ℓ u z - convParamLoss net embed xOf yOf ℓ g z| ≤
          convLossLipConst c L_ℓ A L E_patch * δ := by
  obtain ⟨models, hmodels, hcard, hnet⟩ := euclideanBall_net (d := c * k) hrad hδ
  refine ⟨models, hmodels, hcard, ?_⟩
  intro u hu
  obtain ⟨g, hg, hdist⟩ := hnet u hu
  refine ⟨g, hg, fun z => ?_⟩
  have hlip := convParamLoss_lipschitz net embed xOf yOf ℓ hLℓ hA hL hℓ hα hσ hpatch u g z
  have hnn : 0 ≤ convLossLipConst c L_ℓ A L E_patch := by unfold convLossLipConst; positivity
  exact hlip.trans (mul_le_mul_of_nonneg_left hdist hnn)

/-- **High-Probability Out-of-Sample Uniform Risk Deviation Tail for CNNs
(`conv_uniform_deviation_tail`)** grounded on `Objects.BatchSetup`. -/
theorem conv_uniform_deviation_tail [NeZero d] {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup X Y ℝ (Parameters (c * k)) U n) [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (net : ConvNet k c) (embed : Fin k → Fin d)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (hmodel : ∀ u x, s.model u x = convForward (convAtDisplacement net (unflattenConv u)) embed (xOf x))
    (hloss_eq : ∀ o y, (s.loss o y).toReal = ℓ o (yOf y))
    {L_ℓ A L E_patch rad δ ε : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hrad : 0 ≤ rad) (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε)
    (hℓ : ∀ p₁ p₂ y, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * |p₁ - p₂|)
    (hmeas : ∀ u ∈ trajectoryBall (c * k) rad, Measurable (pointLossReal s u))
    (hα : ∀ ch, |net.α ch| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hpatch : ∀ x p, patchEnergy embed (xOf x) p ≤ E_patch) :
    s.sampling {dat | ∃ u ∈ trajectoryBall (c * k) rad,
      ε + 2 * (convLossLipConst c L_ℓ A L E_patch * δ) < |realEmpRisk s dat u - realRisk s u|} ≤
      ENNReal.ofReal (2 * (ballCoverCard rad δ (c * k) : ℝ) * Real.exp (-2 * n * ε ^ 2)) := by
  have hpt : ∀ u z, pointLossReal s u z = convParamLoss net embed xOf yOf ℓ u z := fun u z => by
    simp only [pointLossReal, pointLoss, convParamLoss, hmodel, hloss_eq]
  obtain ⟨models, hmodels, hcard, hcover⟩ :=
    convBall_loss_cover net embed xOf yOf ℓ hLℓ hA hL hrad hδ hℓ hα hσ hpatch
  have hcover' : ∀ u ∈ trajectoryBall (c * k) rad, ∃ g ∈ models,
      ∀ z, |pointLossReal s u z - pointLossReal s g z| ≤ convLossLipConst c L_ℓ A L E_patch * δ := by
    intro u hu
    obtain ⟨g, hg, hcg⟩ := hcover u hu
    exact ⟨g, hg, fun z => by simpa only [hpt] using hcg z⟩
  have htail := uniform_deviation_tail s hIID hloss (trajectoryBall (c * k) rad) models
    hmodels hmeas (convLossLipConst c L_ℓ A L E_patch * δ) ε hcover' hn hε
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  have hcard_real : (models.card : ℝ) ≤ (ballCoverCard rad δ (c * k) : ℝ) := by exact_mod_cast hcard
  have hexp : 0 ≤ Real.exp (-2 * n * ε ^ 2) := Real.exp_nonneg _
  nlinarith

/-- **High-Probability Excess Population Risk Tail for Approximate ERM CNN Learners
(`conv_approx_erm_excess_risk_tail`)** grounded on `Objects.BatchSetup`. -/
theorem conv_approx_erm_excess_risk_tail [NeZero d] {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup X Y ℝ (Parameters (c * k)) U n) [IsProbabilityMeasure (dataLaw s)]
    (hIID : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (net : ConvNet k c) (embed : Fin k → Fin d)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (hmodel : ∀ u x, s.model u x = convForward (convAtDisplacement net (unflattenConv u)) embed (xOf x))
    (hloss_eq : ∀ o y, (s.loss o y).toReal = ℓ o (yOf y))
    {L_ℓ A L E_patch rad δ ε η_opt : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hrad : 0 ≤ rad) (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε)
    (hℓ : ∀ p₁ p₂ y, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * |p₁ - p₂|)
    (hmeas : ∀ u ∈ trajectoryBall (c * k) rad, Measurable (pointLossReal s u))
    (hα : ∀ ch, |net.α ch| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hpatch : ∀ x p, patchEnergy embed (xOf x) p ≤ E_patch)
    (learner : (Fin n → X × Y) → Parameters (c * k))
    (htrain : ∀ dat, StatLean.StatisticalLearning.IsApproxERM
      (trajectoryBall (c * k) rad) (pointLossReal s) dat η_opt (learner dat)) :
    s.sampling {dat | ∃ u ∈ trajectoryBall (c * k) rad,
      realRisk s u + 2 * ε + 4 * (convLossLipConst c L_ℓ A L E_patch * δ) + η_opt <
        realRisk s (learner dat)} ≤
      ENNReal.ofReal (2 * (ballCoverCard rad δ (c * k) : ℝ) * Real.exp (-2 * n * ε ^ 2)) := by
  have hpt : ∀ u z, pointLossReal s u z = convParamLoss net embed xOf yOf ℓ u z := fun u z => by
    simp only [pointLossReal, pointLoss, convParamLoss, hmodel, hloss_eq]
  obtain ⟨models, hmodels, hcard, hcover⟩ :=
    convBall_loss_cover net embed xOf yOf ℓ hLℓ hA hL hrad hδ hℓ hα hσ hpatch
  have hcover' : ∀ u ∈ trajectoryBall (c * k) rad, ∃ g ∈ models,
      ∀ z, |pointLossReal s u z - pointLossReal s g z| ≤ convLossLipConst c L_ℓ A L E_patch * δ := by
    intro u hu
    obtain ⟨g, hg, hcg⟩ := hcover u hu
    exact ⟨g, hg, fun z => by simpa only [hpt] using hcg z⟩
  have htail := approx_learner_tail s hIID hloss (trajectoryBall (c * k) rad) models
    hmodels hmeas (convLossLipConst c L_ℓ A L E_patch * δ) ε η_opt hcover' learner htrain hn hε
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  have hcard_real : (models.card : ℝ) ≤ (ballCoverCard rad δ (c * k) : ℝ) := by exact_mod_cast hcard
  have hexp : 0 ≤ Real.exp (-2 * n * ε ^ 2) := Real.exp_nonneg _
  nlinarith

/-! ## 4. Strict Architectural Separation (CNN vs. Dense MLP) on `Objects.PairedSetup` -/

/-- **`Objects.PairedSetup` Architectural Separation (`cnn_vs_mlp_pairedSetup_separation`)**:
comparing a `c`-channel cyclic CNN (`paired.left`) against a `c`-unit dense two-layer MLP
(`paired.right`) on the **same `World`** (`paired.same_world`), when `0 < c`, `0 < k < d`,
and local patch energy satisfies `E_patch < E_global`:
1. Both architectures enjoy their explicit IID covering uniform-deviation tails on `paired`;
2. The CNN parameter-to-loss Lipschitz constant is strictly smaller than the dense MLP's;
3. The CNN covering cardinality `ballCoverCard rad δ (c * k)` is strictly smaller than the dense
   MLP covering cardinality `ballCoverCard rad δ (c * d)`;
4. The log-covering complexity ratio equals `(k : ℝ) / (d : ℝ) < 1` for every `C_axis > 1`. -/
theorem cnn_vs_mlp_pairedSetup_separation [NeZero d] {X Y U₁ U₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂] {n : ℕ}
    (paired : PairedSetup X Y ℝ
      (Parameters (c * k)) U₁ ℕ (Fin n → X × Y)
      (Parameters (c * d)) U₂ ℕ (Fin n → X × Y))
    [IsProbabilityMeasure (dataLaw paired.left)]
    (hIID_L : Sampling.IID (dataLaw paired.left) paired.left.sampling)
    (hIID_R : Sampling.IID (dataLaw paired.right) paired.right.sampling)
    (hloss_L : Objective.Bounded01 paired.left.loss)
    (hloss_R : Objective.Bounded01 paired.right.loss)
    (cnn : ConvNet k c) (mlp : SmoothTwoLayerMLP d c) (embed : Fin k → Fin d)
    (xOf : X → Fin d → ℝ) (yOf : Y → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (hmod_L : ∀ u x, paired.left.model u x =
      convForward (convAtDisplacement cnn (unflattenConv u)) embed (xOf x))
    (hmod_R : ∀ u x, paired.right.model u x =
      (atDisplacement mlp (unflatten u)).forward (xOf x))
    (hleq_L : ∀ o y, (paired.left.loss o y).toReal = ℓ o (yOf y))
    (hleq_R : ∀ o y, (paired.right.loss o y).toReal = ℓ o (yOf y))
    {L_ℓ A L E_patch E_global rad δ ε C_axis : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hkd : k < d)
    (hLℓ : 0 < L_ℓ) (hA : 0 < A) (hL : 0 < L)
    (hEp_nn : 0 ≤ E_patch) (hE_lt : E_patch < E_global)
    (hrad : 0 < rad) (hδ : 0 < δ) (hn : 1 ≤ n) (hε : 0 < ε) (hC : 1 < C_axis)
    (hℓ : ∀ p₁ p₂ y, |ℓ p₁ y - ℓ p₂ y| ≤ L_ℓ * |p₁ - p₂|)
    (hmeas_L : ∀ u ∈ trajectoryBall (c * k) rad, Measurable (pointLossReal paired.left u))
    (hmeas_R : ∀ u ∈ trajectoryBall (c * d) rad, Measurable (pointLossReal paired.right u))
    (hα : ∀ ch, |cnn.α ch| ≤ A) (hσ_L : ∀ v, |deriv cnn.σ v| ≤ L)
    (hW : ∀ i, |mlp.W₂ 0 i| ≤ A) (hσ_R : ∀ v, |deriv mlp.σ v| ≤ L)
    (hpatch : ∀ x p, patchEnergy embed (xOf x) p ≤ E_patch)
    (hx : ∀ x, inputEnergy (xOf x) ≤ E_global) :
    paired.left.sampling {dat | ∃ u ∈ trajectoryBall (c * k) rad,
      ε + 2 * (convLossLipConst c L_ℓ A L E_patch * δ) <
        |realEmpRisk paired.left dat u - realRisk paired.left u|} ≤
      ENNReal.ofReal (2 * (ballCoverCard rad δ (c * k) : ℝ) * Real.exp (-2 * n * ε ^ 2)) ∧
    paired.right.sampling {dat | ∃ u ∈ trajectoryBall (c * d) rad,
      ε + 2 * (paramLossLipConst c L_ℓ A L E_global * δ) <
        |realEmpRisk paired.right dat u - realRisk paired.right u|} ≤
      ENNReal.ofReal (2 * (ballCoverCard rad δ (c * d) : ℝ) * Real.exp (-2 * n * ε ^ 2)) ∧
    convLossLipConst c L_ℓ A L E_patch < paramLossLipConst c L_ℓ A L E_global ∧
    ballCoverCard rad δ (c * k) < ballCoverCard rad δ (c * d) ∧
    archComplexity (c * k) C_axis / archComplexity (c * d) C_axis = (k : ℝ) / (d : ℝ) ∧
    (k : ℝ) / (d : ℝ) < 1 := by
  have hprob_R : IsProbabilityMeasure (dataLaw paired.right) := by
    have hlaw : dataLaw paired.right = dataLaw paired.left := paired.same_dataLaw.symm
    rw [hlaw]
    infer_instance
  have htail_L := conv_uniform_deviation_tail paired.left hIID_L hloss_L cnn embed xOf yOf ℓ
    hmod_L hleq_L hLℓ.le hA.le hL.le hrad.le hδ hn hε hℓ hmeas_L hα hσ_L hpatch
  have htail_R := @trajectory_uniform_deviation_tail d c X Y U₂ _ _ _ n paired.right hprob_R
    hIID_R hloss_R mlp xOf yOf ℓ hmod_R hleq_R L_ℓ A L E_global rad δ ε
    hLℓ.le hA.le hL.le hrad.le hδ hn hε hℓ hmeas_R hW hσ_R hx
  have hlip_lt : convLossLipConst c L_ℓ A L E_patch < paramLossLipConst c L_ℓ A L E_global := by
    unfold convLossLipConst paramLossLipConst
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have hsqrt : Real.sqrt E_patch < Real.sqrt E_global := Real.sqrt_lt_sqrt hEp_nn hE_lt
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsqrt (by positivity)) hLℓ
  have hcard_lt : ballCoverCard rad δ (c * k) < ballCoverCard rad δ (c * d) := by
    unfold ballCoverCard
    have hck_lt_cd : c * k < c * d := Nat.mul_lt_mul_of_pos_left hkd hc
    have haxis_le : coverAxis rad δ (c * k) + 1 ≤ coverAxis rad δ (c * d) + 1 := by
      apply Nat.add_le_add_right
      unfold coverAxis
      apply max_le_max le_rfl
      apply Nat.ceil_mono
      have hle_real : ((c * k : ℕ) : ℝ) ≤ ((c * d : ℕ) : ℝ) := Nat.cast_le.mpr hck_lt_cd.le
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_real) (mul_nonneg (by norm_num) hrad.le))
        hδ.le
    have hbase_ge_two : 2 ≤ coverAxis rad δ (c * d) + 1 := by
      have h1 : 1 ≤ coverAxis rad δ (c * d) := le_max_left 1 _
      omega
    calc (coverAxis rad δ (c * k) + 1) ^ (c * k)
        ≤ (coverAxis rad δ (c * d) + 1) ^ (c * k) := Nat.pow_le_pow_left haxis_le (c * k)
      _ < (coverAxis rad δ (c * d) + 1) ^ (c * d) := Nat.pow_lt_pow_right hbase_ge_two hck_lt_cd
  have hratio : archComplexity (c * k) C_axis / archComplexity (c * d) C_axis = (k : ℝ) / (d : ℝ) ∧
      (k : ℝ) / (d : ℝ) < 1 := by
    have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hc)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_trans hk hkd)
    have hlog_ne : Real.log C_axis ≠ 0 := ne_of_gt (Real.log_pos hC)
    refine ⟨?_, ?_⟩
    · unfold archComplexity
      push_cast
      have hnum : (c : ℝ) * (k : ℝ) * Real.log C_axis =
          (k : ℝ) * ((c : ℝ) * Real.log C_axis) := by ring
      have hden : (c : ℝ) * (d : ℝ) * Real.log C_axis =
          (d : ℝ) * ((c : ℝ) * Real.log C_axis) := by ring
      rw [hnum, hden, mul_div_mul_right (k : ℝ) (d : ℝ) (mul_ne_zero hc_ne hlog_ne)]
    · rw [div_lt_one hd_pos]
      exact Nat.cast_lt.mpr hkd
  exact ⟨htail_L, htail_R, hlip_lt, hcard_lt, hratio.1, hratio.2⟩

/-! ## 5. First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` -/

section TheoremFamilies

/-- Configuration bundle for CNN out-of-sample generalization on `Objects.BatchSetup`. -/
structure ConvGenConfig (d k c n : ℕ) [NeZero d] (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] where
  setup : BatchSetup X Y ℝ (Parameters (c * k)) U n
  net : ConvNet k c
  embed : Fin k → Fin d
  xOf : X → Fin d → ℝ
  yOf : Y → ℝ
  ℓ : ℝ → ℝ → ℝ
  L_ℓ : ℝ
  A : ℝ
  L : ℝ
  E_patch : ℝ
  rad : ℝ
  δ : ℝ
  ε : ℝ
  η_opt : ℝ
  learner : (Fin n → X × Y) → Parameters (c * k)

/-- Base region for CNN uniform covering generalization on `ConvGenConfig`. -/
def convBallRegion (d k c n : ℕ) [NeZero d] (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] :
    Set (ConvGenConfig d k c n X Y U) :=
  {cfg |
    IsProbabilityMeasure (dataLaw cfg.setup) ∧
    Sampling.IID (dataLaw cfg.setup) cfg.setup.sampling ∧
    Objective.Bounded01 cfg.setup.loss ∧
    (∀ u x, cfg.setup.model u x =
      convForward (convAtDisplacement cfg.net (unflattenConv u)) cfg.embed (cfg.xOf x)) ∧
    (∀ o y, (cfg.setup.loss o y).toReal = cfg.ℓ o (cfg.yOf y)) ∧
    0 ≤ cfg.L_ℓ ∧ 0 ≤ cfg.A ∧ 0 ≤ cfg.L ∧ 0 ≤ cfg.rad ∧ 0 < cfg.δ ∧ 1 ≤ n ∧ 0 < cfg.ε ∧
    (∀ p₁ p₂ y, |cfg.ℓ p₁ y - cfg.ℓ p₂ y| ≤ cfg.L_ℓ * |p₁ - p₂|) ∧
    (∀ u ∈ trajectoryBall (c * k) cfg.rad, Measurable (pointLossReal cfg.setup u)) ∧
    (∀ ch, |cfg.net.α ch| ≤ cfg.A) ∧
    (∀ v, |deriv cfg.net.σ v| ≤ cfg.L) ∧
    (∀ x p, patchEnergy cfg.embed (cfg.xOf x) p ≤ cfg.E_patch)}

/-- Canonical `TheoremFamily`: CNN uniform risk deviation over `trajectoryBall (c * k) rad`. -/
def convUniformDeviationFamily (d k c n : ℕ) [NeZero d] (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] :
    TheoremFamily (ConvGenConfig d k c n X Y U) where
  region := convBallRegion d k c n X Y U
  conclusion := fun cfg =>
    cfg.setup.sampling {dat | ∃ u ∈ trajectoryBall (c * k) cfg.rad,
      cfg.ε + 2 * (convLossLipConst c cfg.L_ℓ cfg.A cfg.L cfg.E_patch * cfg.δ) <
        |realEmpRisk cfg.setup dat u - realRisk cfg.setup u|} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard cfg.rad cfg.δ (c * k) : ℝ) * Real.exp (-2 * n * cfg.ε ^ 2))
  family := .generalization
  signature := {
    observable := .generalization
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := by
    intro cfg hc
    rcases hc with ⟨hprob, hIID, hloss, hmod, hleq, hLℓ, hA, hL, hrad, hδ, hn, hε, hℓ, hmeas, hα, hσ, hpatch⟩
    exact @conv_uniform_deviation_tail d k c _ X Y U _ _ _ n cfg.setup hprob hIID hloss
      cfg.net cfg.embed cfg.xOf cfg.yOf cfg.ℓ hmod hleq cfg.L_ℓ cfg.A cfg.L cfg.E_patch
      cfg.rad cfg.δ cfg.ε hLℓ hA hL hrad hδ hn hε hℓ hmeas hα hσ hpatch

/-- Canonical `TheoremFamily`: CNN approximate-ERM excess risk over `trajectoryBall (c * k) rad`. -/
def convApproxERMExcessFamily (d k c n : ℕ) [NeZero d] (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] :
    TheoremFamily (ConvGenConfig d k c n X Y U) where
  region := {cfg |
    cfg ∈ convBallRegion d k c n X Y U ∧
    ∀ dat, StatLean.StatisticalLearning.IsApproxERM
      (trajectoryBall (c * k) cfg.rad) (pointLossReal cfg.setup) dat cfg.η_opt (cfg.learner dat)}
  conclusion := fun cfg =>
    cfg.setup.sampling {dat | ∃ u ∈ trajectoryBall (c * k) cfg.rad,
      realRisk cfg.setup u + 2 * cfg.ε +
        4 * (convLossLipConst c cfg.L_ℓ cfg.A cfg.L cfg.E_patch * cfg.δ) + cfg.η_opt <
        realRisk cfg.setup (cfg.learner dat)} ≤
      ENNReal.ofReal
        (2 * (ballCoverCard cfg.rad cfg.δ (c * k) : ℝ) * Real.exp (-2 * n * cfg.ε ^ 2))
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := by
    intro cfg hc
    rcases hc with ⟨⟨hprob, hIID, hloss, hmod, hleq, hLℓ, hA, hL, hrad, hδ, hn, hε, hℓ, hmeas, hα, hσ, hpatch⟩, htrain⟩
    exact @conv_approx_erm_excess_risk_tail d k c _ X Y U _ _ _ n cfg.setup hprob hIID hloss
      cfg.net cfg.embed cfg.xOf cfg.yOf cfg.ℓ hmod hleq cfg.L_ℓ cfg.A cfg.L cfg.E_patch
      cfg.rad cfg.δ cfg.ε cfg.η_opt hLℓ hA hL hrad hδ hn hε hℓ hmeas hα hσ hpatch cfg.learner htrain

/-- **Kernel-checked dominance**: CNN uniform deviation dominates CNN approximate-ERM excess risk. -/
theorem convUniformDeviation_dominates_convApproxERM (d k c n : ℕ) [NeZero d] (X Y U : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] :
    Dominates
      (convUniformDeviationFamily d k c n X Y U).toClaimSpec
      (convApproxERMExcessFamily d k c n X Y U).toClaimSpec := by
  refine ⟨fun cfg hc => hc.1, fun cfg hc hunif => ?_⟩
  refine le_trans (measure_mono ?_) hunif
  intro dat hdat
  obtain ⟨u, hu, hbad⟩ := hdat
  by_contra hnone
  have hdev : ∀ g ∈ trajectoryBall (c * k) cfg.rad,
      |realEmpRisk cfg.setup dat g - realRisk cfg.setup g| ≤
        cfg.ε + 2 * (convLossLipConst c cfg.L_ℓ cfg.A cfg.L cfg.E_patch * cfg.δ) := by
    simpa only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] using hnone
  have ha := abs_le.mp (hdev (cfg.learner dat) (hc.2 dat).1)
  have hb := abs_le.mp (hdev u hu)
  have ho := (hc.2 dat).2 u hu
  change realEmpRisk cfg.setup dat (cfg.learner dat) ≤
    realEmpRisk cfg.setup dat u + cfg.η_opt at ho
  linarith

/-- Configuration bundle for `PairedSetup` CNN vs. Dense MLP architectural separation. -/
structure CNNvsMLPPairedConfig (d k c n : ℕ) [NeZero d] (X Y U₁ U₂ : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂] where
  paired : PairedSetup X Y ℝ
    (Parameters (c * k)) U₁ ℕ (Fin n → X × Y)
    (Parameters (c * d)) U₂ ℕ (Fin n → X × Y)
  cnn : ConvNet k c
  mlp : SmoothTwoLayerMLP d c
  embed : Fin k → Fin d
  xOf : X → Fin d → ℝ
  yOf : Y → ℝ
  ℓ : ℝ → ℝ → ℝ
  L_ℓ : ℝ
  A : ℝ
  L : ℝ
  E_patch : ℝ
  E_global : ℝ
  rad : ℝ
  δ : ℝ
  ε : ℝ
  C_axis : ℝ

/-- Canonical `TheoremFamily`: paired CNN vs. Dense MLP architectural separation on `PairedSetup`. -/
def cnnVsMlpPairedSeparationFamily (d k c n : ℕ) [NeZero d] (X Y U₁ U₂ : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂] :
    TheoremFamily (CNNvsMLPPairedConfig d k c n X Y U₁ U₂) where
  region := {cfg |
    IsProbabilityMeasure (dataLaw cfg.paired.left) ∧
    Sampling.IID (dataLaw cfg.paired.left) cfg.paired.left.sampling ∧
    Sampling.IID (dataLaw cfg.paired.right) cfg.paired.right.sampling ∧
    Objective.Bounded01 cfg.paired.left.loss ∧
    Objective.Bounded01 cfg.paired.right.loss ∧
    (∀ u x, cfg.paired.left.model u x =
      convForward (convAtDisplacement cfg.cnn (unflattenConv u)) cfg.embed (cfg.xOf x)) ∧
    (∀ u x, cfg.paired.right.model u x =
      (atDisplacement cfg.mlp (unflatten u)).forward (cfg.xOf x)) ∧
    (∀ o y, (cfg.paired.left.loss o y).toReal = cfg.ℓ o (cfg.yOf y)) ∧
    (∀ o y, (cfg.paired.right.loss o y).toReal = cfg.ℓ o (cfg.yOf y)) ∧
    0 < c ∧ 0 < k ∧ k < d ∧
    0 < cfg.L_ℓ ∧ 0 < cfg.A ∧ 0 < cfg.L ∧ 0 ≤ cfg.E_patch ∧ cfg.E_patch < cfg.E_global ∧
    0 < cfg.rad ∧ 0 < cfg.δ ∧ 1 ≤ n ∧ 0 < cfg.ε ∧ 1 < cfg.C_axis ∧
    (∀ p₁ p₂ y, |cfg.ℓ p₁ y - cfg.ℓ p₂ y| ≤ cfg.L_ℓ * |p₁ - p₂|) ∧
    (∀ u ∈ trajectoryBall (c * k) cfg.rad, Measurable (pointLossReal cfg.paired.left u)) ∧
    (∀ u ∈ trajectoryBall (c * d) cfg.rad, Measurable (pointLossReal cfg.paired.right u)) ∧
    (∀ ch, |cfg.cnn.α ch| ≤ cfg.A) ∧
    (∀ v, |deriv cfg.cnn.σ v| ≤ cfg.L) ∧
    (∀ i, |cfg.mlp.W₂ 0 i| ≤ cfg.A) ∧
    (∀ v, |deriv cfg.mlp.σ v| ≤ cfg.L) ∧
    (∀ x p, patchEnergy cfg.embed (cfg.xOf x) p ≤ cfg.E_patch) ∧
    (∀ x, inputEnergy (cfg.xOf x) ≤ cfg.E_global)}
  conclusion := fun cfg =>
    convLossLipConst c cfg.L_ℓ cfg.A cfg.L cfg.E_patch <
      paramLossLipConst c cfg.L_ℓ cfg.A cfg.L cfg.E_global ∧
    ballCoverCard cfg.rad cfg.δ (c * k) < ballCoverCard cfg.rad cfg.δ (c * d) ∧
    archComplexity (c * k) cfg.C_axis / archComplexity (c * d) cfg.C_axis = (k : ℝ) / (d : ℝ) ∧
    (k : ℝ) / (d : ℝ) < 1
  family := .generalization
  signature := {
    observable := .generalization
    operator := .pairedSeparation
    quantifier := .highProb
    modality := .separation
  }
  proved := by
    intro cfg hc
    rcases hc with ⟨hprob, hIID_L, hIID_R, hloss_L, hloss_R, hmod_L, hmod_R, hleq_L, hleq_R,
      hc_pos, hk_pos, hkd, hLℓ, hA, hL, hEp_nn, hE_lt, hrad, hδ, hn, hε, hC, hℓ,
      hmeas_L, hmeas_R, hα, hσ_L, hW, hσ_R, hpatch, hx⟩
    have hsep := @cnn_vs_mlp_pairedSetup_separation d k c _ X Y U₁ U₂ _ _ _ _ n cfg.paired
      hprob hIID_L hIID_R hloss_L hloss_R cfg.cnn cfg.mlp cfg.embed cfg.xOf cfg.yOf cfg.ℓ
      hmod_L hmod_R hleq_L hleq_R cfg.L_ℓ cfg.A cfg.L cfg.E_patch cfg.E_global cfg.rad cfg.δ
      cfg.ε cfg.C_axis hc_pos hk_pos hkd hLℓ hA hL hEp_nn hE_lt hrad hδ hn hε hC hℓ
      hmeas_L hmeas_R hα hσ_L hW hσ_R hpatch hx
    exact ⟨hsep.2.2.1, hsep.2.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2⟩

end TheoremFamilies

end OpenTheory.Theorems.Generalization.ConvolutionalGeneralization
