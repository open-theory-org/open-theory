import Assumptions.Learner.Architecture
import Objects.Architecture.EuclideanPack
import Objects.Architecture.Feedforward
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Input Lipschitz Stability for Two-Layer & Grammar MLPs (`Theorems/Robustness/MLPLipschitz.lean`)

Migrates and upgrades `Theory/Learning/Bounds.lean` directly onto the Stage 2 spine
(`Objects.Architecture.Zoo.mlp`, `Objects.Architecture.Torch.MLP`,
`Objects.Architecture.EuclideanPack`, `Assumptions.Learner.Architecture.{InputLipschitz,
UniformInputLipschitz,GrammarMLP}`, and `Problems.TheoremFamily`):

1. **Euclidean Coordinate & Single-Neuron Lipschitz Calculus**: `l2Norm`, `l2Norm_eq_euclideanNorm`,
   `abs_dotProduct_le`, `abs_dotProduct_sub_le`, `lipschitz_const_nonneg`, `singleNeuron_lipschitz`,
   and explicit-constant two-layer input Lipschitz bound `twoLayer_lipschitz_explicit` (`LipschitzWith`).
2. **Grammar `Zoo.mlp` & `EuclideanPack` Norm Bounds**:
   * `grammarMlp_lipschitzWith`: explicit Frobenius-product Lipschitz constant for `(Zoo.mlp d m o).apply p`;
   * `mlpPack_frobenius_product_le_half_norm_sq`: via `EuclideanPack`, the product of layer
     Frobenius bounds satisfies `layerBound second * layerBound first ≤ ‖p‖² / 2`;
   * `grammarMlp_lipschitzWith_of_packNorm`: every parameter pack `p` with `‖p‖ ≤ R` defines a
     `(R² / 2)`-Lipschitz input map (`UniformInputLipschitz (R² / 2)` on closed parameter balls!).
3. **Canonical `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` Edges**:
   `archIsMlpInputLipschitzFamily ⪰ grammarMlpInputLipschitzFamily`, and
   `boundedPackMlpUniformLipschitzFamily ⪰ boundedPackMlpInputLipschitzFamily`.
-/

noncomputable section

open Spec TorchLean NN.GraphSpec
open OpenTheory.Objects OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.Learner.Architecture
open OpenTheory.Problems
open scoped BigOperators NNReal RealInnerProductSpace

namespace OpenTheory.Theorems.Robustness

/-! ## Section 1: Euclidean `l2Norm`, Cauchy–Schwarz & Explicit Two-Layer Lipschitz Bounds -/

/-- Euclidean inner product on `Fin d → ℝ`. -/
def dotProduct {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ j : Fin d, u j * v j

/-- Euclidean `ℓ₂` norm on `Fin d → ℝ`. -/
def l2Norm {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin d, u j ^ 2)

theorem l2Norm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ l2Norm u :=
  Real.sqrt_nonneg _

theorem l2Norm_sq {d : ℕ} (u : Fin d → ℝ) :
    l2Norm u ^ 2 = ∑ j : Fin d, u j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem l2Norm_eq_euclideanNorm {d : ℕ} (u : Fin d → ℝ) :
    l2Norm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
  have hsq : l2Norm u ^ 2 = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    rw [l2Norm_sq, EuclideanSpace.real_norm_sq_eq]
  exact (sq_eq_sq₀ (l2Norm_nonneg u) (norm_nonneg _)).mp hsq

theorem dotProduct_sub_right {d : ℕ} (u x y : Fin d → ℝ) :
    dotProduct u x - dotProduct u y = dotProduct u (fun j => x j - y j) := by
  unfold dotProduct
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Cauchy–Schwarz inequality for `dotProduct` and `l2Norm`. -/
theorem abs_dotProduct_le {d : ℕ} (u v : Fin d → ℝ) :
    |dotProduct u v| ≤ l2Norm u * l2Norm v := by
  let uE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  let vE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hinner : dotProduct u v = inner ℝ uE vE := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply, dotProduct, uE, vE]
  rw [hinner, l2Norm_eq_euclideanNorm u, l2Norm_eq_euclideanNorm v]
  exact abs_real_inner_le_norm uE vE

/-- Explicit Cauchy–Schwarz difference bound for `dotProduct` and `l2Norm`. -/
theorem abs_dotProduct_sub_le {d : ℕ} (u x y : Fin d → ℝ) :
    |dotProduct u x - dotProduct u y| ≤ l2Norm u * l2Norm (fun j => x j - y j) := by
  rw [dotProduct_sub_right]
  exact abs_dotProduct_le u (fun j => x j - y j)

/-- Any Lipschitz constant of a real function on `ℝ` is nonnegative. -/
theorem lipschitz_const_nonneg {σ : ℝ → ℝ} {L : ℝ}
    (hL : ∀ a b : ℝ, |σ a - σ b| ≤ L * |a - b|) : 0 ≤ L := by
  have h10 := hL 1 0
  have habs : (0 : ℝ) ≤ |σ 1 - σ 0| := abs_nonneg _
  have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h1, mul_one] at h10
  exact le_trans habs h10

/-- Explicit-constant input Lipschitz bound for a single hidden neuron. -/
theorem singleNeuron_lipschitz_of_lip {d : ℕ} (σ : ℝ → ℝ) (u x y : Fin d → ℝ)
    {L : ℝ} (hL : ∀ a b : ℝ, |σ a - σ b| ≤ L * |a - b|) :
    |σ (dotProduct u x) - σ (dotProduct u y)| ≤
      L * l2Norm u * l2Norm (fun j => x j - y j) := by
  have hL0 : 0 ≤ L := lipschitz_const_nonneg hL
  calc
    |σ (dotProduct u x) - σ (dotProduct u y)|
      ≤ L * |dotProduct u x - dotProduct u y| := hL _ _
    _ ≤ L * (l2Norm u * l2Norm (fun j => x j - y j)) :=
        mul_le_mul_of_nonneg_left (abs_dotProduct_sub_le u x y) hL0
    _ = L * l2Norm u * l2Norm (fun j => x j - y j) := by ring

/-- Explicit-constant input Lipschitz bound for a two-layer scalar network with activation `σ`. -/
theorem twoLayer_lipschitz_explicit {d m : ℕ} (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (b₁ : Fin m → ℝ) (w₂ : Fin m → ℝ) (b₂ : ℝ)
    (x y : Fin d → ℝ) {L : ℝ} (hL : ∀ a b : ℝ, |σ a - σ b| ≤ L * |a - b|) :
    |(∑ i : Fin m, w₂ i * σ (dotProduct (W₁ i) x + b₁ i) + b₂) -
        (∑ i : Fin m, w₂ i * σ (dotProduct (W₁ i) y + b₁ i) + b₂)| ≤
      (∑ i : Fin m, |w₂ i| * L * l2Norm (W₁ i)) * l2Norm (fun j => x j - y j) := by
  have hL0 : 0 ≤ L := lipschitz_const_nonneg hL
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul]
  have hgap : |σ (dotProduct (W₁ i) x + b₁ i) - σ (dotProduct (W₁ i) y + b₁ i)| ≤
      L * l2Norm (W₁ i) * l2Norm (fun j => x j - y j) := by
    calc |σ (dotProduct (W₁ i) x + b₁ i) - σ (dotProduct (W₁ i) y + b₁ i)|
        ≤ L * |(dotProduct (W₁ i) x + b₁ i) - (dotProduct (W₁ i) y + b₁ i)| := hL _ _
      _ = L * |dotProduct (W₁ i) x - dotProduct (W₁ i) y| := by ring_nf
      _ ≤ L * (l2Norm (W₁ i) * l2Norm (fun j => x j - y j)) :=
          mul_le_mul_of_nonneg_left (abs_dotProduct_sub_le (W₁ i) x y) hL0
      _ = L * l2Norm (W₁ i) * l2Norm (fun j => x j - y j) := by ring
  calc |w₂ i| * |σ (dotProduct (W₁ i) x + b₁ i) - σ (dotProduct (W₁ i) y + b₁ i)|
      ≤ |w₂ i| * (L * l2Norm (W₁ i) * l2Norm (fun j => x j - y j)) :=
        mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
    _ = |w₂ i| * L * l2Norm (W₁ i) * l2Norm (fun j => x j - y j) := by ring

/-- `LipschitzWith` upgrade of `twoLayer_lipschitz_explicit` on `EuclideanSpace ℝ (Fin d)`. -/
theorem twoLayer_lipschitzWith {d m : ℕ} (σ : ℝ → ℝ)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (b₁ : Fin m → ℝ) (w₂ : Fin m → ℝ) (b₂ : ℝ)
    {L : ℝ} (hL : ∀ a b : ℝ, |σ a - σ b| ≤ L * |a - b|) :
    LipschitzWith
      ⟨∑ i : Fin m, |w₂ i| * L * l2Norm (W₁ i),
        Finset.sum_nonneg fun _ _ =>
          mul_nonneg (mul_nonneg (abs_nonneg _) (lipschitz_const_nonneg hL)) (l2Norm_nonneg _)⟩
      (fun x : EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin m, w₂ i * σ (dotProduct (W₁ i) (fun j => x j) + b₁ i) + b₂) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  have hnorm : l2Norm (fun j => x j - y j) = ‖x - y‖ := by
    have heq : (WithLp.toLp 2 (fun j => x j - y j) : EuclideanSpace ℝ (Fin d)) = x - y := by
      ext j; rfl
    rw [l2Norm_eq_euclideanNorm, heq]
  rw [← hnorm]
  exact twoLayer_lipschitz_explicit σ W₁ b₁ w₂ b₂ (fun j => x j) (fun j => y j) hL

/-! ## Section 2: `Objects.Architecture.Zoo.mlp` & `EuclideanPack` Global & Uniform Lipschitz Bounds -/

/-- Exact Frobenius-product Lipschitz constant for any parameter pack of `Zoo.mlp d m o`. -/
def mlpPackLipschitzConst {d m o : ℕ} (p : TensorPack ℝ (Models.mlpParams d m o)) : ℝ≥0 :=
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
      Torch.layerBound ⟨w₂, b₂⟩ * Torch.layerBound ⟨w₁, b₁⟩

/-- Every parameter pack `p` of `Objects.Architecture.Zoo.mlp d m o` defines a globally
Lipschitz input-output tensor map with explicit constant `mlpPackLipschitzConst p`. -/
theorem grammarMlp_lipschitzWith {d m o : ℕ} (p : TensorPack ℝ (Models.mlpParams d m o)) :
    LipschitzWith (mlpPackLipschitzConst p) ((Zoo.mlp d m o).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    exact (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m o).lipschitz

private theorem matrixFrobeniusNorm_sq_eq_norm_sq {r c : ℕ} (W : Tensor ℝ [r, c]) :
    (Proofs.matrixFrobeniusNorm W) ^ 2 = ‖W‖ ^ 2 := by
  unfold Proofs.matrixFrobeniusNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by
    rw [Proofs.tensorNormSquared_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [TorchLean.Tensor.norm_sq_eq_sum]
  simp_rw [Proofs.tensorNormSquared_eq_sum]
  change (∑ i : Fin r, ∑ j : TorchLean.Tensor.Internal.Coord [c], (Tensor.get W i) j ^ 2) =
    ∑ p : Fin r × TorchLean.Tensor.Internal.Coord [c], W p ^ 2
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases j with ⟨k, ⟨⟩⟩
  have h1 : (Spec.get W i) (k, PUnit.unit) = Spec.get2 W i k :=
    (Tensor.getScalar_eq_apply (Spec.get W i) k).symm
  rw [h1, get2_eq_apply]

/-- **EuclideanPack Norm-Square Bound**: for any parameter pack
`p : TensorPack ℝ (Models.mlpParams d m o)`, the Frobenius-product Lipschitz constant is bounded
by half the squared `EuclideanPack` norm `‖p‖² / 2` (by AM–GM on the two weight matrices). -/
theorem mlpPackLipschitzConst_le_half_norm_sq {d m o : ℕ}
    (p : TensorPack ℝ (Models.mlpParams d m o)) :
    (mlpPackLipschitzConst p : ℝ) ≤ ‖p‖ ^ 2 / 2 := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have hnorm_w₁ : (Torch.layerBound ⟨w₁, b₁⟩ : ℝ) ^ 2 = ‖w₁‖ ^ 2 :=
      matrixFrobeniusNorm_sq_eq_norm_sq w₁
    have hnorm_w₂ : (Torch.layerBound ⟨w₂, b₂⟩ : ℝ) ^ 2 = ‖w₂‖ ^ 2 :=
      matrixFrobeniusNorm_sq_eq_norm_sq w₂
    have hpack_sq : ‖(TensorPack.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) :
        TensorPack ℝ (Models.mlpParams d m o))‖ ^ 2 =
        ‖w₁‖ ^ 2 + ‖b₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖b₂‖ ^ 2 := by
      rw [norm_sq_cons, norm_sq_cons, norm_sq_cons, norm_sq_cons, norm_sq_nil]
      ring
    have hamgm : 2 * ((Torch.layerBound ⟨w₂, b₂⟩ : ℝ) * (Torch.layerBound ⟨w₁, b₁⟩ : ℝ)) ≤
        (Torch.layerBound ⟨w₂, b₂⟩ : ℝ) ^ 2 + (Torch.layerBound ⟨w₁, b₁⟩ : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((Torch.layerBound ⟨w₂, b₂⟩ : ℝ) - (Torch.layerBound ⟨w₁, b₁⟩ : ℝ))]
    have hsum_le : ‖w₂‖ ^ 2 + ‖w₁‖ ^ 2 ≤
        ‖(TensorPack.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) :
          TensorPack ℝ (Models.mlpParams d m o))‖ ^ 2 := by
      rw [hpack_sq]
      nlinarith [sq_nonneg ‖b₁‖, sq_nonneg ‖b₂‖]
    change (Torch.layerBound ⟨w₂, b₂⟩ : ℝ) * (Torch.layerBound ⟨w₁, b₁⟩ : ℝ) ≤ _
    rw [hnorm_w₁, hnorm_w₂] at hamgm
    linarith

/-- Every `Zoo.mlp d m o` parameter pack inside the closed `EuclideanPack` ball `‖p‖ ≤ R` is
uniformly `(R² / 2)`-Lipschitz in its input. -/
theorem grammarMlp_lipschitzWith_of_packNorm {d m o : ℕ} {R : ℝ≥0}
    (p : TensorPack ℝ (Models.mlpParams d m o)) (hR : ‖p‖ ≤ R) :
    LipschitzWith (R ^ 2 / 2) ((Zoo.mlp d m o).apply p) := by
  refine (grammarMlp_lipschitzWith p).weaken ?_
  change (mlpPackLipschitzConst p : ℝ) ≤ (R : ℝ) ^ 2 / 2
  have h1 := mlpPackLipschitzConst_le_half_norm_sq p
  have hsq : ‖p‖ ^ 2 ≤ (R : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg p) R.coe_nonneg).mpr hR
  linarith

/-- Any model family satisfying `ArchitectureIs (Zoo.mlp d m o) model` is automatically
`Assumptions.Learner.Architecture.InputLipschitz`. -/
theorem architectureIs_mlp_inputLipschitz {Θ : Type*} {d m o : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : ArchitectureIs (Zoo.mlp d m o) model) :
    InputLipschitz model := by
  obtain ⟨decode, hd⟩ := h
  intro θ
  rw [hd θ]
  exact ⟨mlpPackLipschitzConst (decode θ), grammarMlp_lipschitzWith (decode θ)⟩

/-- Any model family realized by `Zoo.mlp d m o` whose decoded parameter packs stay inside the
closed `EuclideanPack` ball of radius `R` satisfies `UniformInputLipschitz (R² / 2)`. -/
theorem architectureIs_mlp_uniformInputLipschitz_of_packNorm {Θ : Type*} {d m o : ℕ} {R : ℝ≥0}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : ∃ decode : Θ → TensorPack ℝ (Models.mlpParams d m o),
      (∀ θ, ‖decode θ‖ ≤ R) ∧ ∀ θ, model θ = (Zoo.mlp d m o).apply (decode θ)) :
    UniformInputLipschitz (R ^ 2 / 2) model := by
  obtain ⟨decode, hR, hd⟩ := h
  intro θ
  rw [hd θ]
  exact grammarMlp_lipschitzWith_of_packNorm (decode θ) (hR θ)

/-! ## Section 3: Canonical `Problems.TheoremFamily` Exports & Dominance Edges -/

section TheoremFamilies

variable {d m o : ℕ} {Y Θ U T D : Type*} [Zero T]
  [MeasurableSpace (Tensor ℝ [d])]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- Canonical `TheoremFamily`: every `ArchitectureIs (Zoo.mlp d m o)` setup is `InputLipschitz`. -/
def archIsMlpInputLipschitzFamily :
    TheoremFamily (Setup (Tensor ℝ [d]) Y (Tensor ℝ [o]) Θ U T D) where
  region := {s | ArchitectureIs (Zoo.mlp d m o) s.model}
  conclusion := fun s => InputLipschitz s.model
  family := .robustness
  signature := {
    observable := .perturbationRobustness
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ hs => architectureIs_mlp_inputLipschitz hs

/-- Canonical `TheoremFamily`: every `GrammarMLP d m o` setup is `InputLipschitz`. -/
def grammarMlpInputLipschitzFamily :
    TheoremFamily (Setup (Tensor ℝ [d]) Y (Tensor ℝ [o]) Θ U T D) where
  region := {s | GrammarMLP d m o s.model}
  conclusion := fun s => InputLipschitz s.model
  family := .robustness
  signature := {
    observable := .perturbationRobustness
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ hs => architectureIs_mlp_inputLipschitz hs.architectureIs

/-- Canonical `TheoremFamily`: `EuclideanPack` radius-`R` bounded `Zoo.mlp` models are
uniformly `(R² / 2)`-Lipschitz (`UniformInputLipschitz`). -/
def boundedPackMlpUniformLipschitzFamily (R : ℝ≥0) :
    TheoremFamily (Setup (Tensor ℝ [d]) Y (Tensor ℝ [o]) Θ U T D) where
  region := {s | ∃ decode : Θ → TensorPack ℝ (Models.mlpParams d m o),
      (∀ θ, ‖decode θ‖ ≤ R) ∧ ∀ θ, s.model θ = (Zoo.mlp d m o).apply (decode θ)}
  conclusion := fun s => UniformInputLipschitz (R ^ 2 / 2) s.model
  family := .robustness
  signature := {
    observable := .perturbationRobustness
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ hs => architectureIs_mlp_uniformInputLipschitz_of_packNorm hs

/-- Canonical `TheoremFamily` (weaker conclusion): `EuclideanPack` radius-`R` bounded `Zoo.mlp`
models are `InputLipschitz`. -/
def boundedPackMlpInputLipschitzFamily (R : ℝ≥0) :
    TheoremFamily (Setup (Tensor ℝ [d]) Y (Tensor ℝ [o]) Θ U T D) where
  region := {s | ∃ decode : Θ → TensorPack ℝ (Models.mlpParams d m o),
      (∀ θ, ‖decode θ‖ ≤ R) ∧ ∀ θ, s.model θ = (Zoo.mlp d m o).apply (decode θ)}
  conclusion := fun s => InputLipschitz s.model
  family := .robustness
  signature := {
    observable := .perturbationRobustness
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ hs => (architectureIs_mlp_uniformInputLipschitz_of_packNorm hs).inputLipschitz

/-- **Kernel-checked dominance edge**: `ArchitectureIs (Zoo.mlp d m o)` dominates `GrammarMLP d m o`
(weaker region — drops surjectivity — with the same `InputLipschitz` guarantee). -/
theorem archIsMlp_dominates_grammarMlp :
    Dominates
      (archIsMlpInputLipschitzFamily (d := d) (m := m) (o := o) (Y := Y) (Θ := Θ) (U := U)
        (T := T) (D := D)).toClaimSpec
      (grammarMlpInputLipschitzFamily (d := d) (m := m) (o := o) (Y := Y) (Θ := Θ) (U := U)
        (T := T) (D := D)).toClaimSpec :=
  ⟨fun _ hs => hs.architectureIs, fun _ _ h => h⟩

/-- **Kernel-checked dominance edge**: `UniformInputLipschitz (R² / 2)` dominates `InputLipschitz`
on `EuclideanPack` radius-`R` bounded `Zoo.mlp` models. -/
theorem boundedPackUniform_dominates_inputLipschitz (R : ℝ≥0) :
    Dominates
      (boundedPackMlpUniformLipschitzFamily (d := d) (m := m) (o := o) (Y := Y) (Θ := Θ) (U := U)
        (T := T) (D := D) R).toClaimSpec
      (boundedPackMlpInputLipschitzFamily (d := d) (m := m) (o := o) (Y := Y) (Θ := Θ) (U := U)
        (T := T) (D := D) R).toClaimSpec :=
  ⟨Set.Subset.rfl, fun _ _ h => h.inputLipschitz⟩

end TheoremFamilies

end OpenTheory.Theorems.Robustness
