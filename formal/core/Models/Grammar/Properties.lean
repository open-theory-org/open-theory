import Models.Grammar.Feedforward
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod

/-! # Analytic properties of grammar architectures: piecewise affinity and positive homogeneity

This file proves the model-layer instances behind the regularity primitives
`Assumptions.Architecture.PiecewiseAffine` and `Assumptions.Architecture.PositivelyHomogeneous`
of the atlas (`docs/atlas.md`, `formal/core/Assumptions/Architecture.lean`).

To respect the bottom-up layer order (`Models` precedes `Assumptions`), the pointwise predicates
`IsPiecewiseAffine` and `IsPositivelyHomogeneous` are stated directly with the exact Mathlib
definitions used by `Assumptions.Architecture`:

* `IsPiecewiseAffine f`: `∃ s : Finset (X →ᵃ[ℝ] O), ∀ x, ∃ a ∈ s, f x = a x` (finitely many
  affine pieces; `Assumptions.Architecture.PiecewiseAffine` also requires continuity, proved
  here for the zoo MLPs by `mlp_continuous`, `residualMlp_continuous` and
  `deepReluMlpHead_continuous`).
* `IsPositivelyHomogeneous f`: `∀ (c : ℝ) (x : X), 0 < c → f (c • x) = c • f x`.

Accordingly, `∀ θ, Continuous (model θ) ∧ IsPiecewiseAffine (model θ)` is definitionally equal
to `Assumptions.Architecture.PiecewiseAffine model`, and `∀ θ, IsPositivelyHomogeneous (model θ)` is
definitionally equal to `Assumptions.Architecture.PositivelyHomogeneous model`.

Main results:

* Closure of both properties under identity, composition, and pointwise addition.
* Every TorchLean linear layer over `ℝ` is an `AffineMap ℝ` (hence piecewise affine), and is
  positively homogeneous when its bias is zero.
* Pointwise ReLU over `ℝ` is piecewise affine (with at most `2^m` linear sign-mask pieces) and
  positively homogeneous of degree 1 on every tensor shape.
* Two-layer ReLU MLPs (`Zoo.mlp` / `Torch.MLP`), residual ReLU MLPs (`Zoo.residualMlp`), ReLU
  autoencoders (`Zoo.autoencoder d h .relu`), and arbitrary-depth `L`-layer ReLU MLPs
  (`deepReluMlp`, `deepReluMlpHead`) are all piecewise affine in their input.
* With explicit zero-bias hypotheses, all of these bias-free ReLU architectures are positively
  homogeneous of degree 1 in their input, and positively homogeneous of degree `2` (two-layer),
  `L` (`L`-layer stack), or `L + 1` (`L`-layer stack with linear head) in their weight matrices. -/

noncomputable section

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Grammar.Properties

open Arch Zoo Ops

/-! ## Pointwise predicates and closure laws -/

/-- A function is piecewise affine with finitely many pieces if at every input it agrees with one
of finitely many `ℝ`-affine maps. Pointwise counterpart of
`Assumptions.Architecture.PiecewiseAffine`. -/
def IsPiecewiseAffine {X O : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup O] [Module ℝ O]
    (f : X → O) : Prop :=
  ∃ s : Finset (X →ᵃ[ℝ] O), ∀ x, ∃ a ∈ s, f x = a x

/-- A function is positively homogeneous of degree one if `f (c • x) = c • f x` for all `c > 0`.
Pointwise counterpart of `Assumptions.Architecture.PositivelyHomogeneous`. -/
def IsPositivelyHomogeneous {X O : Type*} [SMul ℝ X] [SMul ℝ O] (f : X → O) : Prop :=
  ∀ (c : ℝ) (x : X), 0 < c → f (c • x) = c • f x

/-- Pointwise sum of two `ℝ`-affine maps between `ℝ`-modules. -/
def affineMapAdd {X O : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup O] [Module ℝ O]
    (a b : X →ᵃ[ℝ] O) : X →ᵃ[ℝ] O where
  toFun x := a x + b x
  linear := a.linear + b.linear
  map_vadd' p v := by
    change a (v + p) + b (v + p) = (a.linear v + b.linear v) + (a p + b p)
    have ha := a.map_vadd p v
    have hb := b.map_vadd p v
    change a (v + p) = a.linear v + a p at ha
    change b (v + p) = b.linear v + b p at hb
    rw [ha, hb]
    abel

@[simp]
theorem affineMapAdd_apply {X O : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup O] [Module ℝ O] (a b : X →ᵃ[ℝ] O) (x : X) :
    affineMapAdd a b x = a x + b x := rfl

/-- Every `ℝ`-affine map is piecewise affine (with a single piece). -/
theorem isPiecewiseAffine_of_affineMap {X O : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup O] [Module ℝ O] (a : X →ᵃ[ℝ] O) : IsPiecewiseAffine a :=
  ⟨{a}, fun _ => ⟨a, Finset.mem_singleton_self a, rfl⟩⟩

/-- Every `ℝ`-linear map is piecewise affine. -/
theorem isPiecewiseAffine_of_linearMap {X O : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup O] [Module ℝ O] (l : X →ₗ[ℝ] O) : IsPiecewiseAffine l :=
  isPiecewiseAffine_of_affineMap l.toAffineMap

/-- The identity map is piecewise affine. -/
theorem isPiecewiseAffine_id {X : Type*} [AddCommGroup X] [Module ℝ X] :
    IsPiecewiseAffine (id : X → X) :=
  isPiecewiseAffine_of_affineMap (AffineMap.id ℝ X)

/-- Piecewise affinity is closed under function composition. -/
theorem isPiecewiseAffine_comp {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    {g : Y → Z} {f : X → Y} (hg : IsPiecewiseAffine g) (hf : IsPiecewiseAffine f) :
    IsPiecewiseAffine (g ∘ f) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨(t ×ˢ s).image (fun p => p.1.comp p.2), fun x => ?_⟩
  obtain ⟨a, ha, hfx⟩ := hs x
  obtain ⟨b, hb, hgfx⟩ := ht (f x)
  refine ⟨b.comp a, Finset.mem_image.2 ⟨(b, a), Finset.mem_product.2 ⟨hb, ha⟩, rfl⟩, ?_⟩
  rw [Function.comp_apply, hgfx, hfx, AffineMap.comp_apply]

/-- Piecewise affinity is closed under pointwise addition (hence under residual connections). -/
theorem isPiecewiseAffine_add {X O : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup O] [Module ℝ O] {f g : X → O}
    (hf : IsPiecewiseAffine f) (hg : IsPiecewiseAffine g) :
    IsPiecewiseAffine (fun x => f x + g x) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨(s ×ˢ t).image (fun p => affineMapAdd p.1 p.2), fun x => ?_⟩
  obtain ⟨a, ha, hfx⟩ := hs x
  obtain ⟨b, hb, hgx⟩ := ht x
  refine ⟨affineMapAdd a b, Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩, ?_⟩
  simp [hfx, hgx]

/-- The identity map is positively homogeneous of degree one. -/
theorem isPositivelyHomogeneous_id {X : Type*} [SMul ℝ X] :
    IsPositivelyHomogeneous (id : X → X) :=
  fun _ _ _ => rfl

/-- Every `ℝ`-linear map is positively homogeneous of degree one. -/
theorem isPositivelyHomogeneous_of_linearMap {X O : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid O] [Module ℝ O] (l : X →ₗ[ℝ] O) : IsPositivelyHomogeneous l :=
  fun c x _ => l.map_smul c x

/-- Positive homogeneity of degree one is closed under function composition. -/
theorem isPositivelyHomogeneous_comp {X Y Z : Type*} [SMul ℝ X] [SMul ℝ Y] [SMul ℝ Z]
    {g : Y → Z} {f : X → Y} (hg : IsPositivelyHomogeneous g) (hf : IsPositivelyHomogeneous f) :
    IsPositivelyHomogeneous (g ∘ f) := by
  intro c x hc
  simp only [Function.comp, hf c x hc, hg c (f x) hc]

/-- Positive homogeneity of degree one is closed under pointwise addition (hence under residual
connections). -/
theorem isPositivelyHomogeneous_add {X O : Type*} [SMul ℝ X] [AddCommMonoid O] [Module ℝ O]
    {f g : X → O} (hf : IsPositivelyHomogeneous f) (hg : IsPositivelyHomogeneous g) :
    IsPositivelyHomogeneous (fun x => f x + g x) := by
  intro c x hc
  dsimp only
  rw [hf c x hc, hg c x hc, smul_add]

/-! ## Primitives on `Tensor ℝ` -/

/-- Extensionality for 1D real tensors via `getScalar`. -/
private theorem tensor1d_ext {m : ℕ} {x y : Tensor ℝ [m]}
    (h : ∀ i : Fin m, getScalar x i = getScalar y i) : x = y := by
  apply Tensor.Internal.Rep.ext
  rintro ⟨i, ⟨⟩⟩
  have hi := h i
  simpa [Tensor.getScalar_eq_apply] using hi

/-- Coordinatewise value of `c • x` on a 1D real tensor. -/
private theorem getScalar_smul {m : ℕ} (c : ℝ) (x : Tensor ℝ [m]) (i : Fin m) :
    getScalar (c • x) i = c * getScalar x i := by
  rw [Tensor.getScalar_eq_apply, Tensor.getScalar_eq_apply]
  exact Tensor.Internal.Rep.smul_apply c x (i, PUnit.unit)

/-- Coordinatewise value of `x + y` on a 1D real tensor. -/
private theorem getScalar_add {m : ℕ} (x y : Tensor ℝ [m]) (i : Fin m) :
    getScalar (x + y) i = getScalar x i + getScalar y i := by
  rw [Tensor.getScalar_eq_apply, Tensor.getScalar_eq_apply, Tensor.getScalar_eq_apply]
  exact Tensor.Internal.Rep.hAdd_apply x y (i, PUnit.unit)

/-- Coordinatewise value of `c • W` on a 2D real tensor. -/
private theorem get2_smul {o d : ℕ} (c : ℝ) (W : Tensor ℝ [o, d]) (i : Fin o) (j : Fin d) :
    get2 (c • W) i j = c * get2 W i j := by
  rw [get2_eq_apply, get2_eq_apply]
  exact Tensor.Internal.Rep.smul_apply c W (i, j, PUnit.unit)

/-- Reading a coordinate from a 1D tensor constructed with `Tensor.dim` and `Tensor.scalar`. -/
private theorem getScalar_dim_scalar {m : ℕ} (g : Fin m → ℝ) (i : Fin m) :
    getScalar (Tensor.dim fun k => Tensor.scalar (g k)) i = g i := by
  change (get (Tensor.dim fun k => Tensor.scalar (g k)) i).item = g i
  rw [get_dim]
  rfl

/-- Matrix–vector multiplication `x ↦ W x` as an `ℝ`-linear map `Tensor ℝ [d] →ₗ[ℝ] Tensor ℝ [o]`. -/
def matVecMulLinearMap {d o : ℕ} (W : Tensor ℝ [o, d]) : Tensor ℝ [d] →ₗ[ℝ] Tensor ℝ [o] where
  toFun x := matVecMulSpec W x
  map_add' x y := by
    apply tensor1d_ext
    intro i
    refine Eq.trans ?_ (getScalar_add (matVecMulSpec W x) (matVecMulSpec W y) i).symm
    rw [Spec.getScalar_mat_vec_mul_spec, Spec.getScalar_mat_vec_mul_spec,
      Spec.getScalar_mat_vec_mul_spec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hxy : getScalar (x + y) j = getScalar x j + getScalar y j := getScalar_add x y j
    calc get2 W i j * getScalar (x + y) j
        = get2 W i j * (getScalar x j + getScalar y j) := congrArg (get2 W i j * ·) hxy
      _ = get2 W i j * getScalar x j + get2 W i j * getScalar y j := mul_add _ _ _
  map_smul' c x := by
    apply tensor1d_ext
    intro i
    rw [RingHom.id_apply, getScalar_smul, Spec.getScalar_mat_vec_mul_spec,
      Spec.getScalar_mat_vec_mul_spec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getScalar_smul]
    ring

@[simp]
theorem matVecMulLinearMap_apply {d o : ℕ} (W : Tensor ℝ [o, d]) (x : Tensor ℝ [d]) :
    matVecMulLinearMap W x = matVecMulSpec W x := rfl

/-- Scaling the weight matrix scales matrix–vector multiplication linearly. -/
theorem matVecMulSpec_smul_left {d o : ℕ} (c : ℝ) (W : Tensor ℝ [o, d]) (x : Tensor ℝ [d]) :
    matVecMulSpec (c • W) x = c • matVecMulSpec W x := by
  apply tensor1d_ext
  intro i
  rw [getScalar_smul, Spec.getScalar_mat_vec_mul_spec, Spec.getScalar_mat_vec_mul_spec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [get2_smul]
  ring

/-- A TorchLean linear layer `x ↦ W x + b` as an `ℝ`-affine map. -/
def linearAffineMap {d o : ℕ} (l : LinearSpec ℝ d o) : Tensor ℝ [d] →ᵃ[ℝ] Tensor ℝ [o] where
  toFun x := linearSpec l x
  linear := matVecMulLinearMap l.weights
  map_vadd' p v := by
    change addSpec (matVecMulSpec l.weights (v + p)) l.bias =
      matVecMulSpec l.weights v + addSpec (matVecMulSpec l.weights p) l.bias
    have hadd : matVecMulSpec l.weights (v + p) =
        matVecMulSpec l.weights v + matVecMulSpec l.weights p :=
      (matVecMulLinearMap l.weights).map_add v p
    rw [Tensor.addSpec_eq_add, Tensor.addSpec_eq_add, hadd]
    exact add_assoc _ _ _

@[simp]
theorem linearAffineMap_apply {d o : ℕ} (l : LinearSpec ℝ d o) (x : Tensor ℝ [d]) :
    linearAffineMap l x = linearSpec l x := rfl

/-- Every TorchLean linear layer over `ℝ` is piecewise affine (with a single affine piece). -/
theorem linearSpec_isPiecewiseAffine {d o : ℕ} (l : LinearSpec ℝ d o) :
    IsPiecewiseAffine (linearSpec l) :=
  isPiecewiseAffine_of_affineMap (linearAffineMap l)

/-- A bias-free TorchLean linear layer (`l.bias = 0`) is `ℝ`-linear, hence positively homogeneous
of degree one in its input. -/
theorem linearSpec_isPositivelyHomogeneous {d o : ℕ} (l : LinearSpec ℝ d o) (hb : l.bias = 0) :
    IsPositivelyHomogeneous (linearSpec l) := by
  intro c x _
  simp only [linearSpec, Tensor.addSpec_eq_add, hb, add_zero]
  exact (matVecMulLinearMap l.weights).map_smul c x

/-- Scaling the weight matrix of a bias-free linear layer scales its output linearly. -/
theorem linearSpec_smul_weights {d o : ℕ} (l : LinearSpec ℝ d o) (hb : l.bias = 0)
    (c : ℝ) (x : Tensor ℝ [d]) :
    linearSpec ⟨c • l.weights, 0⟩ x = c • linearSpec l x := by
  simp only [linearSpec, Tensor.addSpec_eq_add, hb, add_zero]
  exact matVecMulSpec_smul_left c l.weights x

/-- Coordinatewise diagonal sign-mask linear map on `Tensor ℝ [m]`, retaining coordinates where
`σ i = true` and zeroing coordinates where `σ i = false`. -/
def maskLinearMap {m : ℕ} (σ : Fin m → Bool) : Tensor ℝ [m] →ₗ[ℝ] Tensor ℝ [m] where
  toFun x := Tensor.dim fun i => Tensor.scalar (if σ i then getScalar x i else 0)
  map_add' x y := by
    apply tensor1d_ext
    intro i
    refine Eq.trans ?_ (getScalar_add
      (Tensor.dim fun k => Tensor.scalar (if σ k then getScalar x k else 0))
      (Tensor.dim fun k => Tensor.scalar (if σ k then getScalar y k else 0)) i).symm
    rw [getScalar_dim_scalar, getScalar_dim_scalar, getScalar_dim_scalar]
    cases σ i with
    | false => simp
    | true => exact getScalar_add x y i
  map_smul' c x := by
    apply tensor1d_ext
    intro i
    rw [RingHom.id_apply, getScalar_smul, getScalar_dim_scalar, getScalar_dim_scalar,
      getScalar_smul]
    cases σ i <;> simp

/-- Pointwise ReLU on `Tensor ℝ [m]` is piecewise affine (every input matches one of the `2^m`
diagonal sign-mask linear maps). -/
theorem reluSpec_isPiecewiseAffine {m : ℕ} :
    IsPiecewiseAffine (Activation.reluSpec : Tensor ℝ [m] → Tensor ℝ [m]) := by
  classical
  refine ⟨Finset.univ.image (fun σ : Fin m → Bool => (maskLinearMap σ).toAffineMap), fun x => ?_⟩
  let σ : Fin m → Bool := fun i => decide (0 ≤ getScalar x i)
  refine ⟨(maskLinearMap σ).toAffineMap,
    Finset.mem_image.2 ⟨σ, Finset.mem_univ σ, rfl⟩, ?_⟩
  apply tensor1d_ext
  intro i
  have hrelu : getScalar (Activation.reluSpec x) i = max (getScalar x i) 0 := by
    simp [Activation.reluSpec, Tensor.getScalar_eq_apply, Tensor.map,
      Activation.Math.reluSpec_eq_max]
  have hmask : getScalar ((maskLinearMap σ).toAffineMap x) i =
      if σ i then getScalar x i else 0 :=
    getScalar_dim_scalar (fun k => if σ k then getScalar x k else 0) i
  rw [hrelu, hmask]
  by_cases hx : 0 ≤ getScalar x i
  · simp [σ, hx]
  · have hle : getScalar x i ≤ 0 := le_of_not_ge hx
    simp [σ, hx, max_eq_right hle]

/-- Pointwise ReLU on any real tensor shape `s` is positively homogeneous of degree one. -/
theorem reluSpec_isPositivelyHomogeneous {s : Shape} :
    IsPositivelyHomogeneous (Activation.reluSpec : Tensor ℝ s → Tensor ℝ s) := by
  intro c x hc
  apply Tensor.Internal.Rep.ext
  intro i
  have hL : (Activation.reluSpec (c • x)) i = max (c * x i) 0 := by
    change (Tensor.Internal.Rep.map Activation.Math.reluSpec (c • x)) i = _
    rw [Tensor.Internal.Rep.map_apply, Tensor.Internal.Rep.smul_apply, smul_eq_mul,
      Activation.Math.reluSpec_eq_max]
  have hR : (c • Activation.reluSpec x) i = c * max (x i) 0 := by
    rw [Tensor.Internal.Rep.smul_apply, smul_eq_mul]
    change c * (Tensor.Internal.Rep.map Activation.Math.reluSpec x) i = _
    rw [Tensor.Internal.Rep.map_apply, Activation.Math.reluSpec_eq_max]
  change (Activation.reluSpec (c • x)) i = (c • Activation.reluSpec x) i
  rw [hL, hR]
  by_cases hx : 0 ≤ x i
  · have hcx : 0 ≤ c * x i := mul_nonneg (le_of_lt hc) hx
    rw [max_eq_left hcx, max_eq_left hx]
  · have hle : x i ≤ 0 := le_of_not_ge hx
    have hcx : c * x i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hle
    rw [max_eq_right hcx, max_eq_right hle, mul_zero]

/-! ## Two-layer ReLU MLP, residual ReLU MLP, and ReLU autoencoder -/

/-- A TorchLean two-layer ReLU MLP is piecewise affine in its input. -/
theorem torchMlp_isPiecewiseAffine {d m o : ℕ} (net : Torch.MLP d m o) :
    IsPiecewiseAffine net.forward := by
  change IsPiecewiseAffine (linearSpec net.second ∘ Activation.reluSpec ∘ linearSpec net.first)
  exact isPiecewiseAffine_comp (linearSpec_isPiecewiseAffine net.second)
    (isPiecewiseAffine_comp reluSpec_isPiecewiseAffine (linearSpec_isPiecewiseAffine net.first))

/-- The grammar's two-layer ReLU MLP term is piecewise affine for every parameter pack over `ℝ`. -/
theorem mlp_isPiecewiseAffine {d m o : ℕ} (p : TensorPack ℝ (Models.mlpParams d m o)) :
    IsPiecewiseAffine ((Zoo.mlp d m o).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.mlp d m o).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m o).forward := rfl
    rw [heq]
    exact torchMlp_isPiecewiseAffine ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩

/-- A TorchLean residual ReLU MLP `x ↦ x + MLP(x)` is piecewise affine in its input. -/
theorem torchResidualMlp_isPiecewiseAffine {d m : ℕ} (net : Torch.MLP d m d) :
    IsPiecewiseAffine net.residual :=
  isPiecewiseAffine_add isPiecewiseAffine_id (torchMlp_isPiecewiseAffine net)

/-- The grammar's residual ReLU MLP term is piecewise affine for every parameter pack over `ℝ`. -/
theorem residualMlp_isPiecewiseAffine {d m : ℕ} (p : TensorPack ℝ (Models.mlpParams d m d)) :
    IsPiecewiseAffine ((Zoo.residualMlp d m).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.residualMlp d m).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m d).residual :=
      funext (residualMlp_torch_eq ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩)
    rw [heq]
    exact torchResidualMlp_isPiecewiseAffine ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩

/-- The grammar's ReLU autoencoder term is piecewise affine for every parameter pack over `ℝ`. -/
theorem autoencoder_relu_isPiecewiseAffine {d h : ℕ} (p : TensorPack ℝ (autoencoderParams d h)) :
    IsPiecewiseAffine ((Zoo.autoencoder d h .relu).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.autoencoder d h .relu).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d h d).forward := rfl
    rw [heq]
    exact torchMlp_isPiecewiseAffine ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩

/-- A bias-free TorchLean two-layer ReLU MLP (`first.bias = 0`, `second.bias = 0`) is positively
homogeneous of degree one in its input. -/
theorem torchMlp_isPositivelyHomogeneous {d m o : ℕ} (net : Torch.MLP d m o)
    (hb₁ : net.first.bias = 0) (hb₂ : net.second.bias = 0) :
    IsPositivelyHomogeneous net.forward := by
  change IsPositivelyHomogeneous
    (linearSpec net.second ∘ Activation.reluSpec ∘ linearSpec net.first)
  exact isPositivelyHomogeneous_comp (linearSpec_isPositivelyHomogeneous net.second hb₂)
    (isPositivelyHomogeneous_comp reluSpec_isPositivelyHomogeneous
      (linearSpec_isPositivelyHomogeneous net.first hb₁))

/-- A bias-free TorchLean two-layer ReLU MLP is positively homogeneous of degree 2 in its weight
matrices: scaling both `first.weights` and `second.weights` by `c > 0` scales the output by `c ^ 2`. -/
theorem torchMlp_paramHomogeneous {d m o : ℕ} (net : Torch.MLP d m o)
    (hb₁ : net.first.bias = 0) (hb₂ : net.second.bias = 0)
    (c : ℝ) (hc : 0 < c) (x : Tensor ℝ [d]) :
    (⟨⟨c • net.first.weights, 0⟩, ⟨c • net.second.weights, 0⟩⟩ : Torch.MLP d m o).forward x =
      (c ^ 2) • net.forward x := by
  simp only [Torch.MLP.forward]
  rw [linearSpec_smul_weights net.first hb₁ c x,
    reluSpec_isPositivelyHomogeneous c _ hc,
    linearSpec_smul_weights net.second hb₂ c _,
    linearSpec_isPositivelyHomogeneous net.second hb₂ c _ hc,
    smul_smul, sq]

/-- The grammar's two-layer ReLU MLP term is positively homogeneous of degree one in its input
when both biases vanish. -/
theorem mlp_isPositivelyHomogeneous {d m o : ℕ}
    (w₁ : Tensor ℝ [m, d]) (b₁ : Tensor ℝ [m]) (w₂ : Tensor ℝ [o, m]) (b₂ : Tensor ℝ [o])
    (hb₁ : b₁ = 0) (hb₂ : b₂ = 0) :
    IsPositivelyHomogeneous
      ((Zoo.mlp d m o).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) :=
  torchMlp_isPositivelyHomogeneous ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ hb₁ hb₂

/-- A bias-free TorchLean residual ReLU MLP (`first.bias = 0`, `second.bias = 0`) is positively
homogeneous of degree one in its input. -/
theorem torchResidualMlp_isPositivelyHomogeneous {d m : ℕ} (net : Torch.MLP d m d)
    (hb₁ : net.first.bias = 0) (hb₂ : net.second.bias = 0) :
    IsPositivelyHomogeneous net.residual :=
  isPositivelyHomogeneous_add isPositivelyHomogeneous_id
    (torchMlp_isPositivelyHomogeneous net hb₁ hb₂)

/-- The grammar's residual ReLU MLP term is positively homogeneous of degree one in its input when
both biases vanish. -/
theorem residualMlp_isPositivelyHomogeneous {d m : ℕ}
    (w₁ : Tensor ℝ [m, d]) (b₁ : Tensor ℝ [m]) (w₂ : Tensor ℝ [d, m]) (b₂ : Tensor ℝ [d])
    (hb₁ : b₁ = 0) (hb₂ : b₂ = 0) :
    IsPositivelyHomogeneous
      ((Zoo.residualMlp d m).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) := by
  have heq : (Zoo.residualMlp d m).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
      (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m d).residual :=
    funext (residualMlp_torch_eq ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩)
  rw [heq]
  exact torchResidualMlp_isPositivelyHomogeneous ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ hb₁ hb₂

/-- The grammar's ReLU autoencoder term is positively homogeneous of degree one in its input when
both biases vanish. -/
theorem autoencoder_relu_isPositivelyHomogeneous {d h : ℕ}
    (w₁ : Tensor ℝ [h, d]) (b₁ : Tensor ℝ [h]) (w₂ : Tensor ℝ [d, h]) (b₂ : Tensor ℝ [d])
    (hb₁ : b₁ = 0) (hb₂ : b₂ = 0) :
    IsPositivelyHomogeneous
      ((Zoo.autoencoder d h .relu).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) :=
  torchMlp_isPositivelyHomogeneous ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ hb₁ hb₂

/-! ## Arbitrary-depth `L`-layer ReLU MLP (`Arch.stack`) -/

/-- Reassembling a split `TensorPack` recovers the original pack. -/
private theorem pack_append_split {α : Type} [TorchLean.Storage α] :
    ∀ {s₁ s₂ : List Shape} (p : TensorPack α (s₁ ++ s₂)),
      (TensorPack.split (ss₁ := s₁) p).1.append (TensorPack.split (ss₁ := s₁) p).2 = p
  | [], _, _ => rfl
  | _ :: s₁, s₂, .cons x xs => by
    change TensorPack.cons x
      ((TensorPack.split (ss₁ := s₁) xs).1.append (TensorPack.split (ss₁ := s₁) xs).2) =
      TensorPack.cons x xs
    rw [pack_append_split xs]

/-- One hidden ReLU layer `Linear d d → ReLU` as a grammar term (GraphSpec linear primitive and
TorchLean ReLU). -/
def reluLayer (d : ℕ) : Arch [[d, d], [d]] [[d]] [[d]] :=
  post (linear d d) (act .relu [d])

/-- Parameter pack of one `LinearSpec ℝ d o` layer. -/
def linearPack {d o : ℕ} (l : LinearSpec ℝ d o) : TensorPack ℝ [[o, d], [o]] :=
  .cons l.weights (.cons l.bias .nil)

/-- Evaluation of one `reluLayer` is `reluSpec ∘ linearSpec`. -/
theorem reluLayer_apply {d : ℕ} (l : LinearSpec ℝ d d) (x : Tensor ℝ [d]) :
    (reluLayer d).apply (linearPack l) x = Activation.reluSpec (linearSpec l x) := rfl

/-- `L` stacked ReLU layers of width `d`. -/
def deepReluMlp (L d : ℕ) : Arch (repPs [[d, d], [d]] L) [[d]] [[d]] :=
  stack (reluLayer d) L

/-- `L` stacked ReLU layers of width `d` followed by a linear readout `d → o` (depth `L + 1`). -/
def deepReluMlpHead (L d o : ℕ) :
    Arch (repPs [[d, d], [d]] L ++ [[o, d], [o]]) [[d]] [[o]] :=
  seq (deepReluMlp L d) (linear d o)

/-- Every `L`-layer ReLU MLP stack is piecewise affine in its input (for any weights and biases). -/
theorem deepReluMlp_isPiecewiseAffine (L d : ℕ)
    (p : TensorPack ℝ (repPs [[d, d], [d]] L)) :
    IsPiecewiseAffine ((deepReluMlp L d).apply p) := by
  induction L with
  | zero =>
    exact isPiecewiseAffine_id
  | succ k ih =>
    have hsplit : p = (TensorPack.split (ss₁ := [[d, d], [d]]) p).1.append
        (TensorPack.split (ss₁ := [[d, d], [d]]) p).2 :=
      (pack_append_split p).symm
    generalize (TensorPack.split (ss₁ := [[d, d], [d]]) p).1 = p₁ at hsplit
    generalize (TensorPack.split (ss₁ := [[d, d], [d]]) p).2 = p₂ at hsplit
    rw [hsplit]
    have hfun : (deepReluMlp (k + 1) d).apply (p₁.append p₂) =
        (deepReluMlp k d).apply p₂ ∘ (reluLayer d).apply p₁ := by
      funext x
      exact apply_seq_append (reluLayer d) (deepReluMlp k d) p₁ p₂ x
    rw [hfun]
    refine isPiecewiseAffine_comp (ih p₂) ?_
    match p₁ with
    | .cons w (.cons b .nil) =>
      change IsPiecewiseAffine (Activation.reluSpec ∘ linearSpec ⟨w, b⟩)
      exact isPiecewiseAffine_comp reluSpec_isPiecewiseAffine
        (linearSpec_isPiecewiseAffine ⟨w, b⟩)

/-- Every `L`-layer ReLU MLP with a linear readout head is piecewise affine in its input. -/
theorem deepReluMlpHead_isPiecewiseAffine (L d o : ℕ)
    (p : TensorPack ℝ (repPs [[d, d], [d]] L ++ [[o, d], [o]])) :
    IsPiecewiseAffine ((deepReluMlpHead L d o).apply p) := by
  have hsplit : p = (TensorPack.split (ss₁ := repPs [[d, d], [d]] L) p).1.append
      (TensorPack.split (ss₁ := repPs [[d, d], [d]] L) p).2 :=
    (pack_append_split p).symm
  generalize (TensorPack.split (ss₁ := repPs [[d, d], [d]] L) p).1 = p₁ at hsplit
  generalize (TensorPack.split (ss₁ := repPs [[d, d], [d]] L) p).2 = p₂ at hsplit
  rw [hsplit]
  have hfun : (deepReluMlpHead L d o).apply (p₁.append p₂) =
      (linear d o).apply p₂ ∘ (deepReluMlp L d).apply p₁ := by
    funext x
    exact apply_seq_append (deepReluMlp L d) (linear d o) p₁ p₂ x
  rw [hfun]
  refine isPiecewiseAffine_comp ?_ (deepReluMlp_isPiecewiseAffine L d p₁)
  match p₂ with
  | .cons w (.cons b .nil) =>
    exact linearSpec_isPiecewiseAffine ⟨w, b⟩

/-- An `L`-layer bias-free ReLU MLP stack (`∀ i, (layers i).bias = 0`) is positively homogeneous
of degree one in its input. -/
theorem deepReluMlp_isPositivelyHomogeneous (L d : ℕ)
    (layers : Fin L → LinearSpec ℝ d d) (hb : ∀ i : Fin L, (layers i).bias = 0) :
    IsPositivelyHomogeneous
      ((deepReluMlp L d).apply (stackPack fun i => linearPack (layers i))) := by
  induction L with
  | zero => exact isPositivelyHomogeneous_id
  | succ k ih =>
    have hfun : (deepReluMlp (k + 1) d).apply (stackPack fun i => linearPack (layers i)) =
        (deepReluMlp k d).apply (stackPack fun i => linearPack (layers i.succ)) ∘
          (reluLayer d).apply (linearPack (layers 0)) := by
      funext x
      exact apply_seq_append (reluLayer d) (deepReluMlp k d)
        (linearPack (layers 0)) (stackPack fun i => linearPack (layers i.succ)) x
    rw [hfun]
    refine isPositivelyHomogeneous_comp (ih (fun i => layers i.succ) (fun i => hb i.succ)) ?_
    change IsPositivelyHomogeneous (Activation.reluSpec ∘ linearSpec (layers 0))
    exact isPositivelyHomogeneous_comp reluSpec_isPositivelyHomogeneous
      (linearSpec_isPositivelyHomogeneous (layers 0) (hb 0))

/-- An `L`-layer bias-free ReLU MLP stack (`∀ i, (layers i).bias = 0`) is positively homogeneous
of degree `L` in its weight matrices: scaling every layer's weights by `c > 0` scales the output
by `c ^ L`. -/
theorem deepReluMlp_paramHomogeneous (L d : ℕ)
    (layers : Fin L → LinearSpec ℝ d d) (hb : ∀ i : Fin L, (layers i).bias = 0)
    (c : ℝ) (hc : 0 < c) (x : Tensor ℝ [d]) :
    (deepReluMlp L d).apply
        (stackPack fun i => linearPack ⟨c • (layers i).weights, 0⟩) x =
      (c ^ L) • (deepReluMlp L d).apply (stackPack fun i => linearPack (layers i)) x := by
  induction L generalizing x with
  | zero =>
    simp [deepReluMlp, stackPack, apply]
  | succ k ih =>
    have hstepL : (deepReluMlp (k + 1) d).apply
        (stackPack fun i => linearPack ⟨c • (layers i).weights, 0⟩) x =
        (deepReluMlp k d).apply
          (stackPack fun i => linearPack ⟨c • (layers i.succ).weights, 0⟩)
          (Activation.reluSpec (linearSpec ⟨c • (layers 0).weights, 0⟩ x)) :=
      apply_seq_append (reluLayer d) (deepReluMlp k d)
        (linearPack ⟨c • (layers 0).weights, 0⟩)
        (stackPack fun i => linearPack ⟨c • (layers i.succ).weights, 0⟩) x
    have hstepR : (deepReluMlp (k + 1) d).apply
        (stackPack fun i => linearPack (layers i)) x =
        (deepReluMlp k d).apply (stackPack fun i => linearPack (layers i.succ))
          (Activation.reluSpec (linearSpec (layers 0) x)) :=
      apply_seq_append (reluLayer d) (deepReluMlp k d)
        (linearPack (layers 0)) (stackPack fun i => linearPack (layers i.succ)) x
    rw [hstepL, hstepR, linearSpec_smul_weights (layers 0) (hb 0) c x,
      reluSpec_isPositivelyHomogeneous c _ hc,
      ih (fun i => layers i.succ) (fun i => hb i.succ) _,
      deepReluMlp_isPositivelyHomogeneous k d (fun i => layers i.succ) (fun i => hb i.succ) c _ hc,
      smul_smul, pow_succ]

/-- An `L`-layer bias-free ReLU MLP with a bias-free linear readout head is positively homogeneous
of degree one in its input. -/
theorem deepReluMlpHead_isPositivelyHomogeneous (L d o : ℕ)
    (layers : Fin L → LinearSpec ℝ d d) (head : LinearSpec ℝ d o)
    (hb : ∀ i : Fin L, (layers i).bias = 0) (hbHead : head.bias = 0) :
    IsPositivelyHomogeneous
      ((deepReluMlpHead L d o).apply
        ((stackPack fun i => linearPack (layers i)).append (linearPack head))) := by
  have hfun : (deepReluMlpHead L d o).apply
      ((stackPack fun i => linearPack (layers i)).append (linearPack head)) =
      linearSpec head ∘ (deepReluMlp L d).apply (stackPack fun i => linearPack (layers i)) := by
    funext x
    exact apply_seq_append (deepReluMlp L d) (linear d o)
      (stackPack fun i => linearPack (layers i)) (linearPack head) x
  rw [hfun]
  exact isPositivelyHomogeneous_comp (linearSpec_isPositivelyHomogeneous head hbHead)
    (deepReluMlp_isPositivelyHomogeneous L d layers hb)

/-- An `L`-layer bias-free ReLU MLP with a bias-free linear readout head is positively homogeneous
of degree `L + 1` in its weight matrices: scaling all `L + 1` weight matrices by `c > 0` scales the
output by `c ^ (L + 1)`. -/
theorem deepReluMlpHead_paramHomogeneous (L d o : ℕ)
    (layers : Fin L → LinearSpec ℝ d d) (head : LinearSpec ℝ d o)
    (hb : ∀ i : Fin L, (layers i).bias = 0) (hbHead : head.bias = 0)
    (c : ℝ) (hc : 0 < c) (x : Tensor ℝ [d]) :
    (deepReluMlpHead L d o).apply
        ((stackPack fun i => linearPack ⟨c • (layers i).weights, 0⟩).append
          (linearPack ⟨c • head.weights, 0⟩)) x =
      (c ^ (L + 1)) • (deepReluMlpHead L d o).apply
        ((stackPack fun i => linearPack (layers i)).append (linearPack head)) x := by
  rw [deepReluMlpHead,
    apply_seq_append (deepReluMlp L d) (linear d o)
      (stackPack fun i => linearPack ⟨c • (layers i).weights, 0⟩)
      (linearPack ⟨c • head.weights, 0⟩) x,
    apply_seq_append (deepReluMlp L d) (linear d o)
      (stackPack fun i => linearPack (layers i)) (linearPack head) x]
  change linearSpec ⟨c • head.weights, 0⟩
      ((deepReluMlp L d).apply (stackPack fun i => linearPack ⟨c • (layers i).weights, 0⟩) x) =
    (c ^ (L + 1)) • linearSpec head
      ((deepReluMlp L d).apply (stackPack fun i => linearPack (layers i)) x)
  rw [deepReluMlp_paramHomogeneous L d layers hb c hc x,
    linearSpec_smul_weights head hbHead c _,
    linearSpec_isPositivelyHomogeneous head hbHead (c ^ L) _ (pow_pos hc L),
    smul_smul, pow_succ']

/-! ## Continuity -/

/-- The grammar's two-layer ReLU MLP is continuous in its input, for every parameter pack. -/
theorem mlp_continuous {d m o : ℕ} (p : TensorPack ℝ (Models.mlpParams d m o)) :
    Continuous ((Zoo.mlp d m o).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.mlp d m o).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m o).forward := rfl
    rw [heq]
    exact (Torch.MLP.lipschitz _).continuous

/-- The grammar's residual ReLU MLP is continuous in its input, for every parameter pack. -/
theorem residualMlp_continuous {d m : ℕ} (p : TensorPack ℝ (Models.mlpParams d m d)) :
    Continuous ((Zoo.residualMlp d m).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.residualMlp d m).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m d).residual :=
      funext (residualMlp_torch_eq ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩)
    rw [heq]
    exact (Torch.MLP.residual_lipschitz _).continuous

/-- Every `L`-layer ReLU MLP stack is continuous in its input. -/
theorem deepReluMlp_continuous (L d : ℕ) (p : TensorPack ℝ (repPs [[d, d], [d]] L)) :
    Continuous ((deepReluMlp L d).apply p) := by
  induction L with
  | zero => exact continuous_id
  | succ k ih =>
    have hsplit : p = (TensorPack.split (ss₁ := [[d, d], [d]]) p).1.append
        (TensorPack.split (ss₁ := [[d, d], [d]]) p).2 :=
      (pack_append_split p).symm
    generalize (TensorPack.split (ss₁ := [[d, d], [d]]) p).1 = p₁ at hsplit
    generalize (TensorPack.split (ss₁ := [[d, d], [d]]) p).2 = p₂ at hsplit
    rw [hsplit]
    have hfun : (deepReluMlp (k + 1) d).apply (p₁.append p₂) =
        (deepReluMlp k d).apply p₂ ∘ (reluLayer d).apply p₁ := by
      funext x
      exact apply_seq_append (reluLayer d) (deepReluMlp k d) p₁ p₂ x
    rw [hfun]
    refine (ih p₂).comp ?_
    match p₁ with
    | .cons w (.cons b .nil) =>
      change Continuous (Activation.reluSpec ∘ linearSpec ⟨w, b⟩)
      exact (Proofs.reluSpec_lipschitzWith.comp (Torch.affine_lipschitz ⟨w, b⟩)).continuous

/-- Every `L`-layer ReLU MLP with a linear readout head is continuous in its input. -/
theorem deepReluMlpHead_continuous (L d o : ℕ)
    (p : TensorPack ℝ (repPs [[d, d], [d]] L ++ [[o, d], [o]])) :
    Continuous ((deepReluMlpHead L d o).apply p) := by
  have hsplit : p = (TensorPack.split (ss₁ := repPs [[d, d], [d]] L) p).1.append
      (TensorPack.split (ss₁ := repPs [[d, d], [d]] L) p).2 :=
    (pack_append_split p).symm
  generalize (TensorPack.split (ss₁ := repPs [[d, d], [d]] L) p).1 = p₁ at hsplit
  generalize (TensorPack.split (ss₁ := repPs [[d, d], [d]] L) p).2 = p₂ at hsplit
  rw [hsplit]
  have hfun : (deepReluMlpHead L d o).apply (p₁.append p₂) =
      (linear d o).apply p₂ ∘ (deepReluMlp L d).apply p₁ := by
    funext x
    exact apply_seq_append (deepReluMlp L d) (linear d o) p₁ p₂ x
  rw [hfun]
  refine Continuous.comp ?_ (deepReluMlp_continuous L d p₁)
  match p₂ with
  | .cons w (.cons b .nil) =>
    exact (Torch.affine_lipschitz ⟨w, b⟩).continuous

/-! ## Family-level corollaries matching `Assumptions.Architecture` -/

/-- Any model family parameterized as `Zoo.mlp d m o` satisfies
`Assumptions.Architecture.PiecewiseAffine` (continuous, finitely many affine pieces). -/
theorem grammarMlp_piecewiseAffine {Θ : Type*} {d m o : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : ∃ decode : Θ → TensorPack ℝ (Models.mlpParams d m o),
      ∀ θ, model θ = (Zoo.mlp d m o).apply (decode θ)) :
    ∀ θ, Continuous (model θ) ∧
      ∃ s : Finset (Tensor ℝ [d] →ᵃ[ℝ] Tensor ℝ [o]), ∀ x, ∃ a ∈ s, model θ x = a x := by
  obtain ⟨decode, hd⟩ := h
  intro θ
  rw [hd θ]
  exact ⟨mlp_continuous (decode θ), mlp_isPiecewiseAffine (decode θ)⟩

/-- Any model family parameterized as `Zoo.residualMlp d m` satisfies
`Assumptions.Architecture.PiecewiseAffine` (continuous, finitely many affine pieces). -/
theorem residualMlp_piecewiseAffine {Θ : Type*} {d m : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [d]}
    (h : ∃ decode : Θ → TensorPack ℝ (Models.mlpParams d m d),
      ∀ θ, model θ = (Zoo.residualMlp d m).apply (decode θ)) :
    ∀ θ, Continuous (model θ) ∧
      ∃ s : Finset (Tensor ℝ [d] →ᵃ[ℝ] Tensor ℝ [d]), ∀ x, ∃ a ∈ s, model θ x = a x := by
  obtain ⟨decode, hd⟩ := h
  intro θ
  rw [hd θ]
  exact ⟨residualMlp_continuous (decode θ), residualMlp_isPiecewiseAffine (decode θ)⟩

/-- Any model family parameterized as an `L`-layer ReLU MLP with linear readout satisfies
`Assumptions.Architecture.PiecewiseAffine` (continuous, finitely many affine pieces). -/
theorem deepReluMlpHead_piecewiseAffine {Θ : Type*} {L d o : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : ∃ decode : Θ → TensorPack ℝ (repPs [[d, d], [d]] L ++ [[o, d], [o]]),
      ∀ θ, model θ = (deepReluMlpHead L d o).apply (decode θ)) :
    ∀ θ, Continuous (model θ) ∧
      ∃ s : Finset (Tensor ℝ [d] →ᵃ[ℝ] Tensor ℝ [o]), ∀ x, ∃ a ∈ s, model θ x = a x := by
  obtain ⟨decode, hd⟩ := h
  intro θ
  rw [hd θ]
  exact ⟨deepReluMlpHead_continuous L d o (decode θ), deepReluMlpHead_isPiecewiseAffine L d o (decode θ)⟩

/-- Any bias-free two-layer ReLU MLP family satisfies
`Assumptions.Architecture.PositivelyHomogeneous`. -/
theorem grammarMlp_positivelyHomogeneous {Θ : Type*} {d m o : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (decode : Θ → Torch.MLP d m o)
    (hmodel : ∀ θ, model θ = (decode θ).forward)
    (hb₁ : ∀ θ, (decode θ).first.bias = 0)
    (hb₂ : ∀ θ, (decode θ).second.bias = 0) :
    ∀ θ (c : ℝ) x, 0 < c → model θ (c • x) = c • model θ x := by
  intro θ
  rw [hmodel θ]
  exact torchMlp_isPositivelyHomogeneous (decode θ) (hb₁ θ) (hb₂ θ)

/-- Any bias-free residual ReLU MLP family satisfies
`Assumptions.Architecture.PositivelyHomogeneous`. -/
theorem residualMlp_positivelyHomogeneous {Θ : Type*} {d m : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [d]}
    (decode : Θ → Torch.MLP d m d)
    (hmodel : ∀ θ, model θ = (decode θ).residual)
    (hb₁ : ∀ θ, (decode θ).first.bias = 0)
    (hb₂ : ∀ θ, (decode θ).second.bias = 0) :
    ∀ θ (c : ℝ) x, 0 < c → model θ (c • x) = c • model θ x := by
  intro θ
  rw [hmodel θ]
  exact torchResidualMlp_isPositivelyHomogeneous (decode θ) (hb₁ θ) (hb₂ θ)

/-- Any bias-free `L`-layer ReLU MLP family with a bias-free linear readout head satisfies
`Assumptions.Architecture.PositivelyHomogeneous`. -/
theorem deepReluMlpHead_positivelyHomogeneous {Θ : Type*} {L d o : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (decodeLayers : Θ → Fin L → LinearSpec ℝ d d)
    (decodeHead : Θ → LinearSpec ℝ d o)
    (hmodel : ∀ θ, model θ =
      (deepReluMlpHead L d o).apply
        ((stackPack fun i => linearPack (decodeLayers θ i)).append (linearPack (decodeHead θ))))
    (hb : ∀ θ (i : Fin L), (decodeLayers θ i).bias = 0)
    (hbHead : ∀ θ, (decodeHead θ).bias = 0) :
    ∀ θ (c : ℝ) x, 0 < c → model θ (c • x) = c • model θ x := by
  intro θ
  rw [hmodel θ]
  exact deepReluMlpHead_isPositivelyHomogeneous L d o (decodeLayers θ) (decodeHead θ)
    (hb θ) (hbHead θ)

end OpenTheory.Grammar.Properties
