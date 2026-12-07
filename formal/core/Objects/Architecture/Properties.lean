import Objects.Architecture.Feedforward
import Objects.Architecture.Components
import Objects.Architecture.Cut
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod

/-! # Analytic properties of architecture terms: piecewise affinity, homogeneity, and breakpoints

This module proves the model-layer analytic properties of `Objects.Architecture.Arch` over `ℝ`:

- `IsPiecewiseAffine` and `IsPositivelyHomogeneous` (closure laws, TorchLean primitives, two-layer
  MLPs, residual MLPs, autoencoders, arbitrary-depth `L`-layer ReLU MLPs, continuity, and
  parameter homogeneity).
- `IsAffineOn` and `HasBreakpoints` with exact closure lemmas (`affine`, `const`, `mono`, `smul`,
  `add`, `sub`, `finset_sum`, `relu_affine`, `relu_comp`, `comp`).
- Structural ReLU piece-count induction (`IsReLUArch`, `reluStageCount`,
  `reluArch_hasBreakpoints_card_le`, and corollaries for `Zoo.deepMlp`, `deepReluMlpHead`, and
  `Zoo.residualMlp`): every 1D-to-1D ReLU `Arch` of ReLU-stage depth `≤ L` and width `≤ W`
  (`1 ≤ W`) has at most `(W + 1) ^ L ≤ (2 * W) ^ L` affine pieces. -/

noncomputable section

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Objects.Architecture.Properties

open Arch Zoo Ops

/-! ## Pointwise predicates and closure laws -/

/-- A function is piecewise affine with finitely many pieces if at every input it agrees with one
of finitely many `ℝ`-affine maps. -/
def IsPiecewiseAffine {X O : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup O] [Module ℝ O]
    (f : X → O) : Prop :=
  ∃ s : Finset (X →ᵃ[ℝ] O), ∀ x, ∃ a ∈ s, f x = a x

/-- A function is positively homogeneous of degree one if `f (c • x) = c • f x` for all `c > 0`. -/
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

/-- Positive homogeneity of degree one is closed under pointwise addition. -/
theorem isPositivelyHomogeneous_add {X O : Type*} [SMul ℝ X] [AddCommMonoid O] [Module ℝ O]
    {f g : X → O} (hf : IsPositivelyHomogeneous f) (hg : IsPositivelyHomogeneous g) :
    IsPositivelyHomogeneous (fun x => f x + g x) := by
  intro c x hc
  dsimp only
  rw [hf c x hc, hg c x hc, smul_add]

/-! ## Primitives on `Tensor ℝ` -/

private theorem tensor1d_ext {m : ℕ} {x y : Tensor ℝ [m]}
    (h : ∀ i : Fin m, getScalar x i = getScalar y i) : x = y := by
  apply Tensor.Internal.Rep.ext
  rintro ⟨i, ⟨⟩⟩
  have hi := h i
  simpa [Tensor.getScalar_eq_apply] using hi

private theorem getScalar_smul {m : ℕ} (c : ℝ) (x : Tensor ℝ [m]) (i : Fin m) :
    getScalar (c • x) i = c * getScalar x i := by
  rw [Tensor.getScalar_eq_apply, Tensor.getScalar_eq_apply]
  exact Tensor.Internal.Rep.smul_apply c x (i, PUnit.unit)

private theorem getScalar_add {m : ℕ} (x y : Tensor ℝ [m]) (i : Fin m) :
    getScalar (x + y) i = getScalar x i + getScalar y i := by
  rw [Tensor.getScalar_eq_apply, Tensor.getScalar_eq_apply, Tensor.getScalar_eq_apply]
  exact Tensor.Internal.Rep.hAdd_apply x y (i, PUnit.unit)

private theorem get2_smul {o d : ℕ} (c : ℝ) (W : Tensor ℝ [o, d]) (i : Fin o) (j : Fin d) :
    get2 (c • W) i j = c * get2 W i j := by
  rw [get2_eq_apply, get2_eq_apply]
  exact Tensor.Internal.Rep.smul_apply c W (i, j, PUnit.unit)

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

/-- Every TorchLean linear layer over `ℝ` is piecewise affine. -/
theorem linearSpec_isPiecewiseAffine {d o : ℕ} (l : LinearSpec ℝ d o) :
    IsPiecewiseAffine (linearSpec l) :=
  isPiecewiseAffine_of_affineMap (linearAffineMap l)

/-- A bias-free TorchLean linear layer is positively homogeneous of degree one. -/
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

/-- Coordinatewise diagonal sign-mask linear map on `Tensor ℝ [m]`. -/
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

/-- Pointwise ReLU on `Tensor ℝ [m]` is piecewise affine (`≤ 2^m` pieces). -/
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

theorem torchMlp_isPiecewiseAffine {d m o : ℕ} (net : Torch.MLP d m o) :
    IsPiecewiseAffine net.forward := by
  change IsPiecewiseAffine (linearSpec net.second ∘ Activation.reluSpec ∘ linearSpec net.first)
  exact isPiecewiseAffine_comp (linearSpec_isPiecewiseAffine net.second)
    (isPiecewiseAffine_comp reluSpec_isPiecewiseAffine (linearSpec_isPiecewiseAffine net.first))

theorem mlp_isPiecewiseAffine {d m o : ℕ} (p : TensorPack ℝ (Models.mlpParams d m o)) :
    IsPiecewiseAffine ((Zoo.mlp d m o).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.mlp d m o).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m o).forward := rfl
    rw [heq]
    exact torchMlp_isPiecewiseAffine ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩

theorem torchResidualMlp_isPiecewiseAffine {d m : ℕ} (net : Torch.MLP d m d) :
    IsPiecewiseAffine net.residual :=
  isPiecewiseAffine_add isPiecewiseAffine_id (torchMlp_isPiecewiseAffine net)

theorem residualMlp_isPiecewiseAffine {d m : ℕ} (p : TensorPack ℝ (Models.mlpParams d m d)) :
    IsPiecewiseAffine ((Zoo.residualMlp d m).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.residualMlp d m).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m d).residual :=
      funext (residualMlp_torch_eq ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩)
    rw [heq]
    exact torchResidualMlp_isPiecewiseAffine ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩

theorem autoencoder_relu_isPiecewiseAffine {d h : ℕ} (p : TensorPack ℝ (autoencoderParams d h)) :
    IsPiecewiseAffine ((Zoo.autoencoder d h .relu).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.autoencoder d h .relu).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d h d).forward := rfl
    rw [heq]
    exact torchMlp_isPiecewiseAffine ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩

theorem torchMlp_isPositivelyHomogeneous {d m o : ℕ} (net : Torch.MLP d m o)
    (hb₁ : net.first.bias = 0) (hb₂ : net.second.bias = 0) :
    IsPositivelyHomogeneous net.forward := by
  change IsPositivelyHomogeneous
    (linearSpec net.second ∘ Activation.reluSpec ∘ linearSpec net.first)
  exact isPositivelyHomogeneous_comp (linearSpec_isPositivelyHomogeneous net.second hb₂)
    (isPositivelyHomogeneous_comp reluSpec_isPositivelyHomogeneous
      (linearSpec_isPositivelyHomogeneous net.first hb₁))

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

theorem mlp_isPositivelyHomogeneous {d m o : ℕ}
    (w₁ : Tensor ℝ [m, d]) (b₁ : Tensor ℝ [m]) (w₂ : Tensor ℝ [o, m]) (b₂ : Tensor ℝ [o])
    (hb₁ : b₁ = 0) (hb₂ : b₂ = 0) :
    IsPositivelyHomogeneous
      ((Zoo.mlp d m o).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) :=
  torchMlp_isPositivelyHomogeneous ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ hb₁ hb₂

theorem torchResidualMlp_isPositivelyHomogeneous {d m : ℕ} (net : Torch.MLP d m d)
    (hb₁ : net.first.bias = 0) (hb₂ : net.second.bias = 0) :
    IsPositivelyHomogeneous net.residual :=
  isPositivelyHomogeneous_add isPositivelyHomogeneous_id
    (torchMlp_isPositivelyHomogeneous net hb₁ hb₂)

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

theorem autoencoder_relu_isPositivelyHomogeneous {d h : ℕ}
    (w₁ : Tensor ℝ [h, d]) (b₁ : Tensor ℝ [h]) (w₂ : Tensor ℝ [d, h]) (b₂ : Tensor ℝ [d])
    (hb₁ : b₁ = 0) (hb₂ : b₂ = 0) :
    IsPositivelyHomogeneous
      ((Zoo.autoencoder d h .relu).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))))) :=
  torchMlp_isPositivelyHomogeneous ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ hb₁ hb₂

/-! ## Arbitrary-depth `L`-layer ReLU MLP (`Arch.stack`) -/

/-- One hidden ReLU layer `Linear d d → ReLU` as a grammar term. -/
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

theorem deepReluMlp_isPiecewiseAffine (L d : ℕ)
    (p : TensorPack ℝ (repPs [[d, d], [d]] L)) :
    IsPiecewiseAffine ((deepReluMlp L d).apply p) := by
  induction L with
  | zero => exact isPiecewiseAffine_id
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

theorem deepReluMlp_paramHomogeneous (L d : ℕ)
    (layers : Fin L → LinearSpec ℝ d d) (hb : ∀ i : Fin L, (layers i).bias = 0)
    (c : ℝ) (hc : 0 < c) (x : Tensor ℝ [d]) :
    (deepReluMlp L d).apply
        (stackPack fun i => linearPack ⟨c • (layers i).weights, 0⟩) x =
      (c ^ L) • (deepReluMlp L d).apply (stackPack fun i => linearPack (layers i)) x := by
  induction L generalizing x with
  | zero => simp [deepReluMlp, stackPack, apply]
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

theorem mlp_continuous {d m o : ℕ} (p : TensorPack ℝ (Models.mlpParams d m o)) :
    Continuous ((Zoo.mlp d m o).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.mlp d m o).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m o).forward := rfl
    rw [heq]
    exact (Torch.MLP.lipschitz _).continuous

theorem residualMlp_continuous {d m : ℕ} (p : TensorPack ℝ (Models.mlpParams d m d)) :
    Continuous ((Zoo.residualMlp d m).apply p) := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) =>
    have heq : (Zoo.residualMlp d m).apply (.cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil)))) =
        (⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩ : Torch.MLP d m d).residual :=
      funext (residualMlp_torch_eq ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩)
    rw [heq]
    exact (Torch.MLP.residual_lipschitz _).continuous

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

/-! ## Family-level corollaries matching `Assumptions.Learner.Architecture` -/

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

/-! ## Breakpoints, Affine Pieces, and Structural ReLU `Arch` Induction (`S2-GAP-3`) -/

/-- Real ReLU scalar function `x ↦ max x 0`. -/
def reluFun (x : ℝ) : ℝ := max x 0

/-- `g : ℝ → ℝ` agrees with a single affine function `x ↦ m * x + c` on `I`. -/
def IsAffineOn (g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ m c : ℝ, ∀ x ∈ I, g x = m * x + c

/-- `g : ℝ → ℝ` has breakpoint set `S : Finset ℝ`: on every closed interval `[a, b]` whose open
interior `(a, b)` is disjoint from `S`, `g` is affine. Thus `S` partitions `ℝ` into at most
`S.card + 1` affine pieces. -/
def HasBreakpoints (g : ℝ → ℝ) (S : Finset ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → (∀ s ∈ S, ¬(a < s ∧ s < b)) → IsAffineOn g (Set.Icc a b)

/-- Bucket index of `x : ℝ` relative to `S`: the number of breakpoints strictly below `x`. -/
def bpBucket (S : Finset ℝ) (x : ℝ) : ℕ :=
  (S.filter (· < x)).card

theorem bpBucket_le (S : Finset ℝ) (x : ℝ) : bpBucket S x ≤ S.card :=
  Finset.card_filter_le S (· < x)

theorem bpBucket_mono (S : Finset ℝ) : Monotone (bpBucket S) := by
  intro x y hxy
  unfold bpBucket
  refine Finset.card_le_card fun s hs => ?_
  simp only [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, lt_of_lt_of_le hs.2 hxy⟩

theorem no_bp_between_of_bpBucket_eq {S : Finset ℝ} {x y : ℝ} (hxy : x ≤ y)
    (heq : bpBucket S x = bpBucket S y) : ∀ s ∈ S, ¬(x ≤ s ∧ s < y) := by
  intro s hs ⟨hxs, hsy⟩
  have hsub : S.filter (· < x) ⊆ S.filter (· < y) := by
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, lt_of_lt_of_le ht.2 hxy⟩
  have hssub : S.filter (· < x) ⊂ S.filter (· < y) := by
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨s, Finset.mem_filter.mpr ⟨hs, hsy⟩, ?_⟩
    simp only [Finset.mem_filter, not_and, not_lt]
    intro _; exact hxs
  have hlt := Finset.card_lt_card hssub
  unfold bpBucket at heq
  omega

theorem hasBreakpoints_affine (slope intercept : ℝ) :
    HasBreakpoints (fun x => slope * x + intercept) ∅ :=
  fun _ _ _ _ => ⟨slope, intercept, fun _ _ => rfl⟩

theorem hasBreakpoints_const (c : ℝ) : HasBreakpoints (fun _ => c) ∅ :=
  fun _ _ _ _ => ⟨0, c, fun _ _ => by ring⟩

theorem hasBreakpoints_mono {g : ℝ → ℝ} {S T : Finset ℝ} (hST : S ⊆ T)
    (hg : HasBreakpoints g S) : HasBreakpoints g T :=
  fun a b hab hT => hg a b hab fun s hs => hT s (hST hs)

theorem hasBreakpoints_smul {g : ℝ → ℝ} {S : Finset ℝ} (α : ℝ)
    (hg : HasBreakpoints g S) : HasBreakpoints (fun x => α * g x) S := by
  intro a b hab hS
  obtain ⟨m, c, hmc⟩ := hg a b hab hS
  refine ⟨α * m, α * c, fun x hx => ?_⟩
  dsimp only
  rw [hmc x hx]
  ring

theorem hasBreakpoints_add {g₁ g₂ : ℝ → ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : HasBreakpoints g₁ S₁) (h₂ : HasBreakpoints g₂ S₂) :
    HasBreakpoints (fun x => g₁ x + g₂ x) (S₁ ∪ S₂) := by
  intro a b hab hU
  obtain ⟨m₁, c₁, hm₁⟩ := h₁ a b hab fun s hs => hU s (Finset.mem_union_left S₂ hs)
  obtain ⟨m₂, c₂, hm₂⟩ := h₂ a b hab fun s hs => hU s (Finset.mem_union_right S₁ hs)
  refine ⟨m₁ + m₂, c₁ + c₂, fun x hx => ?_⟩
  dsimp only
  rw [hm₁ x hx, hm₂ x hx]
  ring

theorem hasBreakpoints_sub {g₁ g₂ : ℝ → ℝ} {S₁ S₂ : Finset ℝ}
    (h₁ : HasBreakpoints g₁ S₁) (h₂ : HasBreakpoints g₂ S₂) :
    HasBreakpoints (fun x => g₁ x - g₂ x) (S₁ ∪ S₂) := by
  have h := hasBreakpoints_add h₁ (hasBreakpoints_smul (-1) h₂)
  simpa [sub_eq_add_neg] using h

theorem hasBreakpoints_finset_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ)
    (S : ι → Finset ℝ) (hf : ∀ i ∈ I, HasBreakpoints (f i) (S i)) :
    HasBreakpoints (fun x => ∑ i ∈ I, f i x) (I.biUnion S) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasBreakpoints_const 0
  | @insert a I ha ih =>
    have h1 := hf a (Finset.mem_insert_self a I)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x => ∑ i ∈ insert a I, f i x) = fun x => f a x + ∑ i ∈ I, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum, Finset.biUnion_insert]
    exact hasBreakpoints_add h1 h2

private theorem isAffineOn_bucket {p : ℝ → ℝ} {S : Finset ℝ} (hp : HasBreakpoints p S) (j : ℕ) :
    IsAffineOn p {x : ℝ | bpBucket S x = j} := by
  by_cases hpair : ∃ u v : ℝ, bpBucket S u = j ∧ bpBucket S v = j ∧ u < v
  · obtain ⟨u, v, hu, hv, huv⟩ := hpair
    have huv_no : ∀ s ∈ S, ¬(u < s ∧ s < v) := by
      intro s hs ⟨h1, h2⟩
      exact no_bp_between_of_bpBucket_eq (le_of_lt huv) (hu.trans hv.symm) s hs ⟨le_of_lt h1, h2⟩
    obtain ⟨m, c, hmc⟩ := hp u v (le_of_lt huv) huv_no
    refine ⟨m, c, fun z hz => ?_⟩
    let a : ℝ := min u z
    let b : ℝ := max v z
    have hab : a ≤ b := le_trans (min_le_left u z) (le_trans (le_of_lt huv) (le_max_left v z))
    have hz' : bpBucket S z = j := hz
    have ha_b : bpBucket S a = j := by
      rcases min_cases u z with ⟨h, _⟩ | ⟨h, _⟩
      · simp [a, h, hu]
      · simp [a, h, hz']
    have hb_b : bpBucket S b = j := by
      rcases max_cases v z with ⟨h, _⟩ | ⟨h, _⟩
      · simp [b, h, hv]
      · simp [b, h, hz']
    have hab_no : ∀ s ∈ S, ¬(a < s ∧ s < b) := by
      intro s hs ⟨h1, h2⟩
      exact no_bp_between_of_bpBucket_eq hab (ha_b.trans hb_b.symm) s hs ⟨le_of_lt h1, h2⟩
    obtain ⟨m', c', hmc'⟩ := hp a b hab hab_no
    have hu_mem : u ∈ Set.Icc a b := ⟨min_le_left u z, le_trans (le_of_lt huv) (le_max_left v z)⟩
    have hv_mem : v ∈ Set.Icc a b := ⟨le_trans (min_le_left u z) (le_of_lt huv), le_max_left v z⟩
    have hz_mem : z ∈ Set.Icc a b := ⟨min_le_right u z, le_max_right v z⟩
    have heq_u : m * u + c = m' * u + c' :=
      (hmc u ⟨le_rfl, le_of_lt huv⟩).symm.trans (hmc' u hu_mem)
    have heq_v : m * v + c = m' * v + c' :=
      (hmc v ⟨le_of_lt huv, le_rfl⟩).symm.trans (hmc' v hv_mem)
    have hm_eq : m' = m := by
      have hdiff : (m - m') * (v - u) = 0 := by linarith
      have hv_ne : v - u ≠ 0 := by linarith
      have := (mul_eq_zero.mp hdiff).resolve_right hv_ne
      linarith
    have hc_eq : c' = c := by rw [hm_eq] at heq_u; linarith
    rw [hmc' z hz_mem, hm_eq, hc_eq]
  · push Not at hpair
    by_cases hne : ∃ x₀ : ℝ, bpBucket S x₀ = j
    · obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨0, p x₀, fun z hz => ?_⟩
      have hzx : z = x₀ := by
        have h1 : x₀ ≤ z := hpair z x₀ hz hx₀
        have h2 : z ≤ x₀ := hpair x₀ z hx₀ hz
        linarith
      rw [hzx]; ring
    · push Not at hne
      exact ⟨0, 0, fun z hz => False.elim (hne z hz)⟩

/-- Applying `reluFun` to a function with `S.card` breakpoints adds at most `S.card + 1` new
breakpoints (at most one zero-crossing per affine piece). -/
theorem hasBreakpoints_relu_comp {p : ℝ → ℝ} {S : Finset ℝ} (hp : HasBreakpoints p S) :
    ∃ S' : Finset ℝ, S'.card ≤ S.card + 1 ∧ HasBreakpoints (fun x => reluFun (p x)) (S ∪ S') := by
  classical
  let coeff : Fin (S.card + 1) → ℝ × ℝ := fun j =>
    (Classical.choose (isAffineOn_bucket hp j.val),
     Classical.choose (Classical.choose_spec (isAffineOn_bucket hp j.val)))
  have hcoeff : ∀ (j : Fin (S.card + 1)) (x : ℝ), bpBucket S x = j.val →
      p x = (coeff j).1 * x + (coeff j).2 := fun j =>
    Classical.choose_spec (Classical.choose_spec (isAffineOn_bucket hp j.val))
  let S' : Finset ℝ := Finset.univ.image fun j : Fin (S.card + 1) => -(coeff j).2 / (coeff j).1
  refine ⟨S', ?_, ?_⟩
  · calc S'.card ≤ (Finset.univ : Finset (Fin (S.card + 1))).card := Finset.card_image_le
      _ = S.card + 1 := by simp
  · intro a b hab hU
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, reluFun (p a), fun x hx => ?_⟩
      have hxa : x = a := le_antisymm hx.2 hx.1
      rw [hxa]; ring
    · have hS_no : ∀ s ∈ S, ¬(a < s ∧ s < b) := fun s hs => hU s (Finset.mem_union_left S' hs)
      obtain ⟨m, c, hmc⟩ := hp a b (le_of_lt hlt) hS_no
      let u : ℝ := (2 * a + b) / 3
      let v : ℝ := (a + 2 * b) / 3
      have hau : a < u := by dsimp [u]; linarith
      have huv : u < v := by dsimp [u, v]; linarith
      have hvb : v < b := by dsimp [v]; linarith
      have hbu_eq : bpBucket S u = bpBucket S v := by
        unfold bpBucket
        congr 1
        ext s
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hs, hsu⟩ => ⟨hs, lt_trans hsu huv⟩, fun ⟨hs, hsv⟩ => ⟨hs, ?_⟩⟩
        by_contra hge
        push Not at hge
        exact hS_no s hs ⟨lt_of_lt_of_le hau hge, lt_trans hsv hvb⟩
      let j : Fin (S.card + 1) := ⟨bpBucket S u, Nat.lt_succ_of_le (bpBucket_le S u)⟩
      have hu_eq : m * u + c = (coeff j).1 * u + (coeff j).2 :=
        (hmc u ⟨le_of_lt hau, le_of_lt (lt_trans huv hvb)⟩).symm.trans (hcoeff j u rfl)
      have hv_eq : m * v + c = (coeff j).1 * v + (coeff j).2 :=
        (hmc v ⟨le_of_lt (lt_trans hau huv), le_of_lt hvb⟩).symm.trans (hcoeff j v hbu_eq.symm)
      have hm_eq : m = (coeff j).1 := by
        have hdiff : (m - (coeff j).1) * (v - u) = 0 := by linarith
        have hv_ne : v - u ≠ 0 := by linarith
        have := (mul_eq_zero.mp hdiff).resolve_right hv_ne
        linarith
      have hc_eq : c = (coeff j).2 := by rw [hm_eq] at hu_eq; linarith
      by_cases hm0 : (coeff j).1 = 0
      · refine ⟨0, reluFun (coeff j).2, fun x hx => ?_⟩
        dsimp only
        rw [hmc x hx, hm_eq, hc_eq, hm0]
        ring_nf
      · let r : ℝ := -(coeff j).2 / (coeff j).1
        have hr_mem : r ∈ S' := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hr_no : ¬(a < r ∧ r < b) := hU r (Finset.mem_union_right S hr_mem)
        have hcases : r ≤ a ∨ b ≤ r := by
          by_contra hcon; push Not at hcon; exact hr_no hcon
        have hmul_r : (coeff j).1 * r = -(coeff j).2 := by
          dsimp [r]; field_simp [hm0]
        rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
        · rcases hcases with hle | hge
          · refine ⟨0, 0, fun x hx => ?_⟩
            dsimp only
            rw [hmc x hx, hm_eq, hc_eq]
            have hle0 : (coeff j).1 * x + (coeff j).2 ≤ 0 := by
              have h1 := mul_le_mul_of_nonpos_left (le_trans hle hx.1) (le_of_lt hm_neg)
              linarith [hmul_r]
            simp [reluFun, max_eq_right hle0]
          · refine ⟨(coeff j).1, (coeff j).2, fun x hx => ?_⟩
            dsimp only
            rw [hmc x hx, hm_eq, hc_eq]
            have hge0 : 0 ≤ (coeff j).1 * x + (coeff j).2 := by
              have h1 := mul_le_mul_of_nonpos_left (le_trans hx.2 hge) (le_of_lt hm_neg)
              linarith [hmul_r]
            simp [reluFun, max_eq_left hge0]
        · rcases hcases with hle | hge
          · refine ⟨(coeff j).1, (coeff j).2, fun x hx => ?_⟩
            dsimp only
            rw [hmc x hx, hm_eq, hc_eq]
            have hge0 : 0 ≤ (coeff j).1 * x + (coeff j).2 := by
              have h1 := mul_le_mul_of_nonneg_left (le_trans hle hx.1) (le_of_lt hm_pos)
              linarith [hmul_r]
            simp [reluFun, max_eq_left hge0]
          · refine ⟨0, 0, fun x hx => ?_⟩
            dsimp only
            rw [hmc x hx, hm_eq, hc_eq]
            have hle0 : (coeff j).1 * x + (coeff j).2 ≤ 0 := by
              have h1 := mul_le_mul_of_nonneg_left (le_trans hx.2 hge) (le_of_lt hm_pos)
              linarith [hmul_r]
            simp [reluFun, max_eq_right hle0]

/-- Composition of two piecewise-affine 1D functions: `g ∘ f` has at most
`(S_f.card + 1) * (S_g.card + 1)` affine pieces. -/
theorem hasBreakpoints_comp {f g : ℝ → ℝ} {S_f S_g : Finset ℝ}
    (hg : HasBreakpoints g S_g) (hf : HasBreakpoints f S_f) :
    ∃ S' : Finset ℝ,
      S'.card ≤ (S_f.card + 1) * S_g.card ∧
      (S_f ∪ S').card + 1 ≤ (S_f.card + 1) * (S_g.card + 1) ∧
      HasBreakpoints (g ∘ f) (S_f ∪ S') := by
  classical
  let coeff : Fin (S_f.card + 1) → ℝ × ℝ := fun j =>
    (Classical.choose (isAffineOn_bucket hf j.val),
     Classical.choose (Classical.choose_spec (isAffineOn_bucket hf j.val)))
  have hcoeff : ∀ (j : Fin (S_f.card + 1)) (x : ℝ), bpBucket S_f x = j.val →
      f x = (coeff j).1 * x + (coeff j).2 := fun j =>
    Classical.choose_spec (Classical.choose_spec (isAffineOn_bucket hf j.val))
  let S' : Finset ℝ :=
    ((Finset.univ : Finset (Fin (S_f.card + 1))) ×ˢ S_g).image
      (fun jt => (jt.2 - (coeff jt.1).2) / (coeff jt.1).1)
  have hS'_card : S'.card ≤ (S_f.card + 1) * S_g.card := by
    calc S'.card
        ≤ ((Finset.univ : Finset (Fin (S_f.card + 1))) ×ˢ S_g).card := Finset.card_image_le
      _ = (S_f.card + 1) * S_g.card := by simp [Finset.card_product]
  have hU_card : (S_f ∪ S').card + 1 ≤ (S_f.card + 1) * (S_g.card + 1) := by
    calc (S_f ∪ S').card + 1
        ≤ S_f.card + S'.card + 1 := Nat.add_le_add_right (Finset.card_union_le S_f S') 1
      _ ≤ S_f.card + (S_f.card + 1) * S_g.card + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_left hS'_card _) 1
      _ = (S_f.card + 1) * (S_g.card + 1) := by ring
  refine ⟨S', hS'_card, hU_card, ?_⟩
  intro a b hab hU
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, g (f a), fun x hx => ?_⟩
    have hxa : x = a := le_antisymm hx.2 hx.1
    simp [hxa]
  · have hSf_no : ∀ s ∈ S_f, ¬(a < s ∧ s < b) := fun s hs => hU s (Finset.mem_union_left S' hs)
    obtain ⟨m, c, hmc⟩ := hf a b (le_of_lt hlt) hSf_no
    let u : ℝ := (2 * a + b) / 3
    let v : ℝ := (a + 2 * b) / 3
    have hau : a < u := by dsimp [u]; linarith
    have huv : u < v := by dsimp [u, v]; linarith
    have hvb : v < b := by dsimp [v]; linarith
    have hbu_eq : bpBucket S_f u = bpBucket S_f v := by
      unfold bpBucket
      congr 1
      ext s
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hs, hsu⟩ => ⟨hs, lt_trans hsu huv⟩, fun ⟨hs, hsv⟩ => ⟨hs, ?_⟩⟩
      by_contra hge
      push Not at hge
      exact hSf_no s hs ⟨lt_of_lt_of_le hau hge, lt_trans hsv hvb⟩
    let j : Fin (S_f.card + 1) := ⟨bpBucket S_f u, Nat.lt_succ_of_le (bpBucket_le S_f u)⟩
    have hu_eq : m * u + c = (coeff j).1 * u + (coeff j).2 :=
      (hmc u ⟨le_of_lt hau, le_of_lt (lt_trans huv hvb)⟩).symm.trans (hcoeff j u rfl)
    have hv_eq : m * v + c = (coeff j).1 * v + (coeff j).2 :=
      (hmc v ⟨le_of_lt (lt_trans hau huv), le_of_lt hvb⟩).symm.trans (hcoeff j v hbu_eq.symm)
    have hm_eq : m = (coeff j).1 := by
      have hdiff : (m - (coeff j).1) * (v - u) = 0 := by linarith
      have hv_ne : v - u ≠ 0 := by linarith
      have := (mul_eq_zero.mp hdiff).resolve_right hv_ne
      linarith
    have hc_eq : c = (coeff j).2 := by rw [hm_eq] at hu_eq; linarith
    by_cases hm0 : m = 0
    · refine ⟨0, g c, fun x hx => ?_⟩
      simp only [Function.comp_apply, hmc x hx, hm0, zero_mul, zero_add]
    · let y₁ : ℝ := min (m * a + c) (m * b + c)
      let y₂ : ℝ := max (m * a + c) (m * b + c)
      have hy12 : y₁ ≤ y₂ := min_le_max
      have hSg_no : ∀ t ∈ S_g, ¬(y₁ < t ∧ t < y₂) := by
        intro t ht ⟨ht1, ht2⟩
        let xt : ℝ := (t - c) / m
        have hxt_mem : xt ∈ S' := by
          refine Finset.mem_image.mpr ⟨(j, t), Finset.mem_product.mpr ⟨Finset.mem_univ j, ht⟩, ?_⟩
          simp [xt, hm_eq, hc_eq]
        have hxt_no : ¬(a < xt ∧ xt < b) := hU xt (Finset.mem_union_right S_f hxt_mem)
        have hmt : m * xt + c = t := by
          dsimp [xt]
          have : m * ((t - c) / m) = t - c := mul_div_cancel₀ (t - c) hm0
          linarith
        rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
        · have hba : m * b + c < m * a + c := by nlinarith
          have hy1 : y₁ = m * b + c := min_eq_right (le_of_lt hba)
          have hy2 : y₂ = m * a + c := max_eq_left (le_of_lt hba)
          rw [hy1] at ht1
          rw [hy2] at ht2
          exact hxt_no ⟨by nlinarith, by nlinarith⟩
        · have hab_m : m * a + c < m * b + c := by nlinarith
          have hy1 : y₁ = m * a + c := min_eq_left (le_of_lt hab_m)
          have hy2 : y₂ = m * b + c := max_eq_right (le_of_lt hab_m)
          rw [hy1] at ht1
          rw [hy2] at ht2
          exact hxt_no ⟨by nlinarith, by nlinarith⟩
      obtain ⟨m', c', hmc'⟩ := hg y₁ y₂ hy12 hSg_no
      refine ⟨m' * m, m' * c + c', fun x hx => ?_⟩
      have hfx_mem : f x ∈ Set.Icc y₁ y₂ := by
        rw [hmc x hx]
        rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
        · have hba : m * b + c ≤ m * a + c := by nlinarith
          refine ⟨?_, ?_⟩
          · rw [show y₁ = m * b + c from min_eq_right hba]; nlinarith [hx.2]
          · rw [show y₂ = m * a + c from max_eq_left hba]; nlinarith [hx.1]
        · have hab_m : m * a + c ≤ m * b + c := by nlinarith
          refine ⟨?_, ?_⟩
          · rw [show y₁ = m * a + c from min_eq_left hab_m]; nlinarith [hx.1]
          · rw [show y₂ = m * b + c from max_eq_right hab_m]; nlinarith [hx.2]
      simp only [Function.comp_apply]
      rw [hmc' (f x) hfx_mem, hmc x hx]
      ring

/-! ### Structural ReLU `Arch` Piece-Count Induction -/

/-- Evaluate a 1D-to-1D `Arch` term as a scalar function `ℝ → ℝ`. -/
def evalArch1D {ps : List Shape} (t : Arch ps [[1]] [[1]]) (p : TensorPack ℝ ps) (x : ℝ) : ℝ :=
  getScalar (t.apply p (Torch.vector fun _ : Fin 1 => x)) 0

/-- Admissible atoms for the structural ReLU breakpoint induction (affine / wiring atoms plus
pointwise ReLU of width `s.size ≤ W`). -/
inductive IsReLUArchAtom (W : ℕ) : {ps ins outs : List Shape} → Atom ps ins outs → Prop where
  | linear (i o : ℕ) : IsReLUArchAtom W (.linear i o)
  | relu (s : Shape) (hs : s.size ≤ W) : IsReLUArchAtom W (.act .relu s)
  | add (s : Shape) : IsReLUArchAtom W (.add s)
  | sub (s : Shape) : IsReLUArchAtom W (.sub s)
  | one (s : Shape) : IsReLUArchAtom W (.one s)
  | zero (s : Shape) : IsReLUArchAtom W (.zero s)
  | param (s : Shape) : IsReLUArchAtom W (.param s)
  | scale (s : Shape) (c : ScalarConst) : IsReLUArchAtom W (.scale s c)

/-- Structural predicate certifying that an `Arch` term is composed of affine/wiring combinators
and width-`≤ W` ReLU atoms. -/
inductive IsReLUArch (W : ℕ) : {ps ins outs : List Shape} → Arch ps ins outs → Prop where
  | atom {ps ins outs : List Shape} {a : Atom ps ins outs} :
      IsReLUArchAtom W a → IsReLUArch W (.atom a)
  | id (ws : List Shape) : IsReLUArch W (.id ws)
  | copy (ws : List Shape) : IsReLUArch W (.copy ws)
  | drop (ws : List Shape) : IsReLUArch W (.drop ws)
  | swap (a b : List Shape) : IsReLUArch W (.swap a b)
  | seq {ps₁ ps₂ a b c : List Shape} {f : Arch ps₁ a b} {g : Arch ps₂ b c} :
      IsReLUArch W f → IsReLUArch W g → IsReLUArch W (.seq f g)
  | par {ps₁ ps₂ a b c d : List Shape} {f : Arch ps₁ a b} {g : Arch ps₂ c d} :
      IsReLUArch W f → IsReLUArch W g → IsReLUArch W (.par f g)
  | reparam {ps qs a b : List Shape} (r : ParamMap ps qs) {f : Arch qs a b} :
      IsReLUArch W f → IsReLUArch W (.reparam r f)

/-- Number of ReLU activation stages in an `Arch` term. -/
def reluStageCount : {ps ins outs : List Shape} → Arch ps ins outs → ℕ
  | _, _, _, .atom a => if a.activation = some .relu then 1 else 0
  | _, _, _, .id _ => 0
  | _, _, _, .copy _ => 0
  | _, _, _, .drop _ => 0
  | _, _, _, .swap _ _ => 0
  | _, _, _, .seq f g => reluStageCount f + reluStageCount g
  | _, _, _, .par f g => reluStageCount f + reluStageCount g
  | _, _, _, .reparam _ f => reluStageCount f
  | _, _, _, .scan T cell => T * reluStageCount cell

/-- All flat coordinates of a 1D curve into `TensorPack ℝ ws` share breakpoint set `S`. -/
def PackHasBreakpoints {ws : List Shape} (x : ℝ → TensorPack ℝ ws) (S : Finset ℝ) : Prop :=
  ∀ c : PackCoord ws, HasBreakpoints (fun r => packCoordGet (x r) c) S

private theorem packHasBreakpoints_mono {ws : List Shape} {x : ℝ → TensorPack ℝ ws}
    {S T : Finset ℝ} (hST : S ⊆ T) (hx : PackHasBreakpoints x S) : PackHasBreakpoints x T :=
  fun c => hasBreakpoints_mono hST (hx c)

private theorem packHasBreakpoints_append {ws₁ ws₂ : List Shape}
    {x₁ : ℝ → TensorPack ℝ ws₁} {x₂ : ℝ → TensorPack ℝ ws₂} {S : Finset ℝ}
    (h₁ : PackHasBreakpoints x₁ S) (h₂ : PackHasBreakpoints x₂ S) :
    PackHasBreakpoints (fun r => (x₁ r).append (x₂ r)) S := by
  induction ws₁ with
  | nil =>
    intro c
    have heq : (fun r => packCoordGet ((x₁ r).append (x₂ r)) c) =
        (fun r => packCoordGet (x₂ r) c) := by
      funext r
      cases x₁ r
      rfl
    rw [heq]
    exact h₂ c
  | cons s ss ih =>
    intro c
    cases c with
    | inl c0 =>
      have heq : (fun r => packCoordGet ((x₁ r).append (x₂ r)) (.inl c0)) =
          (fun r => packCoordGet (x₁ r) (.inl c0)) := by
        funext r
        cases x₁ r
        rfl
      rw [heq]
      exact h₁ (.inl c0)
    | inr c1 =>
      have htail : PackHasBreakpoints (fun r => (x₁ r).tail) S := fun c' => by
        have heq : (fun r => packCoordGet (x₁ r).tail c') =
            (fun r => packCoordGet (x₁ r) (.inr c')) := by
          funext r
          cases x₁ r
          rfl
        rw [heq]
        exact h₁ (.inr c')
      have heq : (fun r => packCoordGet ((x₁ r).append (x₂ r)) (.inr c1)) =
          (fun r => packCoordGet ((x₁ r).tail.append (x₂ r)) c1) := by
        funext r
        cases x₁ r
        rfl
      rw [heq]
      exact ih htail c1

private theorem packHasBreakpoints_split_left {ws₁ ws₂ : List Shape}
    {x : ℝ → TensorPack ℝ (ws₁ ++ ws₂)} {S : Finset ℝ}
    (hx : PackHasBreakpoints x S) :
    PackHasBreakpoints (fun r => (TensorPack.split (ss₁ := ws₁) (x r)).1) S := by
  induction ws₁ with
  | nil => intro c; exact Empty.elim c
  | cons s ss ih =>
    intro c
    cases c with
    | inl c0 =>
      have heq : (fun r => packCoordGet (TensorPack.split (ss₁ := s :: ss) (x r)).1 (.inl c0)) =
          (fun r => packCoordGet (x r) (.inl c0)) := by
        funext r
        cases x r
        rfl
      rw [heq]
      exact hx (.inl c0)
    | inr c1 =>
      have htail : PackHasBreakpoints (fun r => (x r).tail) S := fun c' => by
        have heq : (fun r => packCoordGet (x r).tail c') =
            (fun r => packCoordGet (x r) (.inr c')) := by
          funext r
          cases x r
          rfl
        rw [heq]
        exact hx (.inr c')
      have heq : (fun r => packCoordGet (TensorPack.split (ss₁ := s :: ss) (x r)).1 (.inr c1)) =
          (fun r => packCoordGet (TensorPack.split (ss₁ := ss) (x r).tail).1 c1) := by
        funext r
        cases x r
        rfl
      rw [heq]
      exact ih htail c1

private theorem packHasBreakpoints_split_right {ws₁ ws₂ : List Shape}
    {x : ℝ → TensorPack ℝ (ws₁ ++ ws₂)} {S : Finset ℝ}
    (hx : PackHasBreakpoints x S) :
    PackHasBreakpoints (fun r => (TensorPack.split (ss₁ := ws₁) (x r)).2) S := by
  induction ws₁ with
  | nil => exact hx
  | cons s ss ih =>
    have htail : PackHasBreakpoints (fun r => (x r).tail) S := fun c' => by
      have heq : (fun r => packCoordGet (x r).tail c') =
          (fun r => packCoordGet (x r) (.inr c')) := by
        funext r
        cases x r
        rfl
      rw [heq]
      exact hx (.inr c')
    intro c
    have heq : (fun r => packCoordGet (TensorPack.split (ss₁ := s :: ss) (x r)).2 c) =
        (fun r => packCoordGet (TensorPack.split (ss₁ := ss) (x r).tail).2 c) := by
      funext r
      cases x r
      rfl
    rw [heq]
    exact ih htail c

/-- Structural induction on `IsReLUArch W t`: every coordinate of `t.eval p (x r)` shares a
breakpoint set `S_out ⊇ S` with `S_out.card + 1 ≤ (W + 1) ^ (reluStageCount t) * (S.card + 1)`. -/
theorem reluArch_pack_hasBreakpoints {ps ins outs : List Shape} {W : ℕ}
    {t : Arch ps ins outs} (hrelu : IsReLUArch W t)
    (p : TensorPack ℝ ps) {x : ℝ → TensorPack ℝ ins} {S : Finset ℝ}
    (hx : PackHasBreakpoints x S) :
    ∃ S_out : Finset ℝ,
      S ⊆ S_out ∧
      S_out.card + 1 ≤ (W + 1) ^ (reluStageCount t) * (S.card + 1) ∧
      PackHasBreakpoints (fun r => t.eval p (x r)) S_out := by
  classical
  induction hrelu generalizing S with
  | @atom ps ins outs a ha =>
    cases ha with
    | linear i o =>
      refine ⟨S, Finset.Subset.rfl, by simp [reluStageCount, Atom.activation], ?_⟩
      match p with
      | .cons w (.cons b .nil) =>
        intro c
        cases c with
        | inr e => exact Empty.elim e
        | inl c0 =>
          rcases c0 with ⟨r0, ⟨⟩⟩
          have heq : (fun r => packCoordGet ((Arch.atom (.linear i o)).eval
              (.cons w (.cons b .nil)) (x r)) (.inl (r0, PUnit.unit))) =
              (fun r => (∑ j : Fin i, get2 w r0 j * packCoordGet (x r) (.inl (j, PUnit.unit))) +
                getScalar b r0) := by
            funext r
            change getScalar (linearSpec ⟨w, b⟩ (x r).head) r0 = _
            rw [Torch.affine_coordinate]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            cases x r with
            | cons x0 rest =>
              cases rest
              rfl
          rw [heq]
          have hsum := hasBreakpoints_finset_sum Finset.univ
            (fun (j : Fin i) (r : ℝ) => get2 w r0 j * packCoordGet (x r) (.inl (j, PUnit.unit)))
            (fun _ => S)
            (fun j _ => hasBreakpoints_smul _ (hx (.inl (j, PUnit.unit))))
          have hsub : (Finset.univ : Finset (Fin i)).biUnion (fun _ => S) ⊆ S := by
            intro s hs
            rcases Finset.mem_biUnion.mp hs with ⟨_, _, hmem⟩
            exact hmem
          have hadd := hasBreakpoints_add (hasBreakpoints_mono hsub hsum)
            (hasBreakpoints_const (getScalar b r0))
          simpa using hadd
    | relu s hs =>
      let S_new : TorchLean.Tensor.Internal.Coord s → Finset ℝ := fun c =>
        Classical.choose (hasBreakpoints_relu_comp (hx (.inl c)))
      have hcard_new : ∀ c, (S_new c).card ≤ S.card + 1 := fun c =>
        (Classical.choose_spec (hasBreakpoints_relu_comp (hx (.inl c)))).1
      have hbp_new : ∀ c, HasBreakpoints (fun r => reluFun (packCoordGet (x r) (.inl c)))
          (S ∪ S_new c) := fun c =>
        (Classical.choose_spec (hasBreakpoints_relu_comp (hx (.inl c)))).2
      let S_out : Finset ℝ := S ∪ Finset.univ.biUnion S_new
      have hcardCoord : Fintype.card (TorchLean.Tensor.Internal.Coord s) = s.size := by
        have h1 : Fintype.card (TorchLean.Tensor.Internal.Coord s) =
            Fintype.card (Fin (TorchLean.Tensor.Internal.Shape.size s)) :=
          Fintype.card_congr (TorchLean.Tensor.Internal.Coord.equivFin s)
        rw [h1, Fintype.card_fin, Shape.internalSize_eq]
      refine ⟨S_out, Finset.subset_union_left, ?_, ?_⟩
      · have hle : S_out.card ≤ S.card + s.size * (S.card + 1) := by
          calc S_out.card
              ≤ S.card + (Finset.univ.biUnion S_new).card := Finset.card_union_le _ _
            _ ≤ S.card + ∑ c : TorchLean.Tensor.Internal.Coord s, (S_new c).card :=
                Nat.add_le_add_left Finset.card_biUnion_le _
            _ ≤ S.card + ∑ _c : TorchLean.Tensor.Internal.Coord s, (S.card + 1) :=
                Nat.add_le_add_left (Finset.sum_le_sum fun c _ => hcard_new c) _
            _ = S.card + Fintype.card (TorchLean.Tensor.Internal.Coord s) * (S.card + 1) := by
                simp
            _ = S.card + s.size * (S.card + 1) := by rw [hcardCoord]
        calc S_out.card + 1
            ≤ S.card + s.size * (S.card + 1) + 1 := Nat.add_le_add_right hle 1
          _ = (s.size + 1) * (S.card + 1) := by ring
          _ ≤ (W + 1) * (S.card + 1) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hs 1)
          _ = (W + 1) ^ (reluStageCount (Arch.atom (.act .relu s))) * (S.card + 1) := by
              simp [reluStageCount, Atom.activation]
      · intro c
        cases c with
        | inr e => exact Empty.elim e
        | inl c0 =>
          have heq : (fun r => packCoordGet ((Arch.atom (.act .relu s)).eval p (x r)) (.inl c0)) =
              (fun r => reluFun (packCoordGet (x r) (.inl c0))) := by
            funext r
            cases x r with
            | cons t rest =>
              cases rest
              change (Tensor.Internal.Rep.map Activation.Math.reluSpec t) c0 = max (t c0) 0
              rw [Tensor.Internal.Rep.map_apply, Activation.Math.reluSpec_eq_max]
          rw [heq]
          refine hasBreakpoints_mono ?_ (hbp_new c0)
          exact Finset.union_subset_union_right
            (Finset.subset_biUnion_of_mem S_new (Finset.mem_univ c0))
    | add s =>
      refine ⟨S, Finset.Subset.rfl, by simp [reluStageCount, Atom.activation], ?_⟩
      intro c
      cases c with
      | inr e => exact Empty.elim e
      | inl c0 =>
        have heq : (fun r => packCoordGet ((Arch.atom (.add s)).eval p (x r)) (.inl c0)) =
            (fun r => packCoordGet (x r) (.inl c0) + packCoordGet (x r) (.inr (.inl c0))) := by
          funext r
          cases x r with
          | cons t₁ rest₁ =>
            cases rest₁ with
            | cons t₂ rest₂ =>
              cases rest₂
              change (Tensor.addSpec t₁ t₂) c0 = t₁ c0 + t₂ c0
              rw [Tensor.addSpec_eq_add]
              exact Tensor.Internal.Rep.hAdd_apply t₁ t₂ c0
        rw [heq]
        simpa using hasBreakpoints_add (hx (.inl c0)) (hx (.inr (.inl c0)))
    | sub s =>
      refine ⟨S, Finset.Subset.rfl, by simp [reluStageCount, Atom.activation], ?_⟩
      intro c
      cases c with
      | inr e => exact Empty.elim e
      | inl c0 =>
        have heq : (fun r => packCoordGet ((Arch.atom (.sub s)).eval p (x r)) (.inl c0)) =
            (fun r => packCoordGet (x r) (.inl c0) - packCoordGet (x r) (.inr (.inl c0))) := by
          funext r
          cases x r with
          | cons t₁ rest₁ =>
            cases rest₁ with
            | cons t₂ rest₂ =>
              cases rest₂
              change (Tensor.subSpec t₁ t₂) c0 = t₁ c0 - t₂ c0
              rw [Tensor.subSpec_eq_sub]
              exact Tensor.Internal.Rep.hSub_apply t₁ t₂ c0
        rw [heq]
        simpa using hasBreakpoints_sub (hx (.inl c0)) (hx (.inr (.inl c0)))
    | one s =>
      refine ⟨S, Finset.Subset.rfl, by simp [reluStageCount, Atom.activation], ?_⟩
      intro c
      cases c with
      | inr e => exact Empty.elim e
      | inl c0 =>
        have heq : (fun r => packCoordGet ((Arch.atom (.one s)).eval p (x r)) (.inl c0)) =
            fun _ => (Tensor.full s (1 : ℝ)) c0 := by
          funext r
          cases x r
          rfl
        rw [heq]
        exact hasBreakpoints_mono (Finset.empty_subset S) (hasBreakpoints_const _)
    | zero s =>
      refine ⟨S, Finset.Subset.rfl, by simp [reluStageCount, Atom.activation], ?_⟩
      intro c
      cases c with
      | inr e => exact Empty.elim e
      | inl c0 =>
        have heq : (fun r => packCoordGet ((Arch.atom (.zero s)).eval p (x r)) (.inl c0)) =
            fun _ => (Tensor.full s (0 : ℝ)) c0 := by
          funext r
          cases x r
          rfl
        rw [heq]
        exact hasBreakpoints_mono (Finset.empty_subset S) (hasBreakpoints_const _)
    | param s =>
      refine ⟨S, Finset.Subset.rfl, by simp [reluStageCount, Atom.activation], ?_⟩
      intro c
      have heq : (fun r => packCoordGet ((Arch.atom (.param s)).eval p (x r)) c) =
          fun _ => packCoordGet p c := rfl
      rw [heq]
      exact hasBreakpoints_mono (Finset.empty_subset S) (hasBreakpoints_const _)
    | scale s sc =>
      refine ⟨S, Finset.Subset.rfl, by simp [reluStageCount, Atom.activation], ?_⟩
      intro c
      cases c with
      | inr e => exact Empty.elim e
      | inl c0 =>
        have heq : (fun r => packCoordGet ((Arch.atom (.scale s sc)).eval p (x r)) (.inl c0)) =
            (fun r => (sc (α := ℝ)) * packCoordGet (x r) (.inl c0)) := by
          funext r
          cases x r with
          | cons t rest =>
            cases rest
            change (Tensor.Internal.Rep.map (fun v => v * (sc (α := ℝ))) t) c0 =
              (sc (α := ℝ)) * t c0
            rw [Tensor.Internal.Rep.map_apply]
            ring
        rw [heq]
        exact hasBreakpoints_smul (sc (α := ℝ)) (hx (.inl c0))
  | id ws =>
    exact ⟨S, Finset.Subset.rfl, by simp [reluStageCount], hx⟩
  | copy ws =>
    exact ⟨S, Finset.Subset.rfl, by simp [reluStageCount], packHasBreakpoints_append hx hx⟩
  | drop ws =>
    exact ⟨S, Finset.Subset.rfl, by simp [reluStageCount], fun c => Empty.elim c⟩
  | swap a b =>
    refine ⟨S, Finset.Subset.rfl, by simp [reluStageCount], ?_⟩
    exact packHasBreakpoints_append
      (packHasBreakpoints_split_right hx) (packHasBreakpoints_split_left hx)
  | @seq ps₁ ps₂ a b c f g hf hg ihf ihg =>
    obtain ⟨S₁, hsub₁, hcard₁, hbp₁⟩ := ihf (TensorPack.split (ss₁ := ps₁) p).1 hx
    obtain ⟨S₂, hsub₂, hcard₂, hbp₂⟩ := ihg (TensorPack.split (ss₁ := ps₁) p).2 hbp₁
    refine ⟨S₂, hsub₁.trans hsub₂, ?_, hbp₂⟩
    calc S₂.card + 1
        ≤ (W + 1) ^ (reluStageCount g) * (S₁.card + 1) := hcard₂
      _ ≤ (W + 1) ^ (reluStageCount g) * ((W + 1) ^ (reluStageCount f) * (S.card + 1)) :=
          Nat.mul_le_mul_left _ hcard₁
      _ = (W + 1) ^ (reluStageCount f + reluStageCount g) * (S.card + 1) := by
          rw [pow_add]; ring
  | @par ps₁ ps₂ a b c d f g hf hg ihf ihg =>
    obtain ⟨S₁, hsub₁, hcard₁, hbp₁⟩ :=
      ihf (TensorPack.split (ss₁ := ps₁) p).1 (packHasBreakpoints_split_left hx)
    obtain ⟨S₂, hsub₂, hcard₂, hbp₂⟩ :=
      ihg (TensorPack.split (ss₁ := ps₁) p).2
        (packHasBreakpoints_mono hsub₁ (packHasBreakpoints_split_right hx))
    refine ⟨S₂, hsub₁.trans hsub₂, ?_,
      packHasBreakpoints_append (packHasBreakpoints_mono hsub₂ hbp₁) hbp₂⟩
    calc S₂.card + 1
        ≤ (W + 1) ^ (reluStageCount g) * (S₁.card + 1) := hcard₂
      _ ≤ (W + 1) ^ (reluStageCount g) * ((W + 1) ^ (reluStageCount f) * (S.card + 1)) :=
          Nat.mul_le_mul_left _ hcard₁
      _ = (W + 1) ^ (reluStageCount f + reluStageCount g) * (S.card + 1) := by
          rw [pow_add]; ring
  | @reparam ps qs a b r f hf ihf =>
    exact ihf (r.map p) hx

/-- **Structural induction bound for 1D-to-1D ReLU `Arch` terms (`S2-GAP-3`)**:
Every 1D-to-1D ReLU `Arch` term of width `≤ W` (`1 ≤ W`) and at most `L` ReLU stages has a finite
breakpoint set `S` with at most `(W + 1) ^ L ≤ (2 * W) ^ L` affine pieces. -/
theorem reluArch_hasBreakpoints_card_le {ps : List Shape} {W L : ℕ} (hW : 1 ≤ W)
    (t : Arch ps [[1]] [[1]]) (hrelu : IsReLUArch W t) (hL : reluStageCount t ≤ L)
    (p : TensorPack ℝ ps) :
    ∃ S : Finset ℝ, S.card + 1 ≤ (2 * W) ^ L ∧ HasBreakpoints (evalArch1D t p) S := by
  let xIn : ℝ → TensorPack ℝ [[1]] := fun r => .cons (Torch.vector fun _ : Fin 1 => r) .nil
  have hxIn : PackHasBreakpoints xIn ∅ := by
    intro c
    cases c with
    | inr e => exact Empty.elim e
    | inl c0 =>
      rcases c0 with ⟨i, ⟨⟩⟩
      have heq : (fun r => packCoordGet (xIn r) (.inl (i, PUnit.unit))) =
          (fun r => 1 * r + 0) := by
        funext r
        change (Tensor.Internal.Rep.ofFn (s := [1]) (fun _ => r)) (i, PUnit.unit) = 1 * r + 0
        rw [Tensor.Internal.Rep.get_ofFn]
        ring
      rw [heq]
      exact hasBreakpoints_affine 1 0
  obtain ⟨S, _, hcard, hbp⟩ := reluArch_pack_hasBreakpoints hrelu p hxIn
  refine ⟨S, ?_, ?_⟩
  · have hW2 : W + 1 ≤ 2 * W := by omega
    calc S.card + 1
        ≤ (W + 1) ^ (reluStageCount t) * ((∅ : Finset ℝ).card + 1) := hcard
      _ = (W + 1) ^ (reluStageCount t) := by simp
      _ ≤ (W + 1) ^ L := Nat.pow_le_pow_right (by omega) hL
      _ ≤ (2 * W) ^ L := Nat.pow_le_pow_left hW2 L
  · have heq : evalArch1D t p = fun r => packCoordGet (t.eval p (xIn r)) (.inl (0, PUnit.unit)) := by
      funext r
      unfold evalArch1D Arch.apply
      generalize t.eval p (xIn r) = out
      cases out with
      | cons y rest =>
        cases rest
        rfl
    rw [heq]
    exact hbp (.inl (0, PUnit.unit))

/-- Every `Zoo.deepMlp .relu d hs o` whose hidden widths are `≤ W` satisfies `IsReLUArch W`
with `reluStageCount = hs.length`. -/
theorem deepMlp_relu_isReLUArch {W : ℕ} :
    ∀ (d : ℕ) (hs : List ℕ) (o : ℕ), (∀ h ∈ hs, h ≤ W) →
      IsReLUArch W (Zoo.deepMlp .relu d hs o) ∧ reluStageCount (Zoo.deepMlp .relu d hs o) = hs.length
  | d, [], o, _ =>
    ⟨.atom (.linear d o), rfl⟩
  | d, h :: hs, o, hW => by
    have hh : h ≤ W := hW h (List.mem_cons_self ..)
    have hrest := deepMlp_relu_isReLUArch h hs o (fun x hx => hW x (List.mem_cons_of_mem _ hx))
    refine ⟨.seq (.atom (.linear d h)) (.seq (.atom (.relu [h] (by simpa [Shape.size] using hh)))
        hrest.1), ?_⟩
    simp [Zoo.deepMlp, reluStageCount, Ops.linear, Ops.act, Atom.activation, hrest.2]
    omega

/-- Corollary: any 1D-to-1D `Zoo.deepMlp .relu 1 hs 1` with hidden widths `≤ W` (`1 ≤ W`) has at
most `(2 * W) ^ hs.length` affine pieces. -/
theorem deepMlp_relu_hasBreakpoints_card_le {W : ℕ} (hW : 1 ≤ W) (hs : List ℕ)
    (hhs : ∀ h ∈ hs, h ≤ W) (p : TensorPack ℝ (Zoo.deepMlpParams 1 hs 1)) :
    ∃ S : Finset ℝ, S.card + 1 ≤ (2 * W) ^ hs.length ∧
      HasBreakpoints (evalArch1D (Zoo.deepMlp .relu 1 hs 1) p) S := by
  have hstruct := deepMlp_relu_isReLUArch 1 hs 1 hhs
  have hcount : reluStageCount (Zoo.deepMlp .relu 1 hs 1) ≤ hs.length := le_of_eq hstruct.2
  obtain ⟨S, hcard, hbp⟩ :=
    reluArch_hasBreakpoints_card_le hW (Zoo.deepMlp .relu 1 hs 1) hstruct.1 hcount p
  exact ⟨S, hcard, hbp⟩

/-- Corollary: a 1D-to-1D residual MLP `Zoo.residualMlp 1 m` (`1 ≤ m`) has at most `2 * m` affine
pieces. -/
theorem residualMlp_hasBreakpoints_card_le {m : ℕ} (hm : 1 ≤ m)
    (p : TensorPack ℝ (Models.mlpParams 1 m 1)) :
    ∃ S : Finset ℝ, S.card + 1 ≤ 2 * m ∧ HasBreakpoints (evalArch1D (Zoo.residualMlp 1 m) p) S := by
  have hmlp : IsReLUArch m (Zoo.mlp 1 m 1) :=
    .seq (.atom (.linear 1 m)) (.seq (.atom (.relu [m] (by simp [Shape.size]))) (.atom (.linear m 1)))
  have hres : IsReLUArch m (Zoo.residualMlp 1 m) :=
    .reparam _ (.seq (.seq (.copy [[1]]) (.par (.id [[1]]) hmlp)) (.atom (.add [1])))
  have hcount : reluStageCount (Zoo.residualMlp 1 m) ≤ 1 := by
    simp [Zoo.residualMlp, Arch.residual, Arch.post, Arch.fork, Zoo.mlp, Ops.linear, Ops.act,
      reluStageCount, Atom.activation]
  simpa using reluArch_hasBreakpoints_card_le hm (Zoo.residualMlp 1 m) hres hcount p

end OpenTheory.Objects.Architecture.Properties
