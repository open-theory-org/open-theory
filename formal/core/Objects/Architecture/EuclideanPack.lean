import Objects.Architecture.Syntax
import NN.Proofs.Tensor.Euclidean
import NN.Tensor.Pack
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Canonical Euclidean, inner-product, and Borel structure on `TensorPack ℝ ps`

Every real parameter pack `TensorPack ℝ ps` is canonically a finite-dimensional real inner-product
space indexed by its flat coordinate type `PackCoord ps` of exact cardinality `Arch.numParams ps`.
This module equips ONLY concrete `TensorPack ℝ ps` (never abstract `Θ`) with:

- `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup`, `InnerProductSpace ℝ`, `FiniteDimensional ℝ`,
  `CompleteSpace`;
- `packToEuclidean : TensorPack ℝ ps ≃ₗ[ℝ] EuclideanSpace ℝ (PackCoord ps)` and
  `packFlattenEquiv : TensorPack ℝ ps ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Arch.numParams ps))`;
- Canonical Borel `MeasurableSpace`, `BorelSpace`, and `StandardBorelSpace` instances;
- Norm-squared additivity across `TensorPack.cons` and `TensorPack.append`. -/

open Spec TorchLean
open scoped RealInnerProductSpace

namespace OpenTheory.Objects.Architecture

/-- Flat finite coordinate index type of a heterogeneous `TensorPack`. -/
def PackCoord : List Shape → Type
  | [] => Empty
  | s :: ss => TorchLean.Tensor.Internal.Coord s ⊕ PackCoord ss

instance fintypePackCoord : ∀ ps : List Shape, Fintype (PackCoord ps)
  | [] => inferInstanceAs (Fintype Empty)
  | s :: ss =>
      letI := fintypePackCoord ss
      inferInstanceAs (Fintype (TorchLean.Tensor.Internal.Coord s ⊕ PackCoord ss))

/-- Exact cardinality matches `Arch.numParams ps`. -/
theorem card_packCoord (ps : List Shape) :
    Fintype.card (PackCoord ps) = Arch.numParams ps := by
  induction ps with
  | nil => rfl
  | cons s ss ih =>
    have hcard : Fintype.card (TorchLean.Tensor.Internal.Coord s) = s.size := by
      have h1 : Fintype.card (TorchLean.Tensor.Internal.Coord s) =
          Fintype.card (Fin (TorchLean.Tensor.Internal.Shape.size s)) :=
        Fintype.card_congr (TorchLean.Tensor.Internal.Coord.equivFin s)
      rw [h1, Fintype.card_fin, Shape.internalSize_eq]
    change Fintype.card (TorchLean.Tensor.Internal.Coord s ⊕ PackCoord ss) =
      s.size + Arch.numParams ss
    rw [Fintype.card_sum, hcard, ih]

/-- Coordinate lookup on a real `TensorPack`. -/
def packCoordGet : {ps : List Shape} → TensorPack ℝ ps → PackCoord ps → ℝ
  | [], .nil, i => Empty.elim i
  | _ :: _, .cons t _, .inl c => t c
  | _ :: _, .cons _ ts, .inr c => packCoordGet ts c

/-- Construct a real `TensorPack` from its flat coordinate vector. -/
def packOfCoord : {ps : List Shape} → (PackCoord ps → ℝ) → TensorPack ℝ ps
  | [], _ => .nil
  | _ :: _, f =>
      .cons (TorchLean.Tensor.Internal.Rep.ofFn (fun c => f (.inl c)))
            (packOfCoord (fun c => f (.inr c)))

@[simp]
theorem packCoordGet_packOfCoord {ps : List Shape} (f : PackCoord ps → ℝ) (c : PackCoord ps) :
    packCoordGet (packOfCoord f) c = f c := by
  induction ps with
  | nil => exact Empty.elim c
  | cons _ ss ih =>
    cases c with
    | inl c =>
      simp only [packOfCoord, packCoordGet, TorchLean.Tensor.Internal.Rep.get_ofFn]
    | inr c =>
      exact ih (fun x => f (.inr x)) c

@[simp]
theorem packOfCoord_packCoordGet {ps : List Shape} (p : TensorPack ℝ ps) :
    packOfCoord (packCoordGet p) = p := by
  induction ps with
  | nil =>
    cases p
    rfl
  | cons _ ss ih =>
    cases p with
    | cons t ts =>
      simp only [packOfCoord, packCoordGet]
      congr 1
      · apply TorchLean.Tensor.Internal.Rep.ext
        intro c
        exact TorchLean.Tensor.Internal.Rep.get_ofFn _ c
      · exact ih ts

/-- Two real tensor packs are equal iff all their flat coordinates agree. -/
theorem pack_ext {ps : List Shape} {p q : TensorPack ℝ ps}
    (h : ∀ c : PackCoord ps, packCoordGet p c = packCoordGet q c) : p = q := by
  rw [← packOfCoord_packCoordGet p, ← packOfCoord_packCoordGet q]
  congr 1
  funext c
  exact h c

/-! ## Componentwise `AddCommGroup` and `Module ℝ` on `TensorPack ℝ ps` -/

/-- Componentwise zero on `TensorPack ℝ ps`. -/
def packZero : {ps : List Shape} → TensorPack ℝ ps
  | [] => .nil
  | _ :: ss => .cons 0 (packZero (ps := ss))

/-- Componentwise addition on `TensorPack ℝ ps`. -/
def packAdd : {ps : List Shape} → TensorPack ℝ ps → TensorPack ℝ ps → TensorPack ℝ ps
  | [], .nil, .nil => .nil
  | _ :: _, .cons x xs, .cons y ys => .cons (x + y) (packAdd xs ys)

/-- Componentwise negation on `TensorPack ℝ ps`. -/
def packNeg : {ps : List Shape} → TensorPack ℝ ps → TensorPack ℝ ps
  | [], .nil => .nil
  | _ :: _, .cons x xs => .cons (-x) (packNeg xs)

/-- Componentwise subtraction on `TensorPack ℝ ps`. -/
def packSub : {ps : List Shape} → TensorPack ℝ ps → TensorPack ℝ ps → TensorPack ℝ ps
  | [], .nil, .nil => .nil
  | _ :: _, .cons x xs, .cons y ys => .cons (x - y) (packSub xs ys)

/-- Componentwise scalar multiplication on `TensorPack ℝ ps`. -/
def packSmul (r : ℝ) : {ps : List Shape} → TensorPack ℝ ps → TensorPack ℝ ps
  | [], .nil => .nil
  | _ :: _, .cons x xs => .cons (r • x) (packSmul r xs)

@[simp]
theorem packCoordGet_packZero {ps : List Shape} (c : PackCoord ps) :
    packCoordGet (packZero (ps := ps)) c = 0 := by
  induction ps with
  | nil => exact Empty.elim c
  | cons s ss ih =>
    cases c with
    | inl c =>
      change (0 : Tensor ℝ s) c = 0
      rw [← TorchLean.Tensor.toEuclidean_apply, map_zero]
      rfl
    | inr c => exact ih c

@[simp]
theorem packCoordGet_packAdd {ps : List Shape} (p q : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (packAdd p q) c = packCoordGet p c + packCoordGet q c := by
  induction ps with
  | nil => exact Empty.elim c
  | cons s ss ih =>
    cases p with
    | cons x xs =>
      cases q with
      | cons y ys =>
        cases c with
        | inl c =>
          exact TorchLean.Tensor.Internal.Rep.hAdd_apply x y c
        | inr c => exact ih xs ys c

@[simp]
theorem packCoordGet_packNeg {ps : List Shape} (p : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (packNeg p) c = -packCoordGet p c := by
  induction ps with
  | nil => exact Empty.elim c
  | cons s ss ih =>
    cases p with
    | cons x xs =>
      cases c with
      | inl c =>
        change (-x) c = -(x c)
        rw [← TorchLean.Tensor.toEuclidean_apply, map_neg]
        rfl
      | inr c => exact ih xs c

@[simp]
theorem packCoordGet_packSub {ps : List Shape} (p q : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (packSub p q) c = packCoordGet p c - packCoordGet q c := by
  induction ps with
  | nil => exact Empty.elim c
  | cons s ss ih =>
    cases p with
    | cons x xs =>
      cases q with
      | cons y ys =>
        cases c with
        | inl c =>
          exact TorchLean.Tensor.Internal.Rep.hSub_apply x y c
        | inr c => exact ih xs ys c

@[simp]
theorem packCoordGet_packSmul {ps : List Shape} (r : ℝ) (p : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (packSmul r p) c = r * packCoordGet p c := by
  induction ps with
  | nil => exact Empty.elim c
  | cons s ss ih =>
    cases p with
    | cons x xs =>
      cases c with
      | inl c =>
        change (r • x) c = r * x c
        rw [← TorchLean.Tensor.toEuclidean_apply, map_smul]
        rfl
      | inr c => exact ih xs c

/-- Componentwise `AddCommGroup` on `TensorPack ℝ ps`
(strictly on concrete real packs, never injecting structure on abstract `Θ`). -/
noncomputable instance instAddCommGroupTensorPack (ps : List Shape) :
    AddCommGroup (TensorPack ℝ ps) where
  zero := packZero
  add := packAdd
  neg := packNeg
  sub := packSub
  nsmul n p := packSmul (n : ℝ) p
  zsmul z p := packSmul (z : ℝ) p
  add_assoc a b c := pack_ext fun i => by
    change packCoordGet (packAdd (packAdd a b) c) i = packCoordGet (packAdd a (packAdd b c)) i
    simp [add_assoc]
  zero_add a := pack_ext fun i => by
    change packCoordGet (packAdd packZero a) i = packCoordGet a i
    simp
  add_zero a := pack_ext fun i => by
    change packCoordGet (packAdd a packZero) i = packCoordGet a i
    simp
  nsmul_zero a := pack_ext fun i => by
    change packCoordGet (packSmul ((0 : ℕ) : ℝ) a) i = packCoordGet (packZero (ps := ps)) i
    simp
  nsmul_succ n a := pack_ext fun i => by
    change packCoordGet (packSmul (((n + 1 : ℕ) : ℝ)) a) i =
      packCoordGet (packAdd (packSmul (n : ℝ) a) a) i
    simp only [packCoordGet_packSmul, packCoordGet_packAdd, Nat.cast_add, Nat.cast_one]
    ring
  zsmul_zero' a := pack_ext fun i => by
    change packCoordGet (packSmul ((0 : ℤ) : ℝ) a) i = packCoordGet (packZero (ps := ps)) i
    simp
  zsmul_succ' n a := pack_ext fun i => by
    change packCoordGet (packSmul ((Int.ofNat n.succ : ℤ) : ℝ) a) i =
      packCoordGet (packAdd (packSmul ((Int.ofNat n : ℤ) : ℝ) a) a) i
    simp only [packCoordGet_packSmul, packCoordGet_packAdd, Int.ofNat_eq_natCast]
    push_cast
    ring
  zsmul_neg' n a := pack_ext fun i => by
    change packCoordGet (packSmul ((Int.negSucc n : ℤ) : ℝ) a) i =
      packCoordGet (packNeg (packSmul ((Int.ofNat (n + 1) : ℤ) : ℝ) a)) i
    simp only [packCoordGet_packSmul, packCoordGet_packNeg, Int.cast_negSucc, Int.ofNat_eq_natCast]
    push_cast
    ring
  add_comm a b := pack_ext fun i => by
    change packCoordGet (packAdd a b) i = packCoordGet (packAdd b a) i
    simp [add_comm]
  sub_eq_add_neg a b := pack_ext fun i => by
    change packCoordGet (packSub a b) i = packCoordGet (packAdd a (packNeg b)) i
    simp [sub_eq_add_neg]
  neg_add_cancel a := pack_ext fun i => by
    change packCoordGet (packAdd (packNeg a) a) i = packCoordGet (packZero (ps := ps)) i
    simp

/-- Componentwise `Module ℝ` on `TensorPack ℝ ps`. -/
noncomputable instance instModuleRealTensorPack (ps : List Shape) :
    Module ℝ (TensorPack ℝ ps) where
  smul r p := packSmul r p
  one_smul a := pack_ext fun i => by
    change packCoordGet (packSmul 1 a) i = packCoordGet a i
    simp
  mul_smul r s a := pack_ext fun i => by
    change packCoordGet (packSmul (r * s) a) i = packCoordGet (packSmul r (packSmul s a)) i
    simp [mul_assoc]
  smul_zero r := pack_ext fun i => by
    change packCoordGet (packSmul r packZero) i = packCoordGet (packZero (ps := ps)) i
    simp
  smul_add r a b := pack_ext fun i => by
    change packCoordGet (packSmul r (packAdd a b)) i =
      packCoordGet (packAdd (packSmul r a) (packSmul r b)) i
    simp [mul_add]
  add_smul r s a := pack_ext fun i => by
    change packCoordGet (packSmul (r + s) a) i =
      packCoordGet (packAdd (packSmul r a) (packSmul s a)) i
    simp [add_mul]
  zero_smul a := pack_ext fun i => by
    change packCoordGet (packSmul 0 a) i = packCoordGet (packZero (ps := ps)) i
    simp

@[simp]
theorem packCoordGet_zero {ps : List Shape} (c : PackCoord ps) :
    packCoordGet (0 : TensorPack ℝ ps) c = 0 :=
  packCoordGet_packZero c

@[simp]
theorem packCoordGet_add {ps : List Shape} (p q : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (p + q) c = packCoordGet p c + packCoordGet q c :=
  packCoordGet_packAdd p q c

@[simp]
theorem packCoordGet_neg {ps : List Shape} (p : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (-p) c = -packCoordGet p c :=
  packCoordGet_packNeg p c

@[simp]
theorem packCoordGet_sub {ps : List Shape} (p q : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (p - q) c = packCoordGet p c - packCoordGet q c :=
  packCoordGet_packSub p q c

@[simp]
theorem packCoordGet_smul {ps : List Shape} (r : ℝ) (p : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (r • p) c = r * packCoordGet p c :=
  packCoordGet_packSmul r p c

/-- `0 : TensorPack ℝ ps` coincides with TorchLean's `TensorPack.zero`. -/
theorem zero_eq_tensorPack_zero {ps : List Shape} :
    (0 : TensorPack ℝ ps) = TensorPack.zero := by
  induction ps with
  | nil => rfl
  | cons s ss ih =>
    change TensorPack.cons (0 : Tensor ℝ s) (0 : TensorPack ℝ ss) =
      TensorPack.cons (TorchLean.Tensor.full s 0) (TensorPack.zero (ss := ss))
    rw [ih]
    rfl

/-! ## Euclidean Space, Inner Product, Flattening Isometry, and Borel Measurability -/

/-- Canonical `ℝ`-linear equivalence onto `EuclideanSpace ℝ (PackCoord ps)`. -/
noncomputable def packToEuclidean (ps : List Shape) :
    TensorPack ℝ ps ≃ₗ[ℝ] EuclideanSpace ℝ (PackCoord ps) where
  toFun p := WithLp.toLp 2 (packCoordGet p)
  invFun v := packOfCoord v.ofLp
  map_add' p q := by
    apply PiLp.ext
    intro c
    exact packCoordGet_add p q c
  map_smul' r p := by
    apply PiLp.ext
    intro c
    exact packCoordGet_smul r p c
  left_inv p := packOfCoord_packCoordGet p
  right_inv v := by
    apply PiLp.ext
    intro c
    exact packCoordGet_packOfCoord v.ofLp c

@[simp]
theorem packToEuclidean_apply {ps : List Shape} (p : TensorPack ℝ ps) (c : PackCoord ps) :
    (packToEuclidean ps p).ofLp c = packCoordGet p c := rfl

@[simp]
theorem packToEuclidean_symm_apply {ps : List Shape}
    (v : EuclideanSpace ℝ (PackCoord ps)) (c : PackCoord ps) :
    packCoordGet ((packToEuclidean ps).symm v) c = v.ofLp c :=
  packCoordGet_packOfCoord v.ofLp c

/-- Induced Euclidean norm on `TensorPack ℝ ps`
(mirrors `NN/Proofs/Tensor/Euclidean.lean`). -/
noncomputable instance instNormedAddCommGroupTensorPack (ps : List Shape) :
    NormedAddCommGroup (TensorPack ℝ ps) :=
  NormedAddCommGroup.induced (TensorPack ℝ ps) (EuclideanSpace ℝ (PackCoord ps))
    (packToEuclidean ps) (packToEuclidean ps).injective

/-- Induced Euclidean inner product on `TensorPack ℝ ps`. -/
noncomputable instance instInnerProductSpaceTensorPack (ps : List Shape) :
    InnerProductSpace ℝ (TensorPack ℝ ps) :=
  InnerProductSpace.induced (packToEuclidean ps)

instance instFiniteDimensionalTensorPack (ps : List Shape) :
    FiniteDimensional ℝ (TensorPack ℝ ps) :=
  (packToEuclidean ps).symm.finiteDimensional

instance instCompleteSpaceTensorPack (ps : List Shape) :
    CompleteSpace (TensorPack ℝ ps) :=
  FiniteDimensional.complete ℝ (TensorPack ℝ ps)

/-- Canonical `ℝ`-linear isometry equivalence onto `EuclideanSpace ℝ (PackCoord ps)`. -/
noncomputable def packToEuclideanIsometry (ps : List Shape) :
    TensorPack ℝ ps ≃ₗᵢ[ℝ] EuclideanSpace ℝ (PackCoord ps) :=
  { packToEuclidean ps with
    norm_map' := fun _ => rfl }

/-- Equivalence between flat pack coordinates and `Fin (Arch.numParams ps)`. -/
noncomputable def packCoordEquivFin (ps : List Shape) :
    PackCoord ps ≃ Fin (Arch.numParams ps) :=
  Fintype.equivFinOfCardEq (card_packCoord ps)

/-- Linear isometry onto `EuclideanSpace ℝ (Fin (Arch.numParams ps))` (bridges directly to
`AnalyticRLCT` / Hironaka and Euclidean parameter-space theorems). -/
noncomputable def packFlattenEquiv (ps : List Shape) :
    TensorPack ℝ ps ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Arch.numParams ps)) :=
  (packToEuclideanIsometry ps).trans
    { toFun := fun v => WithLp.toLp 2 (fun i => v.ofLp ((packCoordEquivFin ps).symm i))
      invFun := fun w => WithLp.toLp 2 (fun c => w.ofLp (packCoordEquivFin ps c))
      map_add' := fun _ _ => by apply PiLp.ext; intro _; rfl
      map_smul' := fun _ _ => by apply PiLp.ext; intro _; rfl
      left_inv := fun v => by apply PiLp.ext; intro c; simp
      right_inv := fun w => by apply PiLp.ext; intro i; simp
      norm_map' := fun v => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv (packCoordEquivFin ps).symm _ _ fun _ => rfl }

/-- Canonical Borel measurable space on concrete real `TensorPack ℝ ps`. -/
noncomputable instance instMeasurableSpaceTensorPack (ps : List Shape) :
    MeasurableSpace (TensorPack ℝ ps) := borel (TensorPack ℝ ps)

instance instBorelSpaceTensorPack (ps : List Shape) :
    BorelSpace (TensorPack ℝ ps) := ⟨rfl⟩

instance instStandardBorelSpaceTensorPack (ps : List Shape) :
    StandardBorelSpace (TensorPack ℝ ps) :=
  inferInstance

/-! ## Norm and Inner-Product Coordinate Formulas and Structural Additivity -/

theorem norm_eq_norm_packToEuclidean {ps : List Shape} (p : TensorPack ℝ ps) :
    ‖p‖ = ‖packToEuclidean ps p‖ := rfl

theorem inner_eq_inner_packToEuclidean {ps : List Shape} (p q : TensorPack ℝ ps) :
    ⟪p, q⟫ = ⟪packToEuclidean ps p, packToEuclidean ps q⟫ := rfl

theorem inner_eq_sum {ps : List Shape} (p q : TensorPack ℝ ps) :
    ⟪p, q⟫ = ∑ c : PackCoord ps, packCoordGet p c * packCoordGet q c := by
  rw [inner_eq_inner_packToEuclidean, PiLp.inner_apply]
  simp only [packToEuclidean_apply, RCLike.inner_apply, conj_trivial, mul_comm]

theorem norm_sq_eq_sum {ps : List Shape} (p : TensorPack ℝ ps) :
    ‖p‖ ^ 2 = ∑ c : PackCoord ps, packCoordGet p c ^ 2 := by
  rw [norm_eq_norm_packToEuclidean, EuclideanSpace.norm_sq_eq]
  simp only [packToEuclidean_apply, Real.norm_eq_abs, sq_abs]

@[simp]
theorem norm_sq_nil (p : TensorPack ℝ []) : ‖p‖ ^ 2 = 0 := by
  rw [norm_sq_eq_sum]
  rfl

/-- Norm-squared additivity across `TensorPack.cons`. -/
theorem norm_sq_cons {s : Shape} {ps : List Shape} (x : Tensor ℝ s) (xs : TensorPack ℝ ps) :
    ‖TensorPack.cons x xs‖ ^ 2 = ‖x‖ ^ 2 + ‖xs‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum, TorchLean.Tensor.norm_sq_eq_sum]
  change (∑ c : TorchLean.Tensor.Internal.Coord s ⊕ PackCoord ps,
    packCoordGet (TensorPack.cons x xs) c ^ 2) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- Norm-squared additivity across `TensorPack.append`. -/
theorem norm_sq_append {ps₁ ps₂ : List Shape}
    (p₁ : TensorPack ℝ ps₁) (p₂ : TensorPack ℝ ps₂) :
    ‖p₁.append p₂‖ ^ 2 = ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 := by
  induction ps₁ with
  | nil =>
    cases p₁
    simp [TensorPack.append]
  | cons s ss ih =>
    cases p₁ with
    | cons x xs =>
      change ‖TensorPack.cons x (xs.append p₂)‖ ^ 2 = ‖TensorPack.cons x xs‖ ^ 2 + ‖p₂‖ ^ 2
      rw [norm_sq_cons, norm_sq_cons, ih xs]
      ring

/-- Inner-product additivity across `TensorPack.cons`. -/
theorem inner_cons {s : Shape} {ps : List Shape}
    (x y : Tensor ℝ s) (xs ys : TensorPack ℝ ps) :
    ⟪TensorPack.cons x xs, TensorPack.cons y ys⟫ = ⟪x, y⟫ + ⟪xs, ys⟫ := by
  rw [inner_eq_sum, inner_eq_sum, TorchLean.Tensor.inner_eq_sum]
  change (∑ c : TorchLean.Tensor.Internal.Coord s ⊕ PackCoord ps,
    packCoordGet (TensorPack.cons x xs) c * packCoordGet (TensorPack.cons y ys) c) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- Inner-product additivity across `TensorPack.append`. -/
theorem inner_append {ps₁ ps₂ : List Shape}
    (p₁ q₁ : TensorPack ℝ ps₁) (p₂ q₂ : TensorPack ℝ ps₂) :
    ⟪p₁.append p₂, q₁.append q₂⟫ = ⟪p₁, q₁⟫ + ⟪p₂, q₂⟫ := by
  induction ps₁ with
  | nil =>
    cases p₁
    cases q₁
    simp only [TensorPack.append, inner_eq_sum]
    change _ = (0 : ℝ) + _
    rw [zero_add]
  | cons s ss ih =>
    cases p₁ with
    | cons x xs =>
      cases q₁ with
      | cons y ys =>
        change ⟪TensorPack.cons x (xs.append p₂), TensorPack.cons y (ys.append q₂)⟫ =
          ⟪TensorPack.cons x xs, TensorPack.cons y ys⟫ + ⟪p₂, q₂⟫
        rw [inner_cons, inner_cons, ih xs ys]
        ring

end OpenTheory.Objects.Architecture
