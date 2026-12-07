import Objects.Architecture.EuclideanPack
import NN.Spec.Core.Context.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Architecture Cuts, Circuit Ablations, and Non-Grammar Representation Factorizations

This module provides the representation-analysis interface on top of the architecture grammar and
general parameterized models:

- `ArchCut t`: decomposes an architecture term `t : Arch ps ins outs` at an intermediate wire
  bundle `mid` into a prefix encoder `prefixArch` and readout suffix `suffixArch`, giving internal
  activations `activation`, circuit interventions `ablate` / `zeroAblate` / `patchAblate`,
  feature displacement `featureShift`, PSD empirical Gram matrix `featureGram`, and pointwise
  causal ablation effect `ablationEffect`.
- `RepFactorization Θ X H O model`: non-grammar representation factorization allowing models whose
  algebraic internal representation is not a syntactic wire cut (e.g. `SelectiveSSM` `SO(2)^p`
  group representations or general linear-readout feature maps) to share the exact same
  intervention and representation API.
- `IsGroupRep φ`: exact monoid/group homomorphism predicate for internal group representations. -/

open Spec TorchLean
open scoped RealInnerProductSpace BigOperators Matrix

namespace OpenTheory.Objects.Architecture

/-- Reassembling a split `TensorPack` recovers the original pack. -/
theorem pack_append_split {α : Type} [TorchLean.Storage α] :
    ∀ {s₁ s₂ : List Shape} (p : TensorPack α (s₁ ++ s₂)),
      (TensorPack.split (ss₁ := s₁) p).1.append (TensorPack.split (ss₁ := s₁) p).2 = p
  | [], _, _ => rfl
  | _ :: s₁, s₂, .cons x xs => by
    change TensorPack.cons x
      ((TensorPack.split (ss₁ := s₁) xs).1.append (TensorPack.split (ss₁ := s₁) xs).2) =
      TensorPack.cons x xs
    rw [pack_append_split xs]

/-- Parameter ABI additivity for stacked blocks: `repPs ps (k₁ + k₂) = repPs ps k₁ ++ repPs ps k₂`. -/
theorem repPs_add (ps : List Shape) (k₁ k₂ : ℕ) :
    repPs ps (k₁ + k₂) = repPs ps k₁ ++ repPs ps k₂ := by
  induction k₁ with
  | zero =>
    simp [repPs]
  | succ k ih =>
    rw [Nat.succ_add, repPs, repPs, ih, List.append_assoc]

private theorem cast_append_right {α : Type} [TorchLean.Storage α]
    {s₁ s₂ s₃ : List Shape} (h : s₂ = s₃) (p : TensorPack α s₁) (q : TensorPack α s₂) :
    TensorPack.cast (congrArg (s₁ ++ ·) h) (p.append q) = p.append (TensorPack.cast h q) := by
  cases h
  rfl

private theorem cast_append_assoc {α : Type} [TorchLean.Storage α]
    {s₁ s₂ s₃ : List Shape} (p : TensorPack α s₁) (q : TensorPack α s₂) (r : TensorPack α s₃) :
    TensorPack.cast (List.append_assoc s₁ s₂ s₃) ((p.append q).append r) =
      p.append (q.append r) := by
  induction s₁ with
  | nil =>
    cases p
    rfl
  | cons s ss ih =>
    cases p with
    | cons x xs =>
      change TensorPack.cast (congrArg (s :: ·) (List.append_assoc ss s₂ s₃))
        (TensorPack.cons x ((xs.append q).append r)) =
        TensorPack.cons x (xs.append (q.append r))
      rw [TensorPack.cast_cons _ (List.append_assoc ss s₂ s₃), ih xs]

private theorem eval_stack_congr {α : Type} [Scalar α] {ps a : List Shape}
    (f : Arch ps a a) {k k' : ℕ} (h : k = k')
    (p : TensorPack α (repPs ps k)) (x : TensorPack α a) :
    (Arch.stack f k).eval p x =
      (Arch.stack f k').eval (TensorPack.cast (congrArg (repPs ps) h) p) x := by
  cases h
  rfl

private theorem cast_self_eq {α : Type} [TorchLean.Storage α] {s : List Shape}
    (h : s = s) (p : TensorPack α s) : TensorPack.cast h p = p := rfl

private theorem cast_cast_eq {α : Type} [TorchLean.Storage α] {s₁ s₂ s₃ : List Shape}
    (h₁ : s₁ = s₂) (h₂ : s₂ = s₃) (h₃ : s₁ = s₃) (p : TensorPack α s₁) :
    TensorPack.cast h₂ (TensorPack.cast h₁ p) = TensorPack.cast h₃ p := by
  cases h₁; cases h₂; rfl

private theorem eval_stack_append {α : Type} [Scalar α] {ps a : List Shape}
    (f : Arch ps a a) :
    ∀ (k₁ k₂ : ℕ) (p₁ : TensorPack α (repPs ps k₁)) (p₂ : TensorPack α (repPs ps k₂))
      (x : TensorPack α a),
      (Arch.stack f (k₁ + k₂)).eval (TensorPack.cast (repPs_add ps k₁ k₂).symm (p₁.append p₂)) x =
        (Arch.stack f k₂).eval p₂ ((Arch.stack f k₁).eval p₁ x)
  | 0, k₂, .nil, p₂, x => by
    rw [eval_stack_congr f (Nat.zero_add k₂)]
    have hc : TensorPack.cast (congrArg (repPs ps) (Nat.zero_add k₂))
        (TensorPack.cast (repPs_add ps 0 k₂).symm
          ((TensorPack.nil : TensorPack α (repPs ps 0)).append p₂)) = p₂ :=
      (cast_cast_eq (repPs_add ps 0 k₂).symm (congrArg (repPs ps) (Nat.zero_add k₂)) rfl
        ((TensorPack.nil : TensorPack α (repPs ps 0)).append p₂)).trans rfl
    exact congrArg (fun q => (Arch.stack f k₂).eval q x) hc
  | k₁ + 1, k₂, p₁, p₂, x => by
    have hsplit : p₁ = (TensorPack.split (ss₁ := ps) p₁).1.append
        (TensorPack.split (ss₁ := ps) p₁).2 := (pack_append_split p₁).symm
    let q₁ : TensorPack α ps := (TensorPack.split (ss₁ := ps) p₁).1
    let q₂ : TensorPack α (repPs ps k₁) := (TensorPack.split (ss₁ := ps) p₁).2
    have hp₁ : p₁ = q₁.append q₂ := hsplit
    rw [hp₁, eval_stack_congr f (Nat.succ_add k₁ k₂)]
    have hcast :
        TensorPack.cast (congrArg (repPs ps) (Nat.succ_add k₁ k₂))
          (TensorPack.cast (repPs_add ps (k₁ + 1) k₂).symm
            ((q₁.append q₂ : TensorPack α (repPs ps (k₁ + 1))).append p₂)) =
          q₁.append (TensorPack.cast (repPs_add ps k₁ k₂).symm (q₂.append p₂)) := by
      have h1 := cast_cast_eq (s₁ := (ps ++ repPs ps k₁) ++ repPs ps k₂)
        (s₂ := repPs ps ((k₁ + 1) + k₂))
        (s₃ := ps ++ repPs ps (k₁ + k₂))
        (repPs_add ps (k₁ + 1) k₂).symm
        (congrArg (repPs ps) (Nat.succ_add k₁ k₂))
        ((List.append_assoc ps (repPs ps k₁) (repPs ps k₂)).trans
          (congrArg (ps ++ ·) (repPs_add ps k₁ k₂).symm))
        ((q₁.append q₂).append p₂)
      have h2 : TensorPack.cast
            ((List.append_assoc ps (repPs ps k₁) (repPs ps k₂)).trans
              (congrArg (ps ++ ·) (repPs_add ps k₁ k₂).symm))
            ((q₁.append q₂).append p₂) =
          q₁.append (TensorPack.cast (repPs_add ps k₁ k₂).symm (q₂.append p₂)) := by
        rw [← TensorPack.cast_cast (List.append_assoc ps (repPs ps k₁) (repPs ps k₂))
          (congrArg (ps ++ ·) (repPs_add ps k₁ k₂).symm),
          cast_append_assoc q₁ q₂ p₂,
          cast_append_right (repPs_add ps k₁ k₂).symm q₁ (q₂.append p₂)]
      exact h1.trans h2
    have hL : (Arch.stack f ((k₁ + k₂) + 1)).eval
        (TensorPack.cast (congrArg (repPs ps) (Nat.succ_add k₁ k₂))
          (TensorPack.cast (repPs_add ps (k₁ + 1) k₂).symm
            ((q₁.append q₂ : TensorPack α (repPs ps (k₁ + 1))).append p₂))) x =
        (Arch.stack f ((k₁ + k₂) + 1)).eval
          (q₁.append (TensorPack.cast (repPs_add ps k₁ k₂).symm (q₂.append p₂))) x :=
      congrArg (fun q => (Arch.stack f ((k₁ + k₂) + 1)).eval q x) hcast
    exact hL.trans (by
      rw [Arch.eval_stack_succ, Arch.eval_stack_succ, eval_stack_append f k₁ k₂ q₂ p₂])

private theorem eval_stack_cast_add {α : Type} [Scalar α] {ps a : List Shape}
    (f : Arch ps a a) (k₁ k₂ : ℕ)
    (p : TensorPack α (repPs ps (k₁ + k₂))) (x : TensorPack α a) :
    (Arch.stack f (k₁ + k₂)).eval p x =
      (Arch.seq (Arch.stack f k₁) (Arch.stack f k₂)).eval
        (TensorPack.cast (repPs_add ps k₁ k₂) p) x := by
  let q := TensorPack.cast (repPs_add ps k₁ k₂) p
  have hp : p = TensorPack.cast (repPs_add ps k₁ k₂).symm
      ((TensorPack.split (ss₁ := repPs ps k₁) q).1.append
       (TensorPack.split (ss₁ := repPs ps k₁) q).2) := by
    rw [pack_append_split q]
    exact (TensorPack.cast_symm (repPs_add ps k₁ k₂) p).symm
  conv_lhs => rw [hp]
  rw [eval_stack_append f k₁ k₂]
  rfl

/-- A grammar cut decomposing an architecture term `t : Arch ps ins outs` at an intermediate
wire bundle `mid` into an encoder prefix `prefixArch` and a readout suffix `suffixArch`. -/
structure ArchCut {ps ins outs : List Shape} (t : Arch ps ins outs) where
  ps₁ : List Shape
  ps₂ : List Shape
  mid : List Shape
  prefixArch : Arch ps₁ ins mid
  suffixArch : Arch ps₂ mid outs
  paramEquiv : TensorPack ℝ ps ≃ TensorPack ℝ (ps₁ ++ ps₂)
  sound : ∀ (p : TensorPack ℝ ps) (x : TensorPack ℝ ins),
    t.eval p x = (Arch.seq prefixArch suffixArch).eval (paramEquiv p) x

namespace ArchCut

/-- Canonical cut of any sequential composition `Arch.seq f g`. -/
def ofSeq {ps₁ ps₂ a mid c : List Shape} (f : Arch ps₁ a mid) (g : Arch ps₂ mid c) :
    ArchCut (Arch.seq f g) where
  ps₁ := ps₁
  ps₂ := ps₂
  mid := mid
  prefixArch := f
  suffixArch := g
  paramEquiv := Equiv.refl _
  sound := fun _ _ => rfl

/-- Canonical layer-`k₁` cut of a `(k₁ + k₂)`-layer stack `Arch.stack f (k₁ + k₂)`. -/
def ofStackSplit {ps a : List Shape} (f : Arch ps a a) (k₁ k₂ : ℕ) :
    ArchCut (Arch.stack f (k₁ + k₂)) where
  ps₁ := repPs ps k₁
  ps₂ := repPs ps k₂
  mid := a
  prefixArch := Arch.stack f k₁
  suffixArch := Arch.stack f k₂
  paramEquiv :=
    { toFun := TensorPack.cast (repPs_add ps k₁ k₂)
      invFun := TensorPack.cast (repPs_add ps k₁ k₂).symm
      left_inv := TensorPack.cast_symm _
      right_inv := TensorPack.cast_symm _ }
  sound := fun p x => eval_stack_cast_add f k₁ k₂ p x

/-- Internal representation (intermediate wire activation) `h_ℓ(θ, x)` at cut `c`. -/
noncomputable def activation {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (p : TensorPack ℝ ps) (x : TensorPack ℝ ins) : TensorPack ℝ c.mid :=
  c.prefixArch.eval (TensorPack.split (c.paramEquiv p)).1 x

/-- Readout head mapping cut activation to network outputs. -/
noncomputable def head {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (p : TensorPack ℝ ps) (h : TensorPack ℝ c.mid) : TensorPack ℝ outs :=
  c.suffixArch.eval (TensorPack.split (c.paramEquiv p)).2 h

/-- Interventional circuit ablation: replace cut activation `h` by `interv h` before running suffix. -/
noncomputable def ablate {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (interv : TensorPack ℝ c.mid → TensorPack ℝ c.mid)
    (p : TensorPack ℝ ps) (x : TensorPack ℝ ins) : TensorPack ℝ outs :=
  c.head p (interv (c.activation p x))

/-- Zero ablation at cut `c`. -/
noncomputable def zeroAblate {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (p : TensorPack ℝ ps) (x : TensorPack ℝ ins) : TensorPack ℝ outs :=
  c.ablate (fun _ => TensorPack.zero) p x

/-- Activation patching: splice cut activation computed on source input `x_src` into run on `x`. -/
noncomputable def patchAblate {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (p : TensorPack ℝ ps) (x_src x : TensorPack ℝ ins) : TensorPack ℝ outs :=
  c.ablate (fun _ => c.activation p x_src) p x

/-- Soundness: identity intervention reproduces exact forward evaluation. -/
theorem ablate_id {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (p : TensorPack ℝ ps) (x : TensorPack ℝ ins) :
    c.ablate id p x = t.eval p x := (c.sound p x).symm

/-- Feature displacement between parameters `p_t` and `p_0` at cut `c` on input `x`. -/
noncomputable def featureShift {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (p_t p_0 : TensorPack ℝ ps) (x : TensorPack ℝ ins) : ℝ :=
  ‖c.activation p_t x - c.activation p_0 x‖

/-- Empirical feature Gram matrix at cut `c` across `n` inputs. -/
noncomputable def featureGram {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (p : TensorPack ℝ ps) {n : ℕ} (xs : Fin n → TensorPack ℝ ins) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪c.activation p (xs i), c.activation p (xs j)⟫

/-- The empirical feature Gram matrix at any cut is positive semidefinite. -/
theorem featureGram_posSemidef {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (p : TensorPack ℝ ps) {n : ℕ} (xs : Fin n → TensorPack ℝ ins) :
    (c.featureGram p xs).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [featureGram, real_inner_comm]
  · intro v
    have hquad : star v ⬝ᵥ (c.featureGram p xs).mulVec v =
        ⟪∑ i : Fin n, v i • c.activation p (xs i),
         ∑ j : Fin n, v j • c.activation p (xs j)⟫ := by
      simp only [dotProduct, Matrix.mulVec, featureGram, Matrix.of_apply, star_trivial,
        sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (c.activation p (xs j))]
      ring
    rw [hquad, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- Pointwise causal effect of intervention `interv` at cut `c` (Euclidean output distance). -/
noncomputable def ablationEffect {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (interv : TensorPack ℝ c.mid → TensorPack ℝ c.mid)
    (p : TensorPack ℝ ps) (x : TensorPack ℝ ins) : ℝ :=
  ‖c.ablate interv p x - t.eval p x‖

theorem ablationEffect_nonneg {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (interv : TensorPack ℝ c.mid → TensorPack ℝ c.mid)
    (p : TensorPack ℝ ps) (x : TensorPack ℝ ins) :
    0 ≤ c.ablationEffect interv p x :=
  norm_nonneg _

theorem ablationEffect_id {ps ins outs : List Shape} {t : Arch ps ins outs} (c : ArchCut t)
    (p : TensorPack ℝ ps) (x : TensorPack ℝ ins) :
    c.ablationEffect id p x = 0 := by
  simp [ablationEffect, ablate_id]

end ArchCut

/-- Non-grammar representation factorization: allows models whose internal algebraic
representation is NOT a syntactic `Arch` wire cut (e.g. `SelectiveSSM` `SO(2)^p` group action or
arbitrary linear-readout feature maps) to share the same intervention/rank/representation API. -/
structure RepFactorization (Θ X H O : Type*) (model : Θ → X → O) where
  featureMap : Θ → X → H
  head : Θ → H → O
  factor_eq : ∀ θ x, head θ (featureMap θ x) = model θ x

def RepFactorization.intervene {Θ X H O : Type*} {model : Θ → X → O}
    (rep : RepFactorization Θ X H O model) (interv : H → H) (θ : Θ) (x : X) : O :=
  rep.head θ (interv (rep.featureMap θ x))

theorem RepFactorization.intervene_id {Θ X H O : Type*} {model : Θ → X → O}
    (rep : RepFactorization Θ X H O model) (θ : Θ) (x : X) :
    rep.intervene id θ x = model θ x :=
  rep.factor_eq θ x

/-- Every `ArchCut` canonically yields a `RepFactorization`. -/
noncomputable def ArchCut.toRepFactorization {ps ins outs : List Shape} {t : Arch ps ins outs}
    (c : ArchCut t) :
    RepFactorization (TensorPack ℝ ps) (TensorPack ℝ ins) (TensorPack ℝ c.mid) (TensorPack ℝ outs)
      t.eval where
  featureMap := c.activation
  head := c.head
  factor_eq := fun p x => (c.sound p x).symm

/-- Exact group/monoid-homomorphism internal representation predicate (grounds `SO(2)^p`
selective-SSM internal group representations and Fourier group-representation emergence). -/
def IsGroupRep {G H : Type*} [Monoid G] [Monoid H] (φ : G → H) : Prop :=
  φ 1 = 1 ∧ ∀ g₁ g₂, φ (g₁ * g₂) = φ g₁ * φ g₂

theorem IsGroupRep.ofMonoidHom {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) :
    IsGroupRep φ :=
  ⟨φ.map_one, φ.map_mul⟩

theorem IsGroupRep.comp {G H K : Type*} [Monoid G] [Monoid H] [Monoid K]
    {φ : G → H} {ψ : H → K} (hψ : IsGroupRep ψ) (hφ : IsGroupRep φ) :
    IsGroupRep (ψ ∘ φ) :=
  ⟨by simp [hφ.1, hψ.1], fun g₁ g₂ => by simp [hφ.2, hψ.2]⟩

end OpenTheory.Objects.Architecture
